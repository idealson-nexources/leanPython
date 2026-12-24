// census(dir, visit, heap): what the memory of this process holds, for report.cpp. Called by census.py.
//   blocks.bin  living blocks of mimalloc: address, size          areas.bin  its pages: start, reserved, committed, used, size of a block, the same with its margin
//   mem.bin     the pages: start, length, bytes                   smaps      as the kernel gives it
//   glibc.txt   the heaps of malloc: blocks by size; those that are the view that C has of a Python object, by type, and how many of them sleep
#define _GNU_SOURCE
#include <fcntl.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <sys/uio.h>
#include <unistd.h>
typedef struct { void *blocks; size_t reserved, committed, used, block_size, full; void *r; } area_t;  // mi_heap_area_t
typedef bool visit_t(const void *, const area_t *, void *, size_t, void *);
#define ROOM (1ull << 33)  // addresses only
static uint64_t *blocks, *areas;
static size_t num_blocks, num_areas;

static void *room(size_t n) { return mmap(0, n, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0); }
static int make(const char *dir, const char *name) { char f[4096]; snprintf(f, sizeof f, "%s/%s", dir, name); return open(f, O_CREAT | O_TRUNC | O_WRONLY, 0644); }
static void put(int fd, const void *p, size_t n) {
  while (n) { ssize_t k = write(fd, p, n > 1 << 30 ? 1 << 30 : n); if (k <= 0) { perror("census"); return; } p = (char *)p + k; n -= k; }
}

static bool one(const void *heap, const area_t *a, void *block, size_t size, void *arg) {
  if (block) { blocks[num_blocks++] = (uint64_t)block; blocks[num_blocks++] = size; return true; }
  uint64_t w[6] = {(uint64_t)a->blocks, a->reserved, a->committed, a->used, a->block_size, a->full};
  memcpy(areas + num_areas, w, sizeof w); num_areas += 6; return true;
}

// ---- the heaps of glibc: chunks follow one another, each with its size in its second word
#define KINDS 4000
static struct kind { uint64_t type, number, bytes, asleep; char name[72]; } *kinds;
static size_t num_kinds;
static uint64_t by_size[4096][2], in_chunks, free_bytes, top_bytes;

static bool read_at(uint64_t a, void *to, size_t n) {
  struct iovec l = {to, n}, r = {(void *)a, n};
  return a > 4096 && process_vm_readv(getpid(), &l, 1, &r, 1, 0) == (ssize_t)n;
}

// `t` is a type object for C: its own type has a name, and it has one
static struct kind *kind_of(uint64_t t) {
  static uint64_t no[1 << 16];
  size_t h = (t >> 4) * 0x9E3779B97F4A7C15ull >> 48;
  if (no[h] == t) return 0;
  for (size_t i = 0; i < num_kinds; i++) if (kinds[i].type == t) return kinds + i;
  uint64_t w[4], m[4]; char name[72] = {0}, meta[8]; size_t n = 0;
  bool ok = !(t & 7) && read_at(t, w, 32) && !(w[1] & 7) && w[1] && read_at(w[3], name, 64);
  while (ok && name[n] >= 32 && name[n] < 127) n++;
  ok = ok && n >= 2 && !name[n] && read_at(w[1], m, 32) && read_at(m[3], meta, 8);
  for (int i = 0; ok && i < 3; i++) ok = meta[i] >= 32;
  if (!ok) { no[h] = t; return 0; }
  if (num_kinds == KINDS) return 0;
  kinds[num_kinds].type = t; strcpy(kinds[num_kinds].name, name); return kinds + num_kinds++;
}

static void chunks(uint64_t from, uint64_t to, bool brk) {
  uint64_t x = 0;  // the first chunk: from there on, sizes lead from one to the next
  for (uint64_t c = from + (brk ? 0 : 0x20); c < from + 0x1000 && !x; c += 16) {
    uint64_t y = c; int i = 0;
    for (; i < 300 && y < to - 16; i++) { uint64_t s = ((uint64_t *)y)[1]; if ((s & ~7ull) < 32 || (s & ~7ull) > to - y || s & 8) break; y += s & ~7ull; }
    if (i >= 200 || (i > 0 && y >= to - 64)) x = c;
  }
  while (x && x < to - 16) {
    uint64_t s = ((uint64_t *)x)[1] & ~7ull, *u = (uint64_t *)(x + 16);
    if (s < 32 || x + s > to) return;
    if (x + s >= to - 16) { top_bytes += s; return; }
    in_chunks += s;
    if (!(((uint64_t *)(x + s))[1] & 1)) free_bytes += s;  // the next one says that this one is free
    else {
      // the view of an object: a prefix of 48 bytes (Capi/Core.lean, prefixSize), then ob_refcnt and ob_type
      struct kind *k = s >= 80 && u[7] > 1 << 16 && u[7] >> 47 == 0 ? kind_of(u[7]) : 0;
      if (k) { k->number++; k->bytes += s; k->asleep += u[4] >> 61 & 1; }
      else { size_t i = s / 16 < 4095 ? s / 16 : 4095; by_size[i][0]++; by_size[i][1] += s; }
    }
    x += s;
  }
}

static void glibc(const char *dir) {
  static char maps[1 << 22]; size_t n = 0; ssize_t k; int fd = open("/proc/self/maps", O_RDONLY);
  while ((k = read(fd, maps + n, sizeof maps - 1 - n)) > 0) n += k;
  close(fd); kinds = room(sizeof *kinds * KINDS);
  for (char *p = maps, *e; (e = strchr(p, '\n')); p = e + 1) {
    unsigned long a, b, inode; char perm[8]; int at = 0;
    if (sscanf(p, "%lx-%lx %7s %*s %*s %lu%n", &a, &b, perm, &inode, &at) < 4) continue;
    while (p[at] == ' ') at++;
    bool brk = !strncmp(p + at, "[heap]", 6), arena = p[at] == '\n' && !inode && a % (64ul << 20) == 0 && b - a <= 64ul << 20 && b - a > 1 << 16 && !strcmp(perm, "rw-p");
    if (brk || arena) chunks(a, b, brk);
  }
  FILE *o = fdopen(make(dir, "glibc.txt"), "w");
  fprintf(o, "heaps of malloc: %.1f MB in blocks, of which %.1f free, and %.1f at the end\n", in_chunks / 1e6, free_bytes / 1e6, top_bytes / 1e6);
  for (size_t i = 0; i < num_kinds; i++) fprintf(o, "view %10lu bytes %8lu blocks, asleep %8lu  %s\n", kinds[i].bytes, kinds[i].number, kinds[i].asleep, kinds[i].name);
  for (int i = 0; i < 4096; i++) if (by_size[i][0]) fprintf(o, "size %6d%s: %8lu blocks %10lu bytes\n", i * 16, i == 4095 ? " and more" : "", by_size[i][0], by_size[i][1]);
  fclose(o);
}

long census(const char *dir, bool (*visit)(void *, bool, visit_t *, void *), void *(*heap)(void)) {
  blocks = room(ROOM); areas = room(ROOM / 8); mkdir(dir, 0755);
  int in = open("/proc/self/smaps", O_RDONLY), out = make(dir, "smaps"); char buf[1 << 16]; ssize_t k;
  while ((k = read(in, buf, sizeof buf)) > 0) put(out, buf, k);
  close(in); close(out);
  bool ok = visit(heap(), true, one, 0);
  put(out = make(dir, "blocks.bin"), blocks, num_blocks * 8); close(out);
  put(out = make(dir, "areas.bin"), areas, num_areas * 8); close(out);
  out = make(dir, "mem.bin");
  for (size_t i = 0; i < num_areas; i += 6) { uint64_t h[2] = {areas[i], areas[i + 2]}; put(out, h, 16); put(out, (void *)areas[i], areas[i + 2]); }
  close(out); glibc(dir);
  long n = num_blocks / 2; munmap(blocks, ROOM); munmap(areas, ROOM / 8); num_blocks = num_areas = 0;
  return ok ? n : -n;
}
