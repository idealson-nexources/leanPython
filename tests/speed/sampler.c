// Samples of a program: every 5 ms of processor time (SAMPLE_US microseconds), where it is and the calls that led there. Loaded by samples.py
// with LD_PRELOAD; written to the file SAMPLES when the program ends. SAMPLE_PHASE: a file of one page whose first byte is the current phase,
// written by the program itself.
//
// Lean's code keeps no frame pointer. So the first words of the stack are kept as they are, and at the end those that lie in code just after a
// call are taken for return addresses. A few are old ones left on the stack: a function may show in more samples than it should, never in less,
// as long as it is among the last WORDS words.
#define _GNU_SOURCE
#include <fcntl.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <sys/time.h>
#include <ucontext.h>
#include <unistd.h>
#define SAMPLES 90000
#define WORDS 161

static void *(*words)[WORDS];
static unsigned char phases[SAMPLES];
static volatile unsigned char *phase;
static volatile int count;
static pid_t owner;
static struct { unsigned long from, to; } code[1000];
static int codes;

static void sample(int sig, siginfo_t *info, void *u) {
  int k = __sync_fetch_and_add(&count, 1);
  if (k >= SAMPLES) return;
  ucontext_t *c = u;
  void **sp = (void **)c->uc_mcontext.gregs[REG_RSP];
  phases[k] = phase ? *phase : 0;
  words[k][0] = (void *)c->uc_mcontext.gregs[REG_RIP];
  for (int j = 1; j < WORDS; j++) words[k][j] = sp[j - 1];
}

static void every(long us) {
  struct itimerval t = {{us / 1000000, us % 1000000}, {us / 1000000, us % 1000000}};
  setitimer(ITIMER_PROF, &t, 0);
}

__attribute__((constructor)) static void start(void) {
  if (!getenv("SAMPLES")) return;
  owner = getpid();
  words = mmap(0, sizeof(*words) * SAMPLES, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
  if (words == MAP_FAILED) { perror("sampler"); owner = 0; return; }
  const char *f = getenv("SAMPLE_PHASE");
  int fd = f ? open(f, O_RDWR) : -1;
  if (fd >= 0) { void *p = mmap(0, 4096, PROT_READ, MAP_SHARED, fd, 0); if (p != MAP_FAILED) phase = p; close(fd); }
  struct sigaction a;
  memset(&a, 0, sizeof a);
  a.sa_sigaction = sample;
  a.sa_flags = SA_RESTART | SA_SIGINFO;
  sigaction(SIGPROF, &a, 0);
  every(getenv("SAMPLE_US") ? atol(getenv("SAMPLE_US")) : 5000);
}

// the instruction before `a` is a call
static int returns(unsigned long a) {
  for (int i = 0; i < codes; i++)
    if (a >= code[i].from + 8 && a < code[i].to) {
      unsigned char *p = (void *)a;
      if (p[-5] == 0xE8) return 1;
      for (int k = 2; k <= 7; k++)
        if (p[-k] == 0xFF && ((p[1 - k] >> 3) & 7) == 2) return 1;
      return 0;
    }
  return 0;
}

__attribute__((destructor)) static void finish(void) {
  if (!owner || getpid() != owner) return;
  owner = 0;
  every(0);
  FILE *out = fopen(getenv("SAMPLES"), "w"), *maps = fopen("/proc/self/maps", "r");
  char line[4096];
  if (!out || !maps) return;
  while (fgets(line, sizeof line, maps))
    if (strstr(line, "r-xp") && strchr(line, '/') && codes < 1000) {
      fprintf(out, "M %s", line);
      if (sscanf(line, "%lx-%lx", &code[codes].from, &code[codes].to) == 2) codes++;
    }
  int n = count < SAMPLES ? count : SAMPLES;
  for (int k = 0; k < n; k++) {
    fprintf(out, "%d %lx", phases[k], (unsigned long)words[k][0]);
    for (int j = 1; j < WORDS; j++)
      if (returns((unsigned long)words[k][j])) fprintf(out, " %lx", (unsigned long)words[k][j]);
    fputc('\n', out);
  }
  fclose(out);
}

// Lean and Python end by these too, without running destructors
void _exit(int status) { finish(); for (;;) syscall(SYS_exit_group, status); }
void _Exit(int status) { _exit(status); }
