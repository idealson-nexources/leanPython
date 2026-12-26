// Linux: a read or a write in a C block that was given back stops the program at once (signal 11), as macOS does. Blocks of 600 to 8,000 bytes, those of types
// among them, have pages of their own, closed for ever once freed (the first 25,000; `tests/freed.py` is for the blocks of Lean).
//   gcc -O1 -shared -fPIC tests/guard.c -o guard.so; LD_PRELOAD=$PWD/guard.so .lake/build/bin/leanPython program.py
// `tests/capi/run.sh` with it: `borrow` and `cycle` measure memory, and see that it grows.
#define _GNU_SOURCE
#include <dlfcn.h>
#include <stddef.h>
#include <string.h>
#include <sys/mman.h>
#include <stdint.h>
extern void *__libc_malloc(size_t); extern void __libc_free(void*); extern void *__libc_realloc(void*,size_t); extern void *__libc_calloc(size_t,size_t);
#define BASE ((char*)0x600000000000)
#define SLOT 16384
#define N 25000
static int next;
static int ours(void*p){ return (char*)p>=BASE && (char*)p<BASE+(size_t)SLOT*N; }
static void *take(size_t n){
  if(n<600||n>8000) return 0; int i=__atomic_fetch_add(&next,1,__ATOMIC_SEQ_CST); if(i>=N) { __atomic_store_n(&next,N,__ATOMIC_SEQ_CST); return 0; }
  char*p=mmap(BASE+(size_t)i*SLOT,12288,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS|MAP_FIXED,-1,0); if(p==MAP_FAILED) return 0;
  *(size_t*)p=n; return p+4096-0; }
void *malloc(size_t n){ void*p=take(n); return p?p:__libc_malloc(n); }
void *calloc(size_t a,size_t b){ void*p=take(a*b); return p?p:__libc_calloc(a,b); }
void free(void*p){ if(p&&ours(p)) { mprotect((char*)p-4096,12288,PROT_NONE); return; } __libc_free(p); }
void *realloc(void*p,size_t n){ if(p&&ours(p)){ size_t o=*(size_t*)((char*)p-4096); void*q=__libc_malloc(n); memcpy(q,p,o<n?o:n); free(p); return q; } return __libc_realloc(p,n); }
size_t malloc_usable_size(void*p){ if(p&&ours(p)) return *(size_t*)((char*)p-4096); static size_t(*f)(void*); if(!f) f=dlsym(RTLD_NEXT,"malloc_usable_size"); return f(p); }
