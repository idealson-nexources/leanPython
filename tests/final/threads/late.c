/* late.so: each thread waits up to 3 ms between the end of its function and what the C library does then, as if another program had the processor.
   NODTOR=1: the destructor of the program's first key (the allocator's) is left out. */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <pthread.h>
#include <stdlib.h>
#include <time.h>
struct s { void *(*f)(void *); void *a; };
static void *run(void *p) {
  struct s s = *(struct s *)p; void *r = s.f(s.a); struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t); t.tv_nsec = (t.tv_nsec >> 4) % 3000000; t.tv_sec = 0; nanosleep(&t, 0); return r; }
int pthread_create(pthread_t *t, const pthread_attr_t *a, void *(*f)(void *), void *x) {
  int (*g)(pthread_t *, const pthread_attr_t *, void *(*)(void *), void *) = dlsym(RTLD_NEXT, "pthread_create");
  struct s *s = malloc(sizeof *s); s->f = f; s->a = x; return g(t, a, run, s); }
int pthread_key_create(pthread_key_t *k, void (*d)(void *)) {
  static int n; int (*g)(pthread_key_t *, void (*)(void *)) = dlsym(RTLD_NEXT, "pthread_key_create");
  if (d && getenv("NODTOR") && n++ == 0) d = 0;
  return g(k, d); }
