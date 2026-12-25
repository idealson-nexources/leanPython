import LeanPython

/-- What must be settled before Lean's runtime starts. The loader calls this first, with `argc` and `argv`, as the line for the
assembler says; then the initialization of this module, with 1; then `main`, with 0.
Address space is a resource: a program may limit it (`RLIMIT_AS`), and by default the runtime takes 3 GB of it.
- The program runs in the first thread, whose stack grows as it is used (`Ffi.stackLimit`), and not in a new one with 1 GB of stack. It gets
  a new one of 256 MB where the system lets the stack of the first thread grow to less than 64 MB (`ulimit -Hs`). On macOS the size of the first
  stack is written in the program by Apple's linker (`lakefile.lean`); Lean's own linker cannot, and then the program runs in a new thread too.
- The thread that serves the runtime's own events needs little stack.
- The allocator gets its memory from the system by 64 MB (more as the program grows), and not by 1 GB.
- C's allocator serves all threads from one place: each thread would take 64 MB for itself, and most of them use it one at a time.
What the user asked for in the environment is left as it is. -/
@[extern c inline "({ extern char* getenv(const char*); extern int setenv(const char*, const char*, int); extern int unsetenv(const char*); extern int getrlimit(int, void*); \
  extern void _ZN4lean7lthread21set_thread_stack_sizeEm(size_t); \n%:ifdef __APPLE__\n__asm__(\".pushsection __DATA,__mod_init_func,mod_init_funcs\\n.p2align 3\\n.quad _lp_early\\n.popsection\\n\");\n%:define mallopt(a, b) 0\n%:else\n__asm__(\".pushsection .init_array.00101,\\\"aw\\\",@init_array\\n.balign 8\\n.quad lp_early\\n.popsection\\n\"); extern int mallopt(int, int);\n%:endif\n \
  static int done_, set_; if (#2 > 1) { if (!done_++) { size_t l_[2] = {0, 0}; getrlimit(3, l_); \n%:ifdef __APPLE__\n{ extern unsigned long pthread_self(void); extern size_t pthread_get_stacksize_np(unsigned long); l_[1] = pthread_get_stacksize_np(pthread_self()); }\n%:endif\n \
    if (!getenv(\"LEAN_MAIN_USE_THREAD\") && l_[1] >= 0x4000000) { setenv(\"LEAN_MAIN_USE_THREAD\", \"0\", 1); set_ = 1; } \
    if (!getenv(\"MIMALLOC_ARENA_RESERVE\")) mi_option_set(mi_option_arena_reserve, 65536); \
    if (!getenv(\"MALLOC_ARENA_MAX\") && !getenv(\"GLIBC_TUNABLES\")) mallopt(-8, 1); \
    _ZN4lean7lthread21set_thread_stack_sizeEm(0x100000); } } \
  else if (#2 == 1) _ZN4lean7lthread21set_thread_stack_sizeEm(0x10400000); \
  else { _ZN4lean7lthread21set_thread_stack_sizeEm(0x800000); if (set_) { unsetenv(\"LEAN_MAIN_USE_THREAD\"); set_ = 0; } } lean_box(0); })"]
private opaque earlyPrim (u : Unit) (argv : USize) : BaseIO Unit
@[export lp_early, noinline] def early (u : Unit) (argv : USize) : BaseIO Unit := earlyPrim u argv
initialize early () 1

def main (args : List String) : IO UInt32 := do
  early () 0
  LeanPython.Cli.main args
