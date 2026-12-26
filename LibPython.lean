/- `libpython3.12.so`: the interpreter for programs written in C. The runtime of Lean starts with the interpreter,
or when a function is called that needs it (`unstarted`, `VM/Capi/Core.lean`). -/
import LeanPython
set_option autoImplicit false
namespace LeanPython.Embed

/-- The runtime and every module, once. Returns the threads that the runtime made. -/
@[extern c inline "({ extern lean_object* initialize_LeanPython_LibPython(uint8_t); extern void lean_io_mark_end_initialization(void); extern void lean_init_task_manager(void);
\n%:ifdef __APPLE__\n__asm__(\".pushsection __DATA,__mod_init_func,mod_init_funcs\\n.p2align 3\\n.quad _PyLean_wait\\n.popsection\\n\");
  /* not exported by libleanshared, and even a weak reference to it would take a second allocator from Lean's archive */
  __asm__(\".ifndef __Z22_mi_theap_options_initP10mi_theap_s\\n.pushsection __TEXT,__text\\n.globl __Z22_mi_theap_options_initP10mi_theap_s\\n.p2align 2\\n__Z22_mi_theap_options_initP10mi_theap_s: ret\\n.popsection\\n.endif\\n\");\n%:else\n__asm__(\".pushsection .init_array,\\\"aw\\\"\\n.balign 8\\n.quad PyLean_wait\\n.popsection\\n\");\n%:endif\n
  static int once_; if (once_++) return lean_box(0);
  extern void _ZN4lean7lthread21set_thread_stack_sizeEm(size_t); mi_option_set(mi_option_arena_reserve, 65536); _ZN4lean7lthread21set_thread_stack_sizeEm(0x100000); /* as in Main.lean */
  extern size_t lp_os_threads(lean_object*); size_t before_ = lp_os_threads(lean_box(0));
  lean_object* r_ = initialize_LeanPython_LibPython(1); lean_io_mark_end_initialization();
  if (!lean_io_result_is_ok(r_)) { lean_io_result_show_error(r_); __builtin_trap(); }
  lean_dec_ref(r_); lean_init_task_manager(); lp_os_threads(lean_box(0)) - before_; })"]
private opaque loadPrim (u : Unit) : BaseIO USize
/-- File of this library. -/
@[extern c inline "({ extern int dladdr(const void*, void*); extern char* realpath(const char*, char*); extern void free(void*); static int here_; void* i_[4] = {0}; dladdr(&here_, i_);
  char* p_ = i_[0] ? realpath((const char*)i_[0], 0) : 0; lean_object* s_ = lean_mk_string(p_ ? p_ : \"\"); free(p_); s_; })"]
private opaque libraryPrim (u : Unit) : BaseIO String
@[extern c inline "({ extern lean_object* PyLean_load(uint32_t); extern size_t lp_waiting_ __asm__(\"lp_waiting\"); lp_waiting_ = #1 ? 0 : (size_t)PyLean_load; lean_box(0); })"]
private opaque waitPrim (over : UInt8) : BaseIO Unit
@[export PyLean_load] def load (_ : UInt32) : BaseIO Unit := do
  let u := ()
  waitPrim 1
  VM.countRuntime (← loadPrim u).toNat
  VM.ownLibrary.set (some (← libraryPrim u))
  replay

/-- What the loader calls: Lean is to be started. -/
@[export PyLean_wait] def wait (_ : UInt32) : BaseIO Unit := waitPrim 0

end LeanPython.Embed
