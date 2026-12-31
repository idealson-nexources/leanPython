/* The case of lists of `lenOne`, as Lean writes it (`slice.c`, cut by `tools/native_len.py --slice`), compiled by Lean's clang, and called on objects made by hand. `tests/native/len.py` runs it.
   With OWN, the end of an object and the numbers over 31 bits are written here, as in `runtime` (`LeanPython/VM/KernelLen.lean`): any size can be tried, no memory stands behind it. Without, they are those of Lean. */
#include <stddef.h>
#include <stdio.h>
#include <lean/lean.h>
lean_object* lp_LeanPython_LeanPython_VM_lenOne(lean_object*, lean_object*);

typedef struct { lean_object h; void* at8; } cell_t;
#ifdef OWN
static int gone(lean_object* o) { return o->m_rc == 0x7ead; }
static void end(lean_object* o);
static void give(lean_object* o) {
  int c = o->m_rc;
  if (c == 0) return;
  if (c > 1) o->m_rc = c - 1;
  else if (c == 1 || c == -1) end(o);
  else o->m_rc = c + 1;
}
static void end(lean_object* o) {
  o->m_rc = 0x7ead;
  if (o->m_tag == 12 || o->m_tag == LeanRef) give((lean_object*)((cell_t*)o)->at8);
}
void own_cold(lean_object* o) { give(o); }
static cell_t number;
lean_object* own_big(size_t n) { number.h.m_rc = 1; number.at8 = (void*)n; return &number.h; }
#endif
void lp_lent_in(size_t r) { (void)r; printf("lent "); }

/* What stands in `lean_object`: `OFFSETS` of the tool. The fields of bits have no `offsetof`. */
static void fields(void) {
  union { lean_object o; unsigned char b[8]; } u = {{0x04030201, 0x0605, 0x07, 0x08}};
  for (int i = 0; i < 8; i++)
    if (u.b[i] != i + 1) printf("the field at %d is not where the tool says\n", i);
  if (offsetof(lean_ctor_object, m_objs) != 8 || offsetof(lean_ref_object, m_value) != 8 || offsetof(lean_array_object, m_size) != 8 || sizeof(lean_object) != 8) printf("offsets\n");
}
static lean_object* never(lean_object* a) { return a; }
static void show(const char* name, lean_object* o, int alive) {
  if (!alive) printf(" %s -", name);
  else printf(" %s %d", name, o->m_rc);
}

int main(void) {
  int cf, cx, cr, ca, ax, ar, aa;
  size_t n;
  lean_initialize_runtime_module();
  fields();
  while (scanf("%d %d %d %d %zu %d %d %d", &cf, &cx, &cr, &ca, &n, &ax, &ar, &aa) == 8) {
#ifdef OWN
    static cell_t f, xs, rs;
    static lean_array_object as;
    lean_object *fn = &f.h, *x = &xs.h, *r = &rs.h, *a = &as.m_header;
    f.h.m_tag = LeanClosure; xs.h.m_tag = 12; rs.h.m_tag = LeanRef; as.m_header.m_tag = LeanArray;
    xs.h.m_other = 1; rs.h.m_other = 0;
    xs.at8 = r; rs.at8 = a; as.m_size = n; as.m_capacity = n;
#else
    lean_object *a = lean_alloc_array(n, n), *r = lean_alloc_small_object(sizeof(lean_ref_object)), *x = lean_alloc_ctor(12, 1, 0), *fn = lean_alloc_closure((void*)never, 1, 0);
    for (size_t i = 0; i < n; i++) ((lean_array_object*)a)->m_data[i] = lean_box(i);
    ((lean_array_object*)a)->m_size = n;
    lean_set_st_header(r, LeanRef, 0);
    ((lean_ref_object*)r)->m_value = a;
    lean_ctor_set(x, 0, r);
#endif
    fn->m_rc = cf; x->m_rc = cx; r->m_rc = cr; a->m_rc = ca;
    lean_object* v = lp_LeanPython_LeanPython_VM_lenOne(fn, x);
    lean_object* i = lean_ctor_get(v, 0);
    printf("%d %d %d %d %zu:", cf, cx, cr, ca, n);
    if (v->m_tag != 4 || v->m_rc != 1) printf(" no integer");
    else if (lean_is_scalar(i)) printf(" %d", (int)lean_unbox(i));
    else printf(" %zu", (size_t)((cell_t*)i)->at8);
#ifdef OWN
    ax = !gone(x); ar = !gone(r); aa = !gone(a);
#endif
    show("x", x, ax); show("r", r, ar); show("a", a, aa);
    printf("\n");
  }
}
