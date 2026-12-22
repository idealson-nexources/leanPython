/- Slots of a type, after `slotdefs` of `Objects/typeobject.c` and `Objects/typeslots.inc` (made by `tools/capi_slots.py`). -/
set_option autoImplicit false

namespace LeanPython.VM.Capi

/-- One line of `slotdefs`: a special method, and the slot it stands for. -/
structure SlotDef where
  name : String
  slot : String
  /-- Offset in the type of the pointer to the structure that has the slot (0: in the type itself), and offset in that structure. -/
  group : USize
  off : USize
  /-- Way the method calls the slot, empty if the slot gives no method. -/
  wrap : String
  /-- A class written in Python with this method gets the slot. -/
  gen : Bool
  doc : String
instance : Inhabited SlotDef := ⟨⟨"", "", 0, 0, "", false, ""⟩⟩

private def slotDefs0 : Array SlotDef := #[
  ⟨"__getattribute__", "tp_getattr", 0, 64, "", false, ""⟩,
  ⟨"__getattr__", "tp_getattr", 0, 64, "", false, ""⟩,
  ⟨"__setattr__", "tp_setattr", 0, 72, "", false, ""⟩,
  ⟨"__delattr__", "tp_setattr", 0, 72, "", false, ""⟩,
  ⟨"__repr__", "tp_repr", 0, 88, "wrap_unaryfunc", true, "__repr__($self, /)\n--\n\nReturn repr(self)."⟩,
  ⟨"__hash__", "tp_hash", 0, 120, "wrap_hashfunc", true, "__hash__($self, /)\n--\n\nReturn hash(self)."⟩,
  ⟨"__call__", "tp_call", 0, 128, "wrap_call", true, "__call__($self, /, *args, **kwargs)\n--\n\nCall self as a function."⟩,
  ⟨"__str__", "tp_str", 0, 136, "wrap_unaryfunc", true, "__str__($self, /)\n--\n\nReturn str(self)."⟩,
  ⟨"__getattribute__", "tp_getattro", 0, 144, "wrap_binaryfunc", true, "__getattribute__($self, name, /)\n--\n\nReturn getattr(self, name)."⟩,
  ⟨"__getattr__", "tp_getattro", 0, 144, "", true, ""⟩,
  ⟨"__setattr__", "tp_setattro", 0, 152, "wrap_setattr", true, "__setattr__($self, name, value, /)\n--\n\nImplement setattr(self, name, value)."⟩,
  ⟨"__delattr__", "tp_setattro", 0, 152, "wrap_delattr", true, "__delattr__($self, name, /)\n--\n\nImplement delattr(self, name)."⟩,
  ⟨"__lt__", "tp_richcompare", 0, 200, "richcmp_lt", true, "__lt__($self, value, /)\n--\n\nReturn self<value."⟩,
  ⟨"__le__", "tp_richcompare", 0, 200, "richcmp_le", true, "__le__($self, value, /)\n--\n\nReturn self<=value."⟩,
  ⟨"__eq__", "tp_richcompare", 0, 200, "richcmp_eq", true, "__eq__($self, value, /)\n--\n\nReturn self==value."⟩,
  ⟨"__ne__", "tp_richcompare", 0, 200, "richcmp_ne", true, "__ne__($self, value, /)\n--\n\nReturn self!=value."⟩,
  ⟨"__gt__", "tp_richcompare", 0, 200, "richcmp_gt", true, "__gt__($self, value, /)\n--\n\nReturn self>value."⟩,
  ⟨"__ge__", "tp_richcompare", 0, 200, "richcmp_ge", true, "__ge__($self, value, /)\n--\n\nReturn self>=value."⟩,
  ⟨"__iter__", "tp_iter", 0, 216, "wrap_unaryfunc", true, "__iter__($self, /)\n--\n\nImplement iter(self)."⟩,
  ⟨"__next__", "tp_iternext", 0, 224, "wrap_next", true, "__next__($self, /)\n--\n\nImplement next(self)."⟩,
  ⟨"__get__", "tp_descr_get", 0, 272, "wrap_descr_get", true, "__get__($self, instance, owner=None, /)\n--\n\nReturn an attribute of instance, which is of type owner."⟩,
  ⟨"__set__", "tp_descr_set", 0, 280, "wrap_descr_set", true, "__set__($self, instance, value, /)\n--\n\nSet an attribute of instance to value."⟩,
  ⟨"__delete__", "tp_descr_set", 0, 280, "wrap_descr_delete", true, "__delete__($self, instance, /)\n--\n\nDelete an attribute of instance."⟩,
  ⟨"__init__", "tp_init", 0, 296, "wrap_init", true, "__init__($self, /, *args, **kwargs)\n--\n\nInitialize self.  See help(type(self)) for accurate signature."⟩]
private def slotDefs1 : Array SlotDef := #[
  ⟨"__new__", "tp_new", 0, 312, "", true, "__new__(type, /, *args, **kwargs)\n--\n\nCreate and return new object.  See help(type) for accurate signature."⟩,
  ⟨"__del__", "tp_finalize", 0, 392, "wrap_del", true, ""⟩,
  ⟨"__buffer__", "bf_getbuffer", 160, 0, "wrap_buffer", true, "__buffer__($self, flags, /)\n--\n\nReturn a buffer object that exposes the underlying memory of the object."⟩,
  ⟨"__release_buffer__", "bf_releasebuffer", 160, 8, "wrap_releasebuffer", true, "__release_buffer__($self, buffer, /)\n--\n\nRelease the buffer object that exposes the underlying memory of the object."⟩,
  ⟨"__await__", "am_await", 80, 0, "wrap_unaryfunc", true, "__await__($self, /)\n--\n\nReturn an iterator to be used in await expression."⟩,
  ⟨"__aiter__", "am_aiter", 80, 8, "wrap_unaryfunc", true, "__aiter__($self, /)\n--\n\nReturn an awaitable, that resolves in asynchronous iterator."⟩,
  ⟨"__anext__", "am_anext", 80, 16, "wrap_unaryfunc", true, "__anext__($self, /)\n--\n\nReturn a value or raise StopAsyncIteration."⟩,
  ⟨"__add__", "nb_add", 96, 0, "wrap_binaryfunc_l", true, "__add__($self, value, /)\n--\n\nReturn self+value."⟩,
  ⟨"__radd__", "nb_add", 96, 0, "wrap_binaryfunc_r", true, "__radd__($self, value, /)\n--\n\nReturn value+self."⟩,
  ⟨"__sub__", "nb_subtract", 96, 8, "wrap_binaryfunc_l", true, "__sub__($self, value, /)\n--\n\nReturn self-value."⟩,
  ⟨"__rsub__", "nb_subtract", 96, 8, "wrap_binaryfunc_r", true, "__rsub__($self, value, /)\n--\n\nReturn value-self."⟩,
  ⟨"__mul__", "nb_multiply", 96, 16, "wrap_binaryfunc_l", true, "__mul__($self, value, /)\n--\n\nReturn self*value."⟩,
  ⟨"__rmul__", "nb_multiply", 96, 16, "wrap_binaryfunc_r", true, "__rmul__($self, value, /)\n--\n\nReturn value*self."⟩,
  ⟨"__mod__", "nb_remainder", 96, 24, "wrap_binaryfunc_l", true, "__mod__($self, value, /)\n--\n\nReturn self%value."⟩,
  ⟨"__rmod__", "nb_remainder", 96, 24, "wrap_binaryfunc_r", true, "__rmod__($self, value, /)\n--\n\nReturn value%self."⟩,
  ⟨"__divmod__", "nb_divmod", 96, 32, "wrap_binaryfunc_l", true, "__divmod__($self, value, /)\n--\n\nReturn divmod(self, value)."⟩,
  ⟨"__rdivmod__", "nb_divmod", 96, 32, "wrap_binaryfunc_r", true, "__rdivmod__($self, value, /)\n--\n\nReturn divmod(value, self)."⟩,
  ⟨"__pow__", "nb_power", 96, 40, "wrap_ternaryfunc", true, "__pow__($self, value, mod=None, /)\n--\n\nReturn pow(self, value, mod)."⟩,
  ⟨"__rpow__", "nb_power", 96, 40, "wrap_ternaryfunc_r", true, "__rpow__($self, value, mod=None, /)\n--\n\nReturn pow(value, self, mod)."⟩,
  ⟨"__neg__", "nb_negative", 96, 48, "wrap_unaryfunc", true, "__neg__($self, /)\n--\n\n-self"⟩,
  ⟨"__pos__", "nb_positive", 96, 56, "wrap_unaryfunc", true, "__pos__($self, /)\n--\n\n+self"⟩,
  ⟨"__abs__", "nb_absolute", 96, 64, "wrap_unaryfunc", true, "__abs__($self, /)\n--\n\nabs(self)"⟩,
  ⟨"__bool__", "nb_bool", 96, 72, "wrap_inquirypred", true, "__bool__($self, /)\n--\n\nTrue if self else False"⟩,
  ⟨"__invert__", "nb_invert", 96, 80, "wrap_unaryfunc", true, "__invert__($self, /)\n--\n\n~self"⟩]
private def slotDefs2 : Array SlotDef := #[
  ⟨"__lshift__", "nb_lshift", 96, 88, "wrap_binaryfunc_l", true, "__lshift__($self, value, /)\n--\n\nReturn self<<value."⟩,
  ⟨"__rlshift__", "nb_lshift", 96, 88, "wrap_binaryfunc_r", true, "__rlshift__($self, value, /)\n--\n\nReturn value<<self."⟩,
  ⟨"__rshift__", "nb_rshift", 96, 96, "wrap_binaryfunc_l", true, "__rshift__($self, value, /)\n--\n\nReturn self>>value."⟩,
  ⟨"__rrshift__", "nb_rshift", 96, 96, "wrap_binaryfunc_r", true, "__rrshift__($self, value, /)\n--\n\nReturn value>>self."⟩,
  ⟨"__and__", "nb_and", 96, 104, "wrap_binaryfunc_l", true, "__and__($self, value, /)\n--\n\nReturn self&value."⟩,
  ⟨"__rand__", "nb_and", 96, 104, "wrap_binaryfunc_r", true, "__rand__($self, value, /)\n--\n\nReturn value&self."⟩,
  ⟨"__xor__", "nb_xor", 96, 112, "wrap_binaryfunc_l", true, "__xor__($self, value, /)\n--\n\nReturn self^value."⟩,
  ⟨"__rxor__", "nb_xor", 96, 112, "wrap_binaryfunc_r", true, "__rxor__($self, value, /)\n--\n\nReturn value^self."⟩,
  ⟨"__or__", "nb_or", 96, 120, "wrap_binaryfunc_l", true, "__or__($self, value, /)\n--\n\nReturn self|value."⟩,
  ⟨"__ror__", "nb_or", 96, 120, "wrap_binaryfunc_r", true, "__ror__($self, value, /)\n--\n\nReturn value|self."⟩,
  ⟨"__int__", "nb_int", 96, 128, "wrap_unaryfunc", true, "__int__($self, /)\n--\n\nint(self)"⟩,
  ⟨"__float__", "nb_float", 96, 144, "wrap_unaryfunc", true, "__float__($self, /)\n--\n\nfloat(self)"⟩,
  ⟨"__iadd__", "nb_inplace_add", 96, 152, "wrap_binaryfunc", true, "__iadd__($self, value, /)\n--\n\nReturn self+=value."⟩,
  ⟨"__isub__", "nb_inplace_subtract", 96, 160, "wrap_binaryfunc", true, "__isub__($self, value, /)\n--\n\nReturn self-=value."⟩,
  ⟨"__imul__", "nb_inplace_multiply", 96, 168, "wrap_binaryfunc", true, "__imul__($self, value, /)\n--\n\nReturn self*=value."⟩,
  ⟨"__imod__", "nb_inplace_remainder", 96, 176, "wrap_binaryfunc", true, "__imod__($self, value, /)\n--\n\nReturn self%=value."⟩,
  ⟨"__ipow__", "nb_inplace_power", 96, 184, "wrap_ternaryfunc", true, "__ipow__($self, value, /)\n--\n\nReturn self**=value."⟩,
  ⟨"__ilshift__", "nb_inplace_lshift", 96, 192, "wrap_binaryfunc", true, "__ilshift__($self, value, /)\n--\n\nReturn self<<=value."⟩,
  ⟨"__irshift__", "nb_inplace_rshift", 96, 200, "wrap_binaryfunc", true, "__irshift__($self, value, /)\n--\n\nReturn self>>=value."⟩,
  ⟨"__iand__", "nb_inplace_and", 96, 208, "wrap_binaryfunc", true, "__iand__($self, value, /)\n--\n\nReturn self&=value."⟩,
  ⟨"__ixor__", "nb_inplace_xor", 96, 216, "wrap_binaryfunc", true, "__ixor__($self, value, /)\n--\n\nReturn self^=value."⟩,
  ⟨"__ior__", "nb_inplace_or", 96, 224, "wrap_binaryfunc", true, "__ior__($self, value, /)\n--\n\nReturn self|=value."⟩,
  ⟨"__floordiv__", "nb_floor_divide", 96, 232, "wrap_binaryfunc_l", true, "__floordiv__($self, value, /)\n--\n\nReturn self//value."⟩,
  ⟨"__rfloordiv__", "nb_floor_divide", 96, 232, "wrap_binaryfunc_r", true, "__rfloordiv__($self, value, /)\n--\n\nReturn value//self."⟩]
private def slotDefs3 : Array SlotDef := #[
  ⟨"__truediv__", "nb_true_divide", 96, 240, "wrap_binaryfunc_l", true, "__truediv__($self, value, /)\n--\n\nReturn self/value."⟩,
  ⟨"__rtruediv__", "nb_true_divide", 96, 240, "wrap_binaryfunc_r", true, "__rtruediv__($self, value, /)\n--\n\nReturn value/self."⟩,
  ⟨"__ifloordiv__", "nb_inplace_floor_divide", 96, 248, "wrap_binaryfunc", true, "__ifloordiv__($self, value, /)\n--\n\nReturn self//=value."⟩,
  ⟨"__itruediv__", "nb_inplace_true_divide", 96, 256, "wrap_binaryfunc", true, "__itruediv__($self, value, /)\n--\n\nReturn self/=value."⟩,
  ⟨"__index__", "nb_index", 96, 264, "wrap_unaryfunc", true, "__index__($self, /)\n--\n\nReturn self converted to an integer, if self is suitable for use as an index into a list."⟩,
  ⟨"__matmul__", "nb_matrix_multiply", 96, 272, "wrap_binaryfunc_l", true, "__matmul__($self, value, /)\n--\n\nReturn self@value."⟩,
  ⟨"__rmatmul__", "nb_matrix_multiply", 96, 272, "wrap_binaryfunc_r", true, "__rmatmul__($self, value, /)\n--\n\nReturn value@self."⟩,
  ⟨"__imatmul__", "nb_inplace_matrix_multiply", 96, 280, "wrap_binaryfunc", true, "__imatmul__($self, value, /)\n--\n\nReturn self@=value."⟩,
  ⟨"__len__", "mp_length", 112, 0, "wrap_lenfunc", true, "__len__($self, /)\n--\n\nReturn len(self)."⟩,
  ⟨"__getitem__", "mp_subscript", 112, 8, "wrap_binaryfunc", true, "__getitem__($self, key, /)\n--\n\nReturn self[key]."⟩,
  ⟨"__setitem__", "mp_ass_subscript", 112, 16, "wrap_objobjargproc", true, "__setitem__($self, key, value, /)\n--\n\nSet self[key] to value."⟩,
  ⟨"__delitem__", "mp_ass_subscript", 112, 16, "wrap_delitem", true, "__delitem__($self, key, /)\n--\n\nDelete self[key]."⟩,
  ⟨"__len__", "sq_length", 104, 0, "wrap_lenfunc", true, "__len__($self, /)\n--\n\nReturn len(self)."⟩,
  ⟨"__add__", "sq_concat", 104, 8, "wrap_binaryfunc", false, "__add__($self, value, /)\n--\n\nReturn self+value."⟩,
  ⟨"__mul__", "sq_repeat", 104, 16, "wrap_indexargfunc", false, "__mul__($self, value, /)\n--\n\nReturn self*value."⟩,
  ⟨"__rmul__", "sq_repeat", 104, 16, "wrap_indexargfunc", false, "__rmul__($self, value, /)\n--\n\nReturn value*self."⟩,
  ⟨"__getitem__", "sq_item", 104, 24, "wrap_sq_item", true, "__getitem__($self, key, /)\n--\n\nReturn self[key]."⟩,
  ⟨"__setitem__", "sq_ass_item", 104, 40, "wrap_sq_setitem", true, "__setitem__($self, key, value, /)\n--\n\nSet self[key] to value."⟩,
  ⟨"__delitem__", "sq_ass_item", 104, 40, "wrap_sq_delitem", true, "__delitem__($self, key, /)\n--\n\nDelete self[key]."⟩,
  ⟨"__contains__", "sq_contains", 104, 56, "wrap_objobjproc", true, "__contains__($self, key, /)\n--\n\nReturn bool(key in self)."⟩,
  ⟨"__iadd__", "sq_inplace_concat", 104, 64, "wrap_binaryfunc", false, "__iadd__($self, value, /)\n--\n\nImplement self+=value."⟩,
  ⟨"__imul__", "sq_inplace_repeat", 104, 72, "wrap_indexargfunc", false, "__imul__($self, value, /)\n--\n\nImplement self*=value."⟩]
def slotDefs : Array SlotDef := slotDefs0 ++ slotDefs1 ++ slotDefs2 ++ slotDefs3

/-- Slots by number (`Py_tp_new`...), from 1: name, offset in the structure, offset of the pointer to it or 0. -/
def slotIds : Array (String × USize × USize) := #[
  ("bf_getbuffer", 0, 160), ("bf_releasebuffer", 8, 160), ("mp_ass_subscript", 16, 112), ("mp_length", 0, 112),
  ("mp_subscript", 8, 112), ("nb_absolute", 64, 96), ("nb_add", 0, 96), ("nb_and", 104, 96),
  ("nb_bool", 72, 96), ("nb_divmod", 32, 96), ("nb_float", 144, 96), ("nb_floor_divide", 232, 96),
  ("nb_index", 264, 96), ("nb_inplace_add", 152, 96), ("nb_inplace_and", 208, 96), ("nb_inplace_floor_divide", 248, 96),
  ("nb_inplace_lshift", 192, 96), ("nb_inplace_multiply", 168, 96), ("nb_inplace_or", 224, 96), ("nb_inplace_power", 184, 96),
  ("nb_inplace_remainder", 176, 96), ("nb_inplace_rshift", 200, 96), ("nb_inplace_subtract", 160, 96), ("nb_inplace_true_divide", 256, 96),
  ("nb_inplace_xor", 216, 96), ("nb_int", 128, 96), ("nb_invert", 80, 96), ("nb_lshift", 88, 96),
  ("nb_multiply", 16, 96), ("nb_negative", 48, 96), ("nb_or", 120, 96), ("nb_positive", 56, 96),
  ("nb_power", 40, 96), ("nb_remainder", 24, 96), ("nb_rshift", 96, 96), ("nb_subtract", 8, 96),
  ("nb_true_divide", 240, 96), ("nb_xor", 112, 96), ("sq_ass_item", 40, 104), ("sq_concat", 8, 104),
  ("sq_contains", 56, 104), ("sq_inplace_concat", 64, 104), ("sq_inplace_repeat", 72, 104), ("sq_item", 24, 104),
  ("sq_length", 0, 104), ("sq_repeat", 16, 104), ("tp_alloc", 304, 0), ("tp_base", 256, 0),
  ("tp_bases", 336, 0), ("tp_call", 128, 0), ("tp_clear", 192, 0), ("tp_dealloc", 48, 0),
  ("tp_del", 376, 0), ("tp_descr_get", 272, 0), ("tp_descr_set", 280, 0), ("tp_doc", 176, 0),
  ("tp_getattr", 64, 0), ("tp_getattro", 144, 0), ("tp_hash", 120, 0), ("tp_init", 296, 0),
  ("tp_is_gc", 328, 0), ("tp_iter", 216, 0), ("tp_iternext", 224, 0), ("tp_methods", 232, 0),
  ("tp_new", 312, 0), ("tp_repr", 88, 0), ("tp_richcompare", 200, 0), ("tp_setattr", 72, 0),
  ("tp_setattro", 152, 0), ("tp_str", 136, 0), ("tp_traverse", 184, 0), ("tp_members", 240, 0),
  ("tp_getset", 248, 0), ("tp_free", 320, 0), ("nb_matrix_multiply", 272, 96), ("nb_inplace_matrix_multiply", 280, 96),
  ("am_await", 0, 80), ("am_aiter", 8, 80), ("am_anext", 16, 80), ("tp_finalize", 392, 0),
  ("am_send", 24, 80)]

end LeanPython.VM.Capi
