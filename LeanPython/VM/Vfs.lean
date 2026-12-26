/- The embedded library seen as files: paths below `<executable>/lib` name them, so that code that reads its own data
(`open`, `os.stat`, `importlib.resources`…) works without anything being unpacked. -/
import LeanPython.VM.Ffi
import LeanPython.VM.Mod
set_option autoImplicit false

namespace LeanPython.VM.Vfs
open Ffi

/-- Directory that holds the library, empty when the library is on disk. -/
initialize root : Cell String ← mkCell ""
/-- Contents of a file: text, or bytes as the characters below 256. -/
inductive Src where
  | text (s : String)
  | raw (s : String)
def Src.bytes : Src → ByteArray
  | .text s => s.toUTF8
  | .raw s => s.foldl (fun b c => b.push c.toNat.toUInt8) (.emptyWithCapacity s.length)
/-- Lists all files by their path below `root`. -/
initialize lister : Cell (BaseIO (Array (String × Src))) ← mkCell (pure #[])

structure Tree where
  files : Std.HashMap String Src := {}
  /-- Names in each directory; is it a directory itself? -/
  dirs : Std.HashMap String (Array (String × Bool)) := {}
initialize tree : Cell (Option Tree) ← mkCell none
def theTree : BaseIO Tree := do
  if let some t ← tree.get then return t
  let mut t : Tree := { dirs := ({} : Std.HashMap String (Array (String × Bool))).insert "" #[] }
  for (p, s) in ← (← lister.get) do
    t := { t with files := t.files.insert p s }
    let mut p := p
    let mut dir := false
    repeat
      let parts := p.splitOn "/"
      let up := "/".intercalate parts.dropLast
      let known := t.dirs.contains up
      t := { t with dirs := t.dirs.insert up ((t.dirs[up]?.getD #[]).push (parts.getLast!, dir)) }
      if known then break
      p := up
      dir := true
  tree.set (some t)
  return t

inductive Node where
  | file (s : Src)
  | dir (names : Array (String × Bool))

/-- What a path names: `none` if it is not below `root`, `some none` if nothing is there. The number identifies the node. -/
def find (p : ByteArray) : BaseIO (Option (Option Node × Nat)) := do
  let r ← root.get
  if r.isEmpty || p.size < r.utf8ByteSize then return none
  let some s := String.fromUTF8? p | return none
  if !s.startsWith r then return none
  let rest := (s.drop r.length).toString
  if !rest.isEmpty && !rest.startsWith "/" then return none
  let mut out : Array String := #[]
  for x in rest.splitOn "/" do
    if x == ".." then
      if out.isEmpty then return none
      out := out.pop
    else if x != "" && x != "." then out := out.push x
  let k := "/".intercalate out.toList
  let t ← theTree
  let id := (hash k).toNat % 0x7FFFFFFF + 1
  match t.files[k]? with
  | some f => return some (some (.file f), id)
  | none => return some (t.dirs[k]?.map .dir, id)

/-- Result of `statx` for a node. -/
def stat (n : Node) (id : Nat) : ByteArray := Id.run do
  let (mode, size) := match n with | .file s => (0o100644, s.bytes.size) | .dir _ => (0o040755, 4096)
  let mut b := zeroPad .empty 256
  let put (b : ByteArray) (o : Nat) (v : Nat) (len : Nat) : ByteArray := (leBytes v len).copySlice 0 b o len
  b := put b 4 4096 4
  b := put b 16 1 4
  b := put b 28 mode 2
  b := put b 32 id 8
  b := put b 40 size 8
  b := put b 48 ((size + 511) / 512) 8
  for o in [64, 96, 112] do b := put b o 1767225600 8
  return b

/-- macOS has no `memfd_create`: a file of `/tmp` that loses its name at once. -/
def tmpFd : M Int := do
  let name ← fresh (z' "/tmp/leanpython.XXXXXXXX")
  let fd := int32 (← sys "mkostemp" #[.b name, .i 0x1000000])
  discard <| c "unlink" #[.b name]
  return fd
where z' (s : String) : ByteArray := s.toUTF8.push 0

/-- Name of the anonymous files, which `/proc/self/fd` shows: what is written to one would be lost. -/
def memName : String := "leanpython library"
def isMem (fd : Int) : M Bool := do
  if isMac then return false
  let b ← room 64
  let n ← ci "readlink" #[z s!"/proc/self/fd/{fd}".toUTF8, .b b, .i 64]
  return n > 0 && (b.extract 0 n.toNat).toList.take (memName.length + 7) == s!"/memfd:{memName}".toUTF8.toList

/-- Extended attributes of a file of ours, as Linux has them where nothing can be written: there are none. The size of the answer. -/
def xattr (call : String) (attr : ByteArray) (size flags : Int) (missing : Bool) (obj : Value) : M Int := do
  let name := (String.fromUTF8? attr).getD "?"
  let bad (n : Int) : M Int := osErrN n obj
  if call == "setxattr" && !(flags == 0 || flags == 1 || flags == 2 || flags == 3) then return ← bad 22
  if call != "listxattr" && (attr.size == 0 || attr.size > 255) then return ← bad 34
  if call == "setxattr" && size > 65536 then return ← bad 7
  if missing then return ← bad 2
  match call with
  | "listxattr" => return 0
  | "getxattr" =>
    if name == "user." || name == "trusted." || name == "security." then bad 22
    else if ["user.", "trusted.", "security.", "system.posix_acl_"].any fun (p : String) => name.startsWith p then bad 61
    else bad 95
  | _ => bad 30

/-- Open for reading: a descriptor of an anonymous file with the same contents. `none` if the path is not one of ours. -/
def open? (p : ByteArray) (flags : Int) (obj : Value) (dirErr : Int := if isMac then 45 else 95) : M (Option Int) := do
  match ← find p with
  | none => return none
  | some (none, _) => if flags.toNat &&& (if isMac then 0x200 else 0o100) != 0 then osErrN 30 obj else osErrN 2 obj
  | some (some (.dir _), _) => osErrN (if flags.toNat &&& 3 != 0 then 21 else dirErr) obj
  | some (some (.file s), _) =>
    if flags.toNat &&& 3 != 0 then osErrN 30 obj
    if flags.toNat &&& (if isMac then 0x100000 else 0o200000) != 0 then osErrN 20 obj
    let b := s.bytes
    let fd ← if isMac then tmpFd else int32 <$> (sys "memfd_create" #[z memName.toUTF8, .i 1])
    let mut o := 0
    while Nat.blt o b.size do
      let n ← sys "write" #[.i fd, .b (b.extract o (o + 0x100000)), .i (min 0x100000 (b.size - o))]
      o := o + n.toNat
    discard <| c "lseek" #[.i fd, .i 0, .i 0]
    return some fd

end LeanPython.VM.Vfs
