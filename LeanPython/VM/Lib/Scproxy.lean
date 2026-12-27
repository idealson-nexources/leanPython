/- `_scproxy`: the proxies of the settings of macOS, after `_scproxy.c`; the module exists there only. -/
import LeanPython.VM.Lib.Posix
set_option autoImplicit false

namespace LeanPython.VM.ScproxyMod
open Ffi

def load : BaseIO Bool := do
  if !isMac then return false
  openLib [] ["/System/Library/Frameworks/SystemConfiguration.framework/SystemConfiguration"]

/-- UTF-8 as Core Foundation names it. -/
def utf8 : Int := 0x08000100
def release (p : Int) : M Unit := do discard <| c "CFRelease" #[.i p]

/-- What the dictionary has for a key; it stays the dictionary's. 0: nothing. -/
def look (d : Int) (key : String) : M Int := do
  let k ← c "CFStringCreateWithCString" #[.null, z key.toUTF8, .i utf8]
  if k == 0 then outOfMemory
  let v ← c "CFDictionaryGetValue" #[.i d, .i k]
  release k
  return v

def number (v : Int) : M Int := do
  let b ← room 8
  -- `kCFNumberSInt32Type`
  if (← c "CFNumberGetValue" #[.i v, .i 3, .b b]) % 256 == 0 then return 0
  return i32 b 0

def text (v : Int) : M Value := do
  let n ← c "CFStringGetMaximumSizeForEncoding" #[.i (← c "CFStringGetLength" #[.i v]), .i utf8]
  let b ← roomM (n + 1).toNat
  if (← c "CFStringGetCString" #[.i v, .b b, .i (n + 1), .i utf8]) % 256 == 0 then return .none
  return mkText (fsDecode (upToNul b))

def withProxies (f : Int → M Value) : M Value := do
  discard <| load
  let d ← blocking "SCDynamicStoreCopyProxies" #[.null]
  if d == 0 then return .none
  try f d finally release d

initialize if isMac then defMod "_scproxy" do
  return [
    ← fnS "_scproxy" "_get_proxy_settings" "" fun _ => withProxies fun d => do
      let simple ← look d "ExcludeSimpleHostnames"
      let simple ← if simple == 0 then pure 0 else number simple
      let mut out := [("exclude_simple", Value.bool (simple != 0))]
      let l ← look d "ExceptionsList"
      if l != 0 then
        let n ← c "CFArrayGetCount" #[.i l]
        let mut xs := #[]
        for i in [0:n.toNat] do
          let x ← c "CFArrayGetValueAtIndex" #[.i l, .i i]
          xs := xs.push (← if x == 0 then pure .none else text x)
        out := out ++ [("exceptions", .tuple xs)]
      mkDict (Dict.ofStrs out),
    ← fnS "_scproxy" "_get_proxies" "" fun _ => withProxies fun d => do
      let mut out := []
      for (name, key) in [("http", "HTTP"), ("https", "HTTPS"), ("ftp", "FTP"), ("gopher", "Gopher")] do
        let on ← look d (key ++ "Enable")
        if on != 0 then if (← number on) != 0 then
          let host ← look d (key ++ "Proxy")
          if host != 0 then if let some h := (← text host).text? then
            let port ← look d (key ++ "Port")
            let port ← if port == 0 then pure "" else do pure s!":{← number port}"
            out := out ++ [(name, mkText s!"http://{h}{port}")]
      mkDict (Dict.ofStrs out)]

end LeanPython.VM.ScproxyMod
