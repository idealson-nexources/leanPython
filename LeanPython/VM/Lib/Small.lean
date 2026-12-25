/- Small modules: `_statistics`, `xxsubtype`, `ossaudiodev` (sound cards driven through OSS). -/
import LeanPython.VM.Lib.Posix
set_option autoImplicit false

namespace LeanPython.VM.SmallMod
open Ffi

-- ============================================================
-- _statistics
-- ============================================================

/-- Value at `r` of the polynomial with these coefficients, the highest degree first. -/
def poly (cs : List Float) (r : Float) : Float := match cs with | [] => 0 | c :: cs => cs.foldl (fun x c => x * r + c) c

/-- Inverse of the cumulative distribution of a normal law (Wichura's algorithm AS241). -/
def invCdf (p mu sigma : Float) : Option Float := do
  if p <= 0 || p >= 1 then none
  let q := p - 0.5
  if q.abs <= 0.425 then
    let r := 0.180625 - q * q
    let num := poly [2509.0809287301227, 33430.57558358813, 67265.7709270087, 45921.95393154987, 13731.69376550946, 1971.5909503065513, 133.14166789178438, 3.3871328727963665] r * q
    let den := poly [5226.495278852854, 28729.085735721943, 39307.89580009271, 21213.794301586597, 5394.196021424751, 687.1870074920579, 42.31333070160091, 1.0] r
    if den == 0 then none
    return mu + num / den * sigma
  let r := if q <= 0 then p else 1 - p
  if r <= 0 || r >= 1 then none
  let r := (-r.log).sqrt
  let (num, den) := if r <= 5 then
      let r := r - 1.6
      (poly [0.0007745450142783414, 0.022723844989269184, 0.2417807251774506, 1.2704582524523684, 3.6478483247632045, 5.769497221460691, 4.630337846156546, 1.4234371107496835] r,
       poly [1.0507500716444169e-09, 0.0005475938084995345, 0.015198666563616457, 0.14810397642748008, 0.6897673349851, 1.6763848301838038, 2.053191626637759, 1.0] r)
    else
      let r := r - 5
      (poly [2.0103343992922881e-07, 2.7115555687434876e-05, 0.0012426609473880784, 0.026532189526576124, 0.29656057182850487, 1.7848265399172913, 5.463784911164114, 6.657904643501103] r,
       poly [2.0442631033899397e-15, 1.421511758316446e-07, 1.8463183175100548e-05, 0.0007868691311456133, 0.014875361290850615, 0.1369298809227358, 0.599832206555888, 1.0] r)
  if den == 0 then none
  let x := num / den
  return mu + (if q < 0 then -x else x) * sigma

initialize defMod "_statistics" do return [
  ← fnS "_statistics" "_normal_dist_inv_cdf" "p, mu, sigma, /" fun a => do
    match invCdf (← toFloat a[0]!) (← toFloat a[1]!) (← toFloat a[2]!) with
    | some x => return .float x
    | none => valueError "inv_cdf undefined for these parameters"]

-- ============================================================
-- xxsubtype
-- ============================================================

/-- Subclass of a built-in class with one more field, `state`, kept in a hidden slot. -/
def mkSpam (name : String) (base : Value) : BaseIO Value := do
  let t ← mkCls "xxsubtype" name base
  let .cls r := t | return t
  let i := (← rdCls r).nslots
  modCls r ({ · with nslots := i + 1 })
  let get (v : Value) : M Value := do
    let .obj _ d _ := v | return .int 0
    return match (← rdDict d).slots[i]?.getD .unbound with | .unbound => .int 0 | x => x
  let set (v x : Value) : M Unit := do
    let .obj _ d _ := v | return
    modDict d fun d => { d with slots := (if d.slots.size ≤ i then d.slots ++ Array.replicate (i + 1 - d.slots.size) .unbound else d.slots).set! i x }
  regGet t "state" get (member := name == "spamdict")
  regS t "getstate" "" fun s _ => get s
  regS t "setstate" "state, /" fun s a => do set s (.int (← cInt a[0]!)); return .none
  reg t "__init__" fun a kw => do
    let some i ← lookupMro base "__init__" | return .none
    discard <| callKw i a kw
    set a[0]! (.int 0)
    return .none
  return t

initialize spamlistT : Value ← do
  let t ← mkSpam "spamlist" listT
  let special (self : Value) (a : Array Value) (kw : Kw) : M Value := do
    let kw ← if kw.isEmpty then pure Value.none else mkDict (Dict.ofStrs kw.toList)
    return .tuple #[self, .tuple a, kw]
  regClass t "classmeth" fun a kw => special a[0]! (a.extract 1 a.size) kw
  regStatic t "staticmeth" fun a kw => special .none a kw
  return t
initialize spamdictT : Value ← mkSpam "spamdict" dictT

initialize defMod "xxsubtype" do return [("spamlist", spamlistT), ("spamdict", spamdictT),
  ← fnS "xxsubtype" "bench" "obj, name, n=1000, /" fun a => do
    let .str name := a[1]!.prim | typeError s!"bench() argument 2 must be str, not {← typeName a[1]!}"
    let clock : M Int := c "clock"
    let t0 ← clock
    let n ← if a[2]! matches .unbound then pure 1000 else cInt a[2]!
    for _ in [0:n.toNat] do discard <| getattr a[0]! name
    return .float (Float.ofInt ((← clock) - t0) / 1000000)]

-- ============================================================
-- ossaudiodev
-- ============================================================

structure Oss where
  name : String := ""
  fd : Int := -1
  /-- as given to `open`: 0 read, 1 write, 2 both -/
  mode : Nat := 0
instance : Nonempty Oss := ⟨{}⟩

initialize ossError : Value ← mkExcClass "OSSAudioError" "ossaudiodev" (excT "Exception")
initialize ossT : Value ← do
  let t ← mkCls "ossaudiodev" "oss_audio_device" (final := true)
  if let .cls r := t then modCls r ({ · with hasDel := true })
  return t
initialize ossMixerT : Value ← do
  let t ← mkCls "ossaudiodev" "oss_mixer_device" (final := true)
  if let .cls r := t then modCls r ({ · with hasDel := true })
  return t

def ossErr {α : Type} (msg : String) : M α := do throw (← call ossError #[.str msg])
/-- Descriptor of a device that is open. -/
def ossFd (v : Value) : M Int := do
  let d ← (← payload Oss v).get
  if d.fd < 0 then valueError "Operation on closed OSS device."
  return d.fd
def ossClose (v : Value) : M Unit := do
  let r ← payload Oss v
  let d ← r.get
  if d.fd ≥ 0 then
    r.set { d with fd := -1 }
    discard <| blocking (c "close" #[.i d.fd])
/-- `ioctl` with a pointer to an `int`: what the driver leaves in it. -/
def ctlInt (fd : Int) (cmd : Nat) (x : Int := 0) (file : Value := .none) : M Int := do
  let b ← fresh (leBytes x 4)
  if (← ci "ioctl" #[.i fd, .i cmd, .b b]) == -1 then osErr file
  return i32 b 0
/-- `ioctl` that fills `n` bytes. -/
def ctlGet (fd : Int) (cmd n : Nat) : M ByteArray := do
  let b ← roomM n
  if (← ci "ioctl" #[.i fd, .i cmd, .b b]) == -1 then osErr
  return b
def ctl0 (fd : Int) (cmd : Nat) : M Value := do
  if (← blocking (ci "ioctl" #[.i fd, .i cmd, .i 0])) == -1 then osErr
  return .none
/-- Bytes of a sample on all channels, and the state of the output buffer: fragments, their size, free bytes. -/
def outState (fd : Int) : M (Int × Int × Int) := do
  let size ← match ← ctlInt fd 0xc0045005 with
    | 1 | 2 | 8 | 64 => pure 1
    | 16 | 32 | 128 | 256 => pure 2
    | _ => osErr
  let n ← ctlInt fd 0xc0045006
  if n == 0 then osErr
  let b ← ctlGet fd 0x8010500c 16
  return (size * n, i32 b 4 * i32 b 8, i32 b 12)

initialize do
  for t in [ossT, ossMixerT] do
    reg t "__del__" fun a _ => do ossClose a[0]!; return .none
    regS t "close" "" fun s _ => do ossClose s; return .none
    regS t "fileno" "" fun s _ => return .int (← ossFd s)
    regS t "__enter__" "" fun s _ => return s
    reg t "__exit__" fun a _ => do discard <| callMeth a[0]! "close" #[]; return .none
  let t := ossT
  regGet t "name" (member := true) fun v => return .str (← (← payload Oss v).get).name
  regGet t "closed" fun v => return .bool ((← (← payload Oss v).get).fd < 0)
  regGet t "mode" fun v => return .str (["r", "w", "rw"][(← (← payload Oss v).get).mode]!)
  regS t "read" "size, /" fun s a => do
    let fd ← ossFd s
    let n ← ssize a[0]!
    if n < 0 then raise "SystemError" "Negative size passed to PyBytes_FromStringAndSize"
    return .bytes (← fdRead fd n.toNat)
  regS t "write" "data, /" fun s a => do return .int (← fdWrite (← ossFd s) (← bufArg a[0]!))
  regS t "writeall" "data, /" fun s a => do
    let fd ← ossFd s
    let mut b ← bufArg a[0]!
    while b.size > 0 do
      -- wait until the device takes data
      let p ← fresh (leBytes fd 4 ++ leBytes 4 4)
      discard <| sys "poll" #[.b p, .i 1, .i (-1)]
      let n ← try fdWrite fd b catch e => if ← isExc e "BlockingIOError" then pure 0 else throw e
      b := b.extract n b.size
    return .none
  regS t "nonblock" "" fun s _ => do ctl0 (← ossFd s) 0x500e
  regS t "getfmts" "" fun s _ => return .int (← ctlInt (← ossFd s) 0x8004500b)
  for (n, cmd) in [("setfmt", 0xc0045005), ("channels", 0xc0045006), ("speed", 0xc0045002)] do
    regS t n "arg, /" fun s a => do return .int (← ctlInt (← ossFd s) cmd (← cInt a[0]!))
  for (n, cmd) in [("sync", 0x5001), ("flush", 0x5001), ("reset", 0x5000), ("post", 0x5008)] do
    regS t n "" fun s _ => do ctl0 (← ossFd s) cmd
  regS t "setparameters" "format, nchannels, samplerate, strict=False, /" fun s a => do
    let fd ← ossFd s
    let want ← (a.extract 0 3).mapM cInt
    let strict ← optBool a[3]! false
    let mut out := #[]
    for (cmd, what, x) in [(0xc0045005, "format", want[0]!), (0xc0045006, "channels", want[1]!), (0xc0045002, "rate", want[2]!)] do
      let r ← ctlInt fd cmd x
      if strict && r != x then ossErr s!"unable to set requested {what} (wanted {x}, got {r})"
      out := out.push (.int r)
    return .tuple out
  regS t "bufsize" "" fun s _ => do let (n, total, _) ← outState (← ossFd s); return .int (total.tdiv n)
  regS t "obufcount" "" fun s _ => do let (n, total, free) ← outState (← ossFd s); return .int ((total - free).tdiv n)
  regS t "obuffree" "" fun s _ => do let (n, _, free) ← outState (← ossFd s); return .int (free.tdiv n)
  regS t "getptr" "" fun s _ => do
    let fd ← ossFd s
    let b ← ctlGet fd (if (← (← payload Oss s).get).mode == 0 then 0x800c5011 else 0x800c5012) 12
    return .tuple #[.int (i32 b 0), .int (i32 b 4), .int (i32 b 8)]
  let t := ossMixerT
  for (n, cmd) in [("controls", 0x80044dfe), ("stereocontrols", 0x80044dfb), ("reccontrols", 0x80044dfd), ("get_recsrc", 0x80044dff)] do
    regS t n "" fun s _ => return .int (← ctlInt (← ossFd s) cmd)
  regS t "set_recsrc" "arg, /" fun s a => do return .int (← ctlInt (← ossFd s) 0xc0044dff (← cInt a[0]!))
  let chan (v : Value) : M Nat := do
    let n ← cInt v
    if n < 0 || n > 25 then ossErr "Invalid mixer channel specified."
    return n.toNat
  let pair (x : Int) : Value := .tuple #[.int (x % 256), .int (x / 256 % 256)]
  regS t "get" "channel, /" fun s a => do
    let fd ← ossFd s
    return pair (← ctlInt fd (0x80044d00 + (← chan a[0]!)))
  regS t "set" "channel, volumes, /" fun s a => do
    let fd ← ossFd s
    let .tuple #[l, r] := a[1]!.prim | typeError s!"argument 2 must be 2-item sequence, not {← typeName a[1]!}"
    let (l, r) := (← cInt l, ← cInt r)
    let ch ← chan a[0]!
    if l < 0 || r < 0 || l > 100 || r > 100 then ossErr "Volumes must be between 0 and 100."
    return pair (← ctlInt fd (0xc0044d00 + ch) (r * 256 + l))

def ossStr (v : Value) (i : Nat) : M String := do
  let .str s := v.prim | typeError s!"open() argument {i} must be str, not {← typeName v}"
  return s
def ossEnv (var dflt : String) : M String := return ((← IO.getEnv var).getD dflt)

initialize if !isMac then defMod "ossaudiodev" do
  issue "DeprecationWarning" "'ossaudiodev' is deprecated and slated for removal in Python 3.13"
  let ints (l : List (String × Nat)) : List (String × Value) := l.map fun (n, x) => (n, .int x)
  return [("error", ossError), ("OSSAudioError", ossError),
    ("control_labels", ← mkList (#["Vol  ", "Bass ", "Trebl", "Synth", "Pcm  ", "Spkr ", "Line ", "Mic  ", "CD   ", "Mix  ", "Pcm2 ", "Rec  ", "IGain", "OGain", "Line1", "Line2", "Line3", "Digital1",
      "Digital2", "Digital3", "PhoneIn", "PhoneOut", "Video", "Radio", "Monitor"].map .str)),
    ("control_names", ← mkList (#["vol", "bass", "treble", "synth", "pcm", "speaker", "line", "mic", "cd", "mix", "pcm2", "rec", "igain", "ogain", "line1", "line2", "line3", "dig1", "dig2", "dig3",
      "phin", "phout", "video", "radio", "monitor"].map .str)),
    ← fnS "ossaudiodev" "open" "device, mode=, /" fun a => do
      let x ← ossStr a[0]! 1
      let (dev, mode) ← if a[1]! matches .unbound then pure (none, x) else pure (some x, ← ossStr a[1]! 2)
      let some m := ["r", "w", "rw"].idxOf? mode | ossErr "mode must be 'r', 'w', or 'rw'"
      let name ← match dev with | some d => pure d | none => ossEnv "AUDIODEV" "/dev/dsp"
      let file := Value.str name
      -- not blocking when the device is busy (O_NONBLOCK, O_CLOEXEC), but blocking afterwards
      let fd ← sys "open" #[z name.toUTF8, .i ((m : Int) + 0x80800)] file
      try
        if (← ci "fcntl" #[.i fd, .i 4, .i 0]) == -1 then osErr file
        discard <| ctlInt fd 0x8004500b 0 file
      catch e =>
        discard <| c "close" #[.i fd]
        throw e
      mkInst ossT ({ name, fd, mode := m } : Oss),
    ← fnS "ossaudiodev" "openmixer" "device=, /" fun a => do
      let name ← if a[0]! matches .unbound then ossEnv "MIXERDEV" "/dev/mixer" else ossStr a[0]! 1
      let fd ← sys "open" #[z name.toUTF8, .i 0x80002] (.str name)
      mkInst ossMixerT ({ name, fd } : Oss)] ++ ints [
    ("AFMT_QUERY", 0), ("AFMT_MU_LAW", 1), ("AFMT_A_LAW", 2), ("AFMT_IMA_ADPCM", 4), ("AFMT_U8", 8), ("AFMT_S16_LE", 16), ("AFMT_S16_BE", 32), ("AFMT_S8", 64),
    ("AFMT_U16_LE", 128), ("AFMT_U16_BE", 256), ("AFMT_MPEG", 512), ("AFMT_AC3", 1024), ("AFMT_S16_NE", 16), ("SOUND_MIXER_NRDEVICES", 25), ("SOUND_MIXER_VOLUME", 0),
    ("SOUND_MIXER_BASS", 1), ("SOUND_MIXER_TREBLE", 2), ("SOUND_MIXER_SYNTH", 3), ("SOUND_MIXER_PCM", 4), ("SOUND_MIXER_SPEAKER", 5), ("SOUND_MIXER_LINE", 6),
    ("SOUND_MIXER_MIC", 7), ("SOUND_MIXER_CD", 8), ("SOUND_MIXER_IMIX", 9), ("SOUND_MIXER_ALTPCM", 10), ("SOUND_MIXER_RECLEV", 11), ("SOUND_MIXER_IGAIN", 12),
    ("SOUND_MIXER_OGAIN", 13), ("SOUND_MIXER_LINE1", 14), ("SOUND_MIXER_LINE2", 15), ("SOUND_MIXER_LINE3", 16), ("SOUND_MIXER_DIGITAL1", 17), ("SOUND_MIXER_DIGITAL2", 18),
    ("SOUND_MIXER_DIGITAL3", 19), ("SOUND_MIXER_PHONEIN", 20), ("SOUND_MIXER_PHONEOUT", 21), ("SOUND_MIXER_VIDEO", 22), ("SOUND_MIXER_RADIO", 23),
    ("SOUND_MIXER_MONITOR", 24), ("SNDCTL_COPR_HALT", 3222553351), ("SNDCTL_COPR_LOAD", 3484435201), ("SNDCTL_COPR_RCODE", 3222553347), ("SNDCTL_COPR_RCVMSG", 2409906953),
    ("SNDCTL_COPR_RDATA", 3222553346), ("SNDCTL_COPR_RESET", 17152), ("SNDCTL_COPR_RUN", 3222553350), ("SNDCTL_COPR_SENDMSG", 3483648776), ("SNDCTL_COPR_WCODE", 1075069701),
    ("SNDCTL_COPR_WDATA", 1075069700), ("SNDCTL_DSP_BIND_CHANNEL", 3221508161), ("SNDCTL_DSP_CHANNELS", 3221508102), ("SNDCTL_DSP_GETBLKSIZE", 3221508100),
    ("SNDCTL_DSP_GETCAPS", 2147766287), ("SNDCTL_DSP_GETCHANNELMASK", 3221508160), ("SNDCTL_DSP_GETFMTS", 2147766283), ("SNDCTL_DSP_GETIPTR", 2148290577),
    ("SNDCTL_DSP_GETISPACE", 2148552717), ("SNDCTL_DSP_GETODELAY", 2147766295), ("SNDCTL_DSP_GETOPTR", 2148290578), ("SNDCTL_DSP_GETOSPACE", 2148552716),
    ("SNDCTL_DSP_GETSPDIF", 2147766339), ("SNDCTL_DSP_GETTRIGGER", 2147766288), ("SNDCTL_DSP_MAPINBUF", 2148552723), ("SNDCTL_DSP_MAPOUTBUF", 2148552724),
    ("SNDCTL_DSP_NONBLOCK", 20494), ("SNDCTL_DSP_POST", 20488), ("SNDCTL_DSP_PROFILE", 1074024471), ("SNDCTL_DSP_RESET", 20480), ("SNDCTL_DSP_SAMPLESIZE", 3221508101),
    ("SNDCTL_DSP_SETDUPLEX", 20502), ("SNDCTL_DSP_SETFMT", 3221508101), ("SNDCTL_DSP_SETFRAGMENT", 3221508106), ("SNDCTL_DSP_SETSPDIF", 1074024514),
    ("SNDCTL_DSP_SETSYNCRO", 20501), ("SNDCTL_DSP_SETTRIGGER", 1074024464), ("SNDCTL_DSP_SPEED", 3221508098), ("SNDCTL_DSP_STEREO", 3221508099),
    ("SNDCTL_DSP_SUBDIVIDE", 3221508105), ("SNDCTL_DSP_SYNC", 20481), ("SNDCTL_FM_4OP_ENABLE", 1074024719), ("SNDCTL_FM_LOAD_INSTR", 1076384007),
    ("SNDCTL_MIDI_INFO", 3228848396), ("SNDCTL_MIDI_MPUCMD", 3223416066), ("SNDCTL_MIDI_MPUMODE", 3221515521), ("SNDCTL_MIDI_PRETIME", 3221515520),
    ("SNDCTL_SEQ_CTRLRATE", 3221508355), ("SNDCTL_SEQ_GETINCOUNT", 2147766533), ("SNDCTL_SEQ_GETOUTCOUNT", 2147766532), ("SNDCTL_SEQ_GETTIME", 2147766547),
    ("SNDCTL_SEQ_NRMIDIS", 2147766539), ("SNDCTL_SEQ_NRSYNTHS", 2147766538), ("SNDCTL_SEQ_OUTOFBAND", 1074286866), ("SNDCTL_SEQ_PANIC", 20753),
    ("SNDCTL_SEQ_PERCMODE", 1074024710), ("SNDCTL_SEQ_RESET", 20736), ("SNDCTL_SEQ_RESETSAMPLES", 1074024713), ("SNDCTL_SEQ_SYNC", 20737),
    ("SNDCTL_SEQ_TESTMIDI", 1074024712), ("SNDCTL_SEQ_THRESHOLD", 1074024717), ("SNDCTL_SYNTH_CONTROL", 3483652373), ("SNDCTL_SYNTH_ID", 3230421268),
    ("SNDCTL_SYNTH_INFO", 3230421250), ("SNDCTL_SYNTH_MEMAVL", 3221508366), ("SNDCTL_SYNTH_REMOVESAMPLE", 3222032662), ("SNDCTL_TMR_CONTINUE", 21508),
    ("SNDCTL_TMR_METRONOME", 1074025479), ("SNDCTL_TMR_SELECT", 1074025480), ("SNDCTL_TMR_SOURCE", 3221509126), ("SNDCTL_TMR_START", 21506), ("SNDCTL_TMR_STOP", 21507),
    ("SNDCTL_TMR_TEMPO", 3221509125), ("SNDCTL_TMR_TIMEBASE", 3221509121)]

end LeanPython.VM.SmallMod
