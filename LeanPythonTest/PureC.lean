import Lean
import LeanPython.Interpreter.Embed
/-
A function that is no action has one answer for the same arguments, whatever the world: Lean takes it so, with no axiom and no law. When its code is in C, nobody proves it.
Here are **all** the functions of the interpreter (`Main.lean`, `LibPython.lean` and `PythonLib/Start.lean` apart, whose C is actions) that are written in C (`@[extern]`), or run another code than their own (`@[implemented_by]`), and are no actions. Each was read and is in one list:

* `values`: the answer is made of the arguments alone. Those that write in place do so in an object that nobody else has, and answer the same either way; those that take an index without a check need it in range, and those that take a count of characters need it right. The rounding of the processor is taken to be the usual one.
* `links`: an address or a text that stays the same as long as the process, whatever is asked. A table that stands in the C itself (`headPrim`, `beforePrim`) is one for each place that calls it: each has one caller.
* `others`: the answer or the effect is something else, with the reason why nothing false comes of it, or what is left.

A new function, one whose text changed (the number is the hash of the text in C, or of the body that runs instead; what these call is not in it), or one that is gone, fails here. To add one: read it, choose the list, put the line that the message gives.
What does not belong here at all: a function that counts references, tells the address of a value that is no handle, or reads a cell or a guard. It must be an action (`docs/kernel.md`, "What a function without an action promises").
-/
set_option autoImplicit false
open Lean Elab Command Meta

def values : List (Name × UInt64) := [
  (`LeanPython.VM.Capi.neg32, 15182563266862680175), (`LeanPython.VM.Capi.roomyPrim, 13260057205175525013), (`LeanPython.VM.Capi.swap, 7516028967166197252),
  (`LeanPython.VM.Capi.widePrim, 15031724550126524013), (`LeanPython.VM.Dec.divPrim, 15974671900636380920), (`LeanPython.VM.Dec.wordsPrim, 18021436878136341401),
  (`LeanPython.VM.Dict.addHashPrim, 5618511080550945355), (`LeanPython.VM.Dict.entryPrim, 1718258806082585649), (`LeanPython.VM.Dict.hashPrim, 1778212918079674302),
  (`LeanPython.VM.Dict.seekPrim, 11681794347694272517), (`LeanPython.VM.Dict.tablePrim, 15643837452758737237), (`LeanPython.VM.Dict.widthPrim, 2042851661716246023),
  (`LeanPython.VM.Fault.endsSo, 12925581578427032682), (`LeanPython.VM.Gc.goodSize, 3417799578515104886), (`LeanPython.VM.Hash.ld32, 8347363538738879430),
  (`LeanPython.VM.Hash.ld64, 9397438937002178819), (`LeanPython.VM.Hash.ld8, 7560195651714659618), (`LeanPython.VM.Hash.swap32, 5550278728082939533),
  (`LeanPython.VM.Hash.swap64, 7516028967166197252), (`LeanPython.VM.PickleMod.appendText, 8706457299182368571), (`LeanPython.VM.PickleMod.asciiPrim, 13678097148972635019),
  (`LeanPython.VM.Res.err, 7770398104643920919), (`LeanPython.VM.Res.fail, 13310025748099102241), (`LeanPython.VM.Res.get, 15107560660994662026),
  (`LeanPython.VM.Res.isErr, 5351396911223907483), (`LeanPython.VM.Res.never, 647686514850396096), (`LeanPython.VM.Res.ok, 5136764059028674522),
  (`LeanPython.VM.Sre.asciiAll, 5944155112382279553), (`LeanPython.VM.Sre.findPrim, 4228482916571443551), (`LeanPython.VM.Strings.dropBytePrim, 6715413616029467408),
  (`LeanPython.VM.Strings.replaceAllPrim, 16712486459617777522), (`LeanPython.VM.Tree.textAt, 10014056704838502308), (`LeanPython.VM.Uni.pieces, 4222975148552876649),
  (`LeanPython.VM.Zlib.adlerPrim, 200461942996525709), (`LeanPython.VM.Zlib.copyBackPrim, 16481891629439139616), (`LeanPython.VM.Zlib.crcPrim, 6544210286829092144),
  (`LeanPython.VM.Zlib.peekPrim, 6285549554576899030), (`LeanPython.VM.after, 15107560660994662026), (`LeanPython.VM.afterS, 15107560660994662026),
  (`LeanPython.VM.asciiPrim, 17773271734849425991), (`LeanPython.VM.asciiPrim, 2445986689149217383), (`LeanPython.VM.backPrim, 12337020851999604864),
  (`LeanPython.VM.beginsPrim, 9381446389310510208), (`LeanPython.VM.bytesLineEndPrim, 4010724405216201265), (`LeanPython.VM.charsBackPrim, 2008828989069230164),
  (`LeanPython.VM.charsPrim, 14442128762099066490), (`LeanPython.VM.charsPrim, 3583875384223166875), (`LeanPython.VM.chunkPrim, 17739810692917348311),
  (`LeanPython.VM.consPrim, 7965979243293907749), (`LeanPython.VM.countPrim, 6591254885950127759), (`LeanPython.VM.cutPrim, 3731183192953756829),
  (`LeanPython.VM.digitsPrim, 10698239982664431144), (`LeanPython.VM.docField, 3214466250178354351), (`LeanPython.VM.encWidePrim, 9875331439722526017),
  (`LeanPython.VM.endsPrim, 11242809410992299073), (`LeanPython.VM.erasePrim, 5247391935899232133), (`LeanPython.VM.forthPrim, 16358013790860163181),
  (`LeanPython.VM.hasByteBPrim, 840461103620990621), (`LeanPython.VM.hasBytePrim, 15346388545343244130), (`LeanPython.VM.hasTextPrim, 12687189909978940609),
  (`LeanPython.VM.hexPrim, 18359834441671131854), (`LeanPython.VM.insertPrim, 17796935715191013860), (`LeanPython.VM.isNegF, 8386499668613411843),
  (`LeanPython.VM.lastPrim, 12395347281372543404), (`LeanPython.VM.latin1Prim, 13240404550142597140), (`LeanPython.VM.mapPrim, 10611956477057643047),
  (`LeanPython.VM.mapTextPrim, 4872044908143261259), (`LeanPython.VM.memmem, 8352924865785871033), (`LeanPython.VM.ofRawBits, 8544253518598896919),
  (`LeanPython.VM.ofRawBits32, 14318237936776875111), (`LeanPython.VM.oneLimbPrim, 11953904087407607227), (`LeanPython.VM.padPrim, 6771070981365395080),
  (`LeanPython.VM.pickArrPrim, 18290667455845064109), (`LeanPython.VM.pickPrim, 10363232957637426195), (`LeanPython.VM.placePrim, 14936187715089232930),
  (`LeanPython.VM.placesPrim, 1626385159675537617), (`LeanPython.VM.plainFloat, 11154968862220345584), (`LeanPython.VM.plainTextPrim, 12451318017650776428),
  (`LeanPython.VM.printfPrim, 4489165416870721312), (`LeanPython.VM.putPrim, 10420947020732907371), (`LeanPython.VM.rawBits, 16400874782239062284),
  (`LeanPython.VM.rawBits32, 5767583810360760491), (`LeanPython.VM.rawKeyPrim, 5944155112382279553), (`LeanPython.VM.repPrim, 13186225054292999330),
  (`LeanPython.VM.repTextPrim, 1160859508574272998), (`LeanPython.VM.restPrim, 13620625716240428867), (`LeanPython.VM.samePackedPrim, 13785782499890777759),
  (`LeanPython.VM.shareNmPrim, 8775804142460798913), (`LeanPython.VM.shortestPrim, 5414769129390469188), (`LeanPython.VM.skipPrim, 7478142771623950026),
  (`LeanPython.VM.spliceBPrim, 631006475000297069), (`LeanPython.VM.splicePrim, 13560919242998669731), (`LeanPython.VM.standsPrim, 14202324431708578465),
  (`LeanPython.VM.strAscii, 10753780432459040333), (`LeanPython.VM.strBytes, 6218903237049019622), (`LeanPython.VM.strCountPrim, 14353717009756380553),
  (`LeanPython.VM.strLineEndPrim, 703904411740088141), (`LeanPython.VM.strmem, 13047773814809764050), (`LeanPython.VM.textLastPrim, 12275037264083122530),
  (`LeanPython.VM.textOfPrim, 13354430239794597331), (`LeanPython.VM.textPrim, 6539233978534512608), (`LeanPython.VM.textSplicePrim, 10984029556663295928),
  (`LeanPython.VM.unhexPrim, 4782101804581479856), (`LeanPython.VM.usedPrim, 8075956774116135072), (`LeanPython.VM.widen, 2252040346436098770),
  (`LeanPython.VM.wordPrim, 10355634173982043370), (`LeanPython.VM.wordsPrim, 9083452042362012194)]
def links : List (Name × UInt64) := [
  (`LeanPython.VM.Capi.beforePrim, 18307718252514930117), (`LeanPython.VM.Capi.bytesTyP, 13303991774899559090), (`LeanPython.VM.Capi.capsuleTyP, 18408613004135454107),
  (`LeanPython.VM.Capi.cellTyP, 16637611181946998942), (`LeanPython.VM.Capi.cfuncTyP, 11781210980314236463), (`LeanPython.VM.Capi.dictTyP, 14672222175214319267),
  (`LeanPython.VM.Capi.ellipsisP, 6691946288581947077), (`LeanPython.VM.Capi.falseP, 10102323597609182708), (`LeanPython.VM.Capi.floatTyP, 1101135857712950106),
  (`LeanPython.VM.Capi.frameTyP, 15530848118546462261), (`LeanPython.VM.Capi.genericGetP, 11295391923943324857), (`LeanPython.VM.Capi.headPrim, 12102338393050711537),
  (`LeanPython.VM.Capi.intTyP, 18105924216739084687), (`LeanPython.VM.Capi.intsP, 12252802129033127365), (`LeanPython.VM.Capi.leanProcP, 4651187933103918309),
  (`LeanPython.VM.Capi.leanReleaseP, 14959646181410205487), (`LeanPython.VM.Capi.listTyP, 628895611753065157), (`LeanPython.VM.Capi.noClearPrim, 6327058227980647873),
  (`LeanPython.VM.Capi.noTraversePrim, 8312965269747938126), (`LeanPython.VM.Capi.noneP, 16640216447265382001), (`LeanPython.VM.Capi.notImplP, 14547867950821643089),
  (`LeanPython.VM.Capi.objTyP, 10698451845301815247), (`LeanPython.VM.Capi.objectNewP, 14337726736759923239), (`LeanPython.VM.Capi.ownEval, 16531225359271860886),
  (`LeanPython.VM.Capi.ownVector, 17178222286111731084), (`LeanPython.VM.Capi.recordEvalAt, 12858155795690332426), (`LeanPython.VM.Capi.runtimeP, 1500658155113351074),
  (`LeanPython.VM.Capi.setTyP, 6146942597253809815), (`LeanPython.VM.Capi.sliceTyP, 17724626226776601084), (`LeanPython.VM.Capi.strTyP, 16154566620995140123),
  (`LeanPython.VM.Capi.subtypeP, 5098089769088271427), (`LeanPython.VM.Capi.trueP, 14976866435294778367), (`LeanPython.VM.Capi.tupleTyP, 7957931334530551446),
  (`LeanPython.VM.Capi.typeCallP, 3718630497091952777), (`LeanPython.VM.Capi.typeTyP, 15847415710858366264), (`LeanPython.VM.Capi.visitPrim, 14362255131286672804),
  (`LeanPython.VM.threadsPrim, 3446298330729719770)]
def others : List (Name × UInt64 × String) := [
  (`LeanPython.Interpreter.ownsLean, 12449636426218694480, "which end a guard was given, when it was made: nothing changes it"),
  (`LeanPython.VM.Dec.log10Digits, 14085933634157381910, "the digits that are kept from the last call, or computed: the same number; the definition beside it computes them"),
  (`LeanPython.VM.Dict.findOddPrim, 7445519858597027484, "the same search past keys that are no plain texts, for C alone"),
  (`LeanPython.VM.Dict.findStrPrim, 6636459249831120749, "`findStrU`, named for C, which alone calls it"),
  (`LeanPython.VM.Dict.findStrU, 6557850572876077047, "what is left: `unsure` or the place, by what was asked before and by the class of a key (`docs/kernel.md`); its callers take either"),
  (`LeanPython.VM.Dict.grown, 1751127418063635808, "gives its argument; its effect is that what is remembered of the attributes of classes is asked again"),
  (`LeanPython.VM.Dict.keyTextPrim, 6702012675265369171, "the text of a key at an address, for C alone; it reads the class of the key"),
  (`LeanPython.VM.Dict.setAtPrim, 4461970353130075988, "writes in place if it can, and answers whether it did: `setAt` alone hears it, and gives the same dict either way (a law of `KernelDict`)"),
  (`LeanPython.VM.Ffi.closedOp, 10739522739074115127, "which descriptors were closed at the start: Lean calls it by `closedStd`, an action; the answer does not change"),
  (`LeanPython.VM.Ffi.sigOp, 3045175987479889753, "what the handler of signals keeps: Lean calls it by `sigState`, an action"),
  (`LeanPython.VM.Tree.codeAt.unsafe_impl_2, 6242683189212046885, "the body of a function, read when it is asked for: `own` holds bytes that nobody writes, and the place is one of its own"),
  (`LeanPython.VM.U.addr, 6592332969182531069, "the address of a handle, which is the handle: `sameCell`"),
  (`LeanPython.VM.addrPrim, 13380691319082528045, "the address of a handle, which is the handle"),
  (`LeanPython.VM.bytesData, 1480815241951694930, "the address of bytes: the same (`after`)"),
  (`LeanPython.VM.decWidePrim, 248097254833687611, "the text, or none: also when memory is short. Its callers decode one character after the other then, to the same text"),
  (`LeanPython.VM.digitsPrim, 15439433714039472673, "memory for the digits of an integer, for GMP alone"),
  (`LeanPython.VM.dropDigitsPrim, 9918176338237261929, "memory for GMP alone"),
  (`LeanPython.VM.guardAddrPrim, 13380691319082528045, "the address of a guard, which is a handle"),
  (`LeanPython.VM.hashMemoPrim, 9196460773758488561, "\"not there\" or the hash of the text: `hashStr` alone hears it, and then computes the same hash"),
  (`LeanPython.VM.moreDigitsPrim, 2022754234315766975, "memory for GMP alone"),
  (`LeanPython.VM.searchPrim, 7420809023243446158, "searches in memory at an address; named for C, which alone calls it"),
  (`LeanPython.VM.sip, 11615255965279810187, "the hash of what stands at an address: of a text or bytes that are held (`hashStr`, `hashBytes`), or at an address that C gives, for C alone (`siphashC`)"),
  (`LeanPython.VM.sortPrim, 11974847017960964137, "the sorted values, or none: also when memory is short. Its one caller sorts the general way then, to the same order"),
  (`LeanPython.VM.strData, 5576924459022857471, "the address of a text: only what hashes it hears of it, reads there at once, and keeps the text until then (`afterS`)")]

/-- The functions without an action whose code is C, or is replaced: name, hash of the code, type. -/
def pieces : MetaM (Array (Name × UInt64 × String)) := do
  let env ← getEnv
  let mut out := #[]
  for (n, i) in env.constants.map₁.toArray do
    let u := privateToUserName n
    if !(`LeanPython).isPrefixOf u then continue
    let code := match getExternAttrData? env n with
      | some d => " ".intercalate (d.entries.map fun | ExternEntry.inline _ p => p | ExternEntry.standard _ f => f | _ => "")
      | none => match Compiler.getImplementedBy? env n with | some m => s!"{privateToUserName m} {(env.find? m).map fun (c : ConstantInfo) => (c.value! (allowOpaque := true)).hash}" | none => ""
    -- `ctorIdx` is made by the compiler, for the constructors of a type
    if code.isEmpty || u matches .str _ "ctorIdx" then continue
    let acts ← forallTelescopeReducing i.type fun xs r => do
      if (r.find? fun e => e.isConstOf ``ST.Out || e.isConstOf ``BaseIO || e.isConstOf ``EIO).isSome then return true
      xs.anyM fun x => return (← inferType x).isAppOf ``ST.Internal.Void
    if !acts then out := out.push (u, hash code, toString (← ppExpr i.type))
  return out.qsort fun a b => a.1.lt b.1

/-- What is said twice counts twice: some names are private to a module, and stand in two. -/
def compare (said : List (Name × UInt64)) (found : Array (Name × UInt64 × String)) : List String := Id.run do
  let mut left := said
  let mut wrong := []
  for (n, h, type) in found do
    if left.contains (n, h) then left := left.erase (n, h)
    else wrong := s!"{n}: runs C or another code, is no action, and is new or changed; read it, then: (`{n}, {h}) for {type}" :: wrong
  return wrong.reverse ++ left.map fun (n, _) => s!"{n}: gone, or changed"

run_cmd liftTermElabM do
  let found ← pieces
  if found.size < 150 then logError m!"only {found.size} functions found"
  let wrong := compare (values ++ links ++ others.map fun (n, h, _) => (n, h)) found
  unless wrong.isEmpty do logError ("\n".intercalate wrong)
