/- SPDX-License-Identifier: Apache-2.0 -/
import Lean

/-! The last step of `check.py`, run as a program: `lean --run judge.lean NAME DIR ADDRESS WORD,WORD,...`

It reads the four compiled modules of a proof by hand from DIR and sends each of their constants to a new kernel, on top
of the library only. None of their macros, notations or commands is in force here. Then it asks that kernel whether
`OpenDoor.NAME.code` holds the given words at the given address, and reads the axioms off the constants themselves.
It prints one JSON object. A nonzero exit means that nothing was accepted.

It doesn't judge what the statement says. The library itself is taken as built, it is not checked again. -/
open Lean

namespace OpenDoor.Judge

def fail {α : Type} (why : String) : IO α := throw <| .userError why

/-- Only modules of these packages may be imported besides the four. -/
def roots : List Name := [`Init, `Std, `CertiFFI, `IsaWitness, `OSWitness]

/-- The constants of a compiled module, with proofs: the most private one of its files has them all. -/
unsafe def constantsIn (file : System.FilePath) : IO (Array Import × Array (Name × ConstantInfo)) := do
  let mut files := #[file]
  for level in [OLeanLevel.server, OLeanLevel.private] do
    let part := level.adjustFileName file
    if ← part.pathExists then files := files.push part
  let parts ← readModuleDataParts files
  let some (first, _) := parts[0]? | fail s!"no data in {file}"
  let some (last, _) := parts.back? | fail s!"no data in {file}"
  return (first.imports, last.constNames.zip last.constants)

/-- Everything below some constants, and the axioms among it. -/
def below (env : Kernel.Environment) (start : List Name) : IO (NameSet × Array Name) := do
  let mut todo := start
  let mut seen : NameSet := {}
  let mut axioms := #[]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | fail s!"unknown constant {n}"
    if ci matches .axiomInfo _ then axioms := axioms.push n
    let more := match ci with
      | .inductInfo v => v.ctors
      | .ctorInfo v => [v.induct]
      | .recInfo v => v.all
      | _ => []
    let value := (ci.value? (allowOpaque := true)).elim #[] (·.getUsedConstants)
    todo := more ++ ci.type.getUsedConstants.toList ++ value.toList ++ todo
  return (seen, axioms.qsort Name.lt)

/-- The user's constants that an expression reaches through definitions of the user. -/
def reached (new : Std.HashMap Name ConstantInfo) (e : Expr) : Array Name := Id.run do
  let mut todo := e.getUsedConstants.toList
  let mut seen : NameSet := {}
  let mut found := #[]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := new[n]? then
      found := found.push n
      if ci matches .defnInfo _ then todo := todo ++ ci.type.getUsedConstants.toList ++ ((ci.value?.map (·.getUsedConstants.toList)).getD [])
  return found

/-- The new kernel compares address and words. -/
def sameCode (env : Kernel.Environment) (code : Name) (address : Nat) (words : List Nat) : IO Unit := do
  let bits (w n : Nat) := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit w) (mkRawNatLit n)
  let word := mkApp (mkConst ``BitVec) (mkRawNatLit 32)
  let field (n : Name) := mkApp (mkConst (`CertiFFI.Card.Entry.CallSafety.Claim.Code ++ n)) (mkConst code)
  let text (n : Name) := mkApp (mkConst (`CertiFFI.Card.Walk.Listing.Text ++ n)) (field `text)
  let long := mkApp (mkConst ``BitVec) (mkRawNatLit 64)
  let list := words.foldr (fun w l => mkApp3 (mkConst ``List.cons [0]) word (bits 32 w) l) (mkApp (mkConst ``List.nil [0]) word)
  let all := mkApp4 (mkConst ``List.map [0, 0]) (mkConst ``Nat) word (text `words) (mkApp (mkConst ``List.range) (text `count))
  let lists := mkApp (mkConst ``List [0]) word
  let test := mkApp4 (mkConst ``instDecidableEqList [0]) word (mkApp (mkConst ``instDecidableEqBitVec) (mkRawNatLit 32)) all list
  let equal (type a b : Expr) := mkApp3 (mkConst ``Eq [1]) type a b
  let refl (type a : Expr) := mkApp2 (mkConst ``Eq.refl [1]) type a
  for (what, type, value) in [
      ("address", equal long (field `pc) (bits 64 address), refl long (field `pc)),
      ("instructions", equal lists all list,
        mkApp3 (mkConst ``of_decide_eq_true) (equal lists all list) test (refl (mkConst ``Bool) (mkConst ``true)))] do
    match env.addDeclCore 0 0 (.thmDecl { name := `OpenDoorCode, levelParams := [], type, value }) none with
    | .ok _ => pure ()
    | .error _ => fail s!"the {what} in {code} and in the program file differ"

def shown (env : Environment) (e : Expr) : IO String := do
  let options := ({} : Options).set `pp.proofs false
  let ctx : Core.Context := { fileName := "", fileMap := default, maxHeartbeats := 0, options }
  let (text, _) ← ((Meta.ppExpr e).run' {}).toIO ctx { env }
  return text.pretty 110

unsafe def judge (name : String) (dir : System.FilePath) (address : Nat) (words : List Nat) : IO Json := do
  let ns := `OpenDoor ++ Name.mkSimple name
  let mods := [ns, ns ++ `Paths, ns ++ `Proof, ns ++ `Example]
  let dir ← IO.FS.realPath dir
  let mut imports : Array Import := #[{ module := `CertiFFI.Card.Entry.CallSafety.Claim }]
  let mut new : Std.HashMap Name ConstantInfo := {}
  for m in mods do
    let (imps, consts) ← constantsIn (modToFilePath dir m "olean")
    for i in imps do
      if mods.contains i.module then continue
      unless roots.contains i.module.getRoot do
        fail s!"{m} imports {i.module}. Allowed are the library, {ns}, and its Paths and Proof"
      if ((← IO.FS.realPath (← findOLean i.module)).toString.startsWith (dir.toString ++ "/")) then
        fail s!"{i.module} is not the one of the library"
      unless imports.any (·.module == i.module) do imports := imports.push { module := i.module }
    for (n, ci) in consts do
      if new.contains n then fail s!"{n} is declared twice"
      new := new.insert n ci
  -- The notations of the library, for printing. The user's modules are not among the imports.
  enableInitializersExecution
  let library ← importModules imports {} (loadExts := true)
  let env ← library.toKernelEnv.replay new
  let code := ns ++ `code
  sameCode env code address words
  let theoremAt (n : Name) : IO TheoremVal := do
    let some (.thmInfo v) := (if new.contains n then env.find? n else none) | fail s!"{n} is missing, or it is not a theorem"
    return v
  let result ← theoremAt (ns ++ `result)
  let runs ← theoremAt (ns ++ `Example.runs)
  let used := reached new result.type
  unless result.type.getUsedConstants.contains code do fail s!"the statement of {result.name} does not mention {code}"
  if runs.type.consumeMData.isForall then fail s!"{runs.name} still has a condition"
  -- `runs` uses `result`, so its axioms include those of `result`.
  let (seen, axioms) ← below env [runs.name]
  unless seen.contains result.name do fail s!"{runs.name} does not use {result.name}"
  let extra := axioms.filter fun a => ![``propext, ``Classical.choice, ``Quot.sound].contains a
  unless extra.isEmpty do fail s!"axioms beyond the standard ones: {extra.toList}"
  -- For printing only: the library with its notations, and the user's names with their types.
  let mut full := library
  for (n, ci) in new do
    let decl := Declaration.axiomDecl { name := n, levelParams := ci.levelParams, type := ci.type, isUnsafe := false }
    if let .ok more := full.addDeclCore 0 0 decl none (doCheck := false) then full := more
  -- The user's definitions that the statement uses. What `code` is made of was compared above.
  let mine := used.filter fun n => n != code && !n.isInternalDetail && (new[n]?.any (· matches .defnInfo _)) &&
    !(reached new (mkConst code)).contains n
  let defs ← mine.mapM fun n => do
    let some (ConstantInfo.defnInfo d) := new[n]? | fail s!"{n} is missing"
    return s!"{n} : {← shown full d.type} :=\n  {← shown full d.value}"
  -- The claim text of the library that the statement applies, if it is one.
  let claim := match result.type.consumeMData.getAppFn with
    | .const n _ => if (`CertiFFI.Card.Entry.CallSafety.Claim).isPrefixOf n && !new.contains n then n.toString else ""
    | _ => ""
  return .mkObj [("claim", toJson claim), ("statement", toJson (← shown full result.type)), ("example", toJson (← shown full runs.type)),
    ("definitions", toJson defs), ("axioms", toJson (axioms.map toString)), ("replayed", toJson new.size)]

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  try
    match args with
    | [name, dir, address, words] =>
      IO.println (← judge name dir address.toNat! ((words.splitOn ",").map (·.toNat!))).compress
      return 0
    | _ => fail "usage: NAME DIR ADDRESS WORD,WORD,..."
  catch e =>
    IO.println (Json.mkObj [("failed", toJson e.toString)]).compress
    return 1

end OpenDoor.Judge

unsafe def main := OpenDoor.Judge.main
