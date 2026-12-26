/- SPDX-License-Identifier: Apache-2.0 -/
import Lean

/-! The last step of `check.py`, run as a program: `lean --run judge.lean NAME DIR ADDRESS WORD,... WIDTH,...`

It reads the four compiled modules of a proof by hand from DIR and sends each of their constants to a new kernel, on top
of the library only. None of their macros, notations or commands is in force here. Then it asks that kernel whether
`OpenDoor.NAME.code` holds the given words at the given address, whether each word is decoded as the library decodes it,
and whether each access has the given alignment. It reads the axioms off the constants themselves.

Without the question about decoding, a listing with the right words and one wrong instruction would do: nothing in memory
fits it, so every claim about it would hold for no reason.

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
  -- The names that the constants have themselves, not those of the file's list of names.
  return (first.imports, last.constants.map fun ci => (ci.name, ci))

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

/-- The user's constants that an expression reaches. The proofs of theorems don't count. -/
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
      let parts := match ci with
        | .defnInfo d => d.value.getUsedConstants.toList
        | .inductInfo d => d.ctors
        | .ctorInfo d => [d.induct]
        | .recInfo d => d.all
        | _ => []
      todo := todo ++ ci.type.getUsedConstants.toList ++ parts
  return found

/-- The new kernel compares all that `code` consists of: address and entry, count and words, the decoded instructions with
their successors (`rowsOK`), and the alignments. -/
def sameCode (env : Kernel.Environment) (code : Name) (address : Nat) (words widths : List Nat) : IO Unit := do
  let bits (w n : Nat) := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit w) (mkRawNatLit n)
  let word := mkApp (mkConst ``BitVec) (mkRawNatLit 32)
  let field (n : Name) := mkApp (mkConst (`CertiFFI.Card.Entry.CallSafety.Claim.Code ++ n)) (mkConst code)
  let text (n : Name) := mkApp (mkConst (`CertiFFI.Card.Walk.Listing.Text ++ n)) (field `text)
  let long := mkApp (mkConst ``BitVec) (mkRawNatLit 64)
  let list (type : Expr) (es : List Expr) :=
    es.foldr (fun e l => mkApp3 (mkConst ``List.cons [0]) type e l) (mkApp (mkConst ``List.nil [0]) type)
  let each (type f : Expr) := mkApp4 (mkConst ``List.map [0, 0]) (mkConst ``Nat) type f (mkApp (mkConst ``List.range) (text `count))
  let list32 := list word (words.map (bits 32))
  let all := each word (text `words)
  let nats := mkApp (mkConst ``List [0]) (mkConst ``Nat)
  let pc := mkApp3 (mkConst `CertiFFI.Card.Entry.CallSafety.Layout.pc) (field `pc) (field `text) (mkRawNatLit 0)
  let rows := mkApp2 (mkConst `CertiFFI.Card.Entry.CallSafety.Layout.rowsOK) (field `text) (field `width)
  let lists := mkApp (mkConst ``List [0]) word
  let test := mkApp4 (mkConst ``instDecidableEqList [0]) word (mkApp (mkConst ``instDecidableEqBitVec) (mkRawNatLit 32)) all list32
  let equal (type a b : Expr) := mkApp3 (mkConst ``Eq [1]) type a b
  let refl (type a : Expr) := mkApp2 (mkConst ``Eq.refl [1]) type a
  for (what, type, value) in [
      ("address", equal long (field `pc) (bits 64 address), refl long (field `pc)),
      ("entry", equal long pc (bits 64 address), refl long pc),
      ("instructions", equal lists all list32,
        mkApp3 (mkConst ``of_decide_eq_true) (equal lists all list32) test (refl (mkConst ``Bool) (mkConst ``true))),
      ("alignments", equal nats (each (mkConst ``Nat) (field `width)) (list (mkConst ``Nat) (widths.map mkRawNatLit)),
        refl nats (each (mkConst ``Nat) (field `width)))] do
    match env.addDeclCore 0 0 (.thmDecl { name := `OpenDoorCode, levelParams := [], type, value }) none with
    | .ok _ => pure ()
    | .error _ => fail s!"the {what} in {code} and in the program file differ"
  let yes := mkConst ``true
  let value := refl (mkConst ``Bool) yes
  unless (env.addDeclCore 0 0 (.thmDecl { name := `OpenDoorCode, levelParams := [], type := equal (mkConst ``Bool) rows yes, value }) none).toBool do
    fail s!"an instruction in {code} is not the one that its word stands for"

def shown (env : Environment) (e : Expr) : IO String := do
  let options := ({} : Options).set `pp.proofs false
  let ctx : Core.Context := { fileName := "", fileMap := default, maxHeartbeats := 0, options }
  let (text, _) ← ((Meta.ppExpr e).run' {}).toIO ctx { env }
  return text.pretty 110

unsafe def judge (name : String) (dir : System.FilePath) (address : Nat) (words widths : List Nat) : IO Json := do
  let ns := `OpenDoor ++ Name.mkSimple name
  let mods := [ns, ns ++ `Paths, ns ++ `Proof, ns ++ `Example]
  let dir ← IO.FS.realPath dir
  let mut imports : Array Import := #[{ module := `CertiFFI.Card.Entry.CallSafety.Claim }, { module := `CertiFFI.Card.Entry.CallSafety.LayoutPlan }]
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
  sameCode env code address words widths
  let theoremAt (n : Name) : IO TheoremVal := do
    let some (.thmInfo v) := (if new.contains n then env.find? n else none) | fail s!"{n} is missing, or it is not a theorem"
    return v
  let result ← theoremAt (ns ++ `result)
  let runs ← theoremAt (ns ++ `Example.runs)
  let used := reached new result.type
  unless result.type.getUsedConstants.contains code do fail s!"the statement of {result.name} does not mention {code}"
  -- Also behind a definition of the user, and also `¬ P`.
  let some plain := (Kernel.whnf (.ofKernelEnv env) {} runs.type).toOption | fail s!"the kernel can't read the type of {runs.name}"
  if plain.isForall then fail s!"{runs.name} still has a condition"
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
  -- Everything of the user that the statement uses. All that `code` consists of was compared above.
  let ofCode := reached new (mkConst code)
  let defs ← ((reached new result.type).filter (!ofCode.contains ·)).mapM fun n => do
    let some ci := new[n]? | fail s!"{n} is missing"
    let type ← shown full ci.type
    match ci with
      | .defnInfo d => return s!"def {n} : {type} :=\n  {← shown full d.value}"
      | .inductInfo _ => return s!"inductive or structure {n} : {type}"
      | .ctorInfo _ => return s!"constructor {n} : {type}"
      | .thmInfo _ => return s!"theorem {n} : {type}"
      | _ => return s!"other constant {n} : {type}"
  -- The claim text of the library that the statement applies to `code` itself, if it is one.
  let claim := match result.type.consumeMData.getAppFn with
    | .const n _ => if (`CertiFFI.Card.Entry.CallSafety.Claim).isPrefixOf n && !new.contains n &&
        result.type.consumeMData.getAppArgs.contains (mkConst code) then n.toString else ""
    | _ => ""
  return .mkObj [("claim", toJson claim), ("statement", toJson (← shown full result.type)), ("example", toJson (← shown full runs.type)),
    ("definitions", toJson defs), ("axioms", toJson (axioms.map toString)), ("replayed", toJson new.size)]

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  try
    match args with
    | [name, dir, address, words, widths] =>
      let list (s : String) := (s.splitOn ",").map (·.toNat!)
      IO.println (← judge name dir address.toNat! (list words) (list widths)).compress
      return 0
    | _ => fail "usage: NAME DIR ADDRESS WORD,... WIDTH,..."
  catch e =>
    IO.println (Json.mkObj [("failed", toJson e.toString)]).compress
    return 1

end OpenDoor.Judge

unsafe def main := OpenDoor.Judge.main
