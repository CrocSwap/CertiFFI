/- SPDX-License-Identifier: Apache-2.0 -/
import LeanExport.Basic

/-! `lean --run as_text.lean FILE MODULE ...` writes the constants of these compiled modules to FILE, as text in the format of Lean's own `leanexport`.
What they use of other modules is only named. `check.py` runs this sealed, for a compiled file of somebody else can run code as soon as Lean loads it.
Nobody has to believe this text: judge.lean sends each constant in it to a new kernel.

`lean --run as_text.lean` alone prints two lines: where this Lean stands and where it looks for modules. -/
open Lean LeanExport

unsafe def main (args : List String) : IO Unit := do
  let file :: modules := args | do
    IO.println (← IO.FS.realPath (← IO.appPath))
    IO.println ((← IO.getEnv "LEAN_PATH").getD "")
  initSearchPath (← getBuildDir)
  let modules := modules.toArray.map (·.toName)
  let env ← importModules (modules.map ({ module := ·, importAll := true })) {} (level := .private)
  let own := env.header.moduleNames.map (modules.contains ·)
  let (mine, others) := env.constants.map₁.fold (init := ((#[] : Array Name), ({} : NameHashSet))) fun (mine, others) n _ =>
    if (env.getModuleIdxFor? n).all fun i => own[i.toNat]! then (mine.push n, others) else (mine, others.insert n)
  let mut recursors : NameMap NameSet := {}
  for n in mine do
    if let some (.recInfo r) := env.find? n then
      for i in r.all do recursors := recursors.insert i ((recursors.find? i |>.getD {}).insert r.name)
  let out ← IO.FS.Handle.mk file .write
  let before ← IO.setStdout (.ofHandle out)
  M.run env do
    -- What counts as written already is only named.
    modify fun s => { s with visitedConstants := others, recursorMap := recursors, exportUnsafe := true }
    dumpMetadata
    for n in mine do dumpConstant n
  out.flush
  discard <| IO.setStdout before
