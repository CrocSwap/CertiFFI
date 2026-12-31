-- SPDX-License-Identifier: Apache-2.0
import Lean
import judge
open Lean OpenDoor.Judge
/-! For tricks_parts.py. `replay` of Lean and `replayInParts` get the same constants, given to the kernel directly: the same answer, and for a no the same reason. -/
def leaves : Nat → Nat → Bool | 0, a => Nat.ble 0 a | n + 1, a => leaves n (2 * a) && leaves n (2 * a + 1)
def Long : Prop := leaves 9 1 = true
def Endless : Prop := leaves 60 1 = true
def yes := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``true)
def thm (n : Name) (type value : Expr) : ConstantInfo := .thmInfo { name := n, levelParams := [], type, value }
def dfn (n : Name) (type value : Expr) : ConstantInfo := .defnInfo { name := n, levelParams := [], type, value, hints := .opaque, safety := .safe }
def after (type : Expr) (n : Name) (value : Expr) : Expr := .app (.lam `x type value .default) (mkConst n)
def F := mkConst ``False
def bad := thm `t.bad F (mkConst ``True.intro)
def sayBoth (what : String) (wanted : String) (cis : List ConstantInfo) (rounds : Nat := 1) (ways : List Bool := [false, true]) : CoreM Unit := do
  let env := (← getEnv).toKernelEnv
  let new := Std.HashMap.ofList (cis.map fun c => (c.name, c))
  for way in ways do
    let mut said : List String := []
    let start ← IO.monoMsNow
    for _ in [0:rounds] do
      let one ← try discard (checkAgain env new way); pure "yes" catch e => pure ((← e.toMessageData.toString).replace "\n" " / ")
      unless said.contains one do said := one :: said
    let ok := said.all fun a => if wanted == "yes" then a == "yes" else (a.splitOn wanted).length > 1
    IO.println s!"{if ok then "ok " else "BAD"} {what}, {if way then "in parts" else "today"}, {rounds} rounds, {(← IO.monoMsNow) - start} ms: {said.map (·.take 170)}"
#eval show CoreM Unit from do
  let some (.thmInfo known) := (← getEnv).toKernelEnv.find? ``Nat.add_comm | throwError "?"
  sayBoth "a theorem that the library has" "yes" [.thmInfo known]
#eval show CoreM Unit from do
  let some (.thmInfo known) := (← getEnv).toKernelEnv.find? ``Nat.add_comm | throwError "?"
  sayBoth "the same with a wrong proof" "yes" [.thmInfo { known with value := mkConst ``True.intro }]
#eval show CoreM Unit from do
  let some (.thmInfo known) := (← getEnv).toKernelEnv.find? ``Nat.add_comm | throwError "?"
  sayBoth "its name with another statement" "Nat.add_comm" [.thmInfo { known with type := F, value := mkConst ``True.intro }]
#eval show CoreM Unit from do
  sayBoth "a right theorem" "yes" [thm `t.long (mkConst ``Long) yes]
#eval show CoreM Unit from do
  sayBoth "a false one" "t.bad" [bad]
#eval show CoreM Unit from do
  sayBoth "a definition that rests on a false one" "t.bad" [bad, dfn `t.d (mkConst ``Nat) (mkApp2 (mkConst ``False.elim [Level.one]) (mkConst ``Nat) (mkConst `t.bad))]
#eval show CoreM Unit from do
  sayBoth "a definition without end behind a false one" "t.bad" [bad, dfn `t.d (mkConst ``Nat) (after F `t.bad (.letE `h (mkConst ``Endless) yes (mkRawNatLit 1) false))]
#eval show CoreM Unit from do
  sayBoth "a statement without end behind a false one" "t.bad" [bad, thm `t.e (after F `t.bad (.letE `h (mkConst ``Endless) yes (mkConst ``True) false)) (mkConst ``True.intro)]
#eval show CoreM Unit from do
  let many := (List.range 60).map fun i => thm (.num `t.many i) (mkConst ``Long) yes
  sayBoth "a false one among 60 long ones" "t.bad" (bad :: many) 40 [true]
#eval show CoreM Unit from do
  let many := (List.range 60).map fun i => thm (.num `t.many i) (mkConst ``Long) yes
  sayBoth "60 long ones" "yes" many
#eval show CoreM Unit from do
  let some (.thmInfo known) := (← getEnv).toKernelEnv.find? ``Nat.add_comm | throwError "?"
  sayBoth "each proves the other" "unknown constant" [thm `t.a F (mkConst `t.b), thm `t.b F (mkConst `t.a)]
#eval show CoreM Unit from do
  sayBoth "proves itself" "unknown constant" [thm `t.a F (mkConst `t.a)]
#eval show CoreM Unit from do
  sayBoth "a statement that is no proposition" "not a proposition" [thm `t.n (mkConst ``Nat) (mkRawNatLit 1)]
#eval show CoreM Unit from do
  let env := (← getEnv).toKernelEnv
  sayBoth "constants that are there already" "already" ([``Nat, ``Nat.zero, ``Nat.succ, ``Nat.rec].filterMap env.find?)
