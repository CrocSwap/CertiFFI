/- SPDX-License-Identifier: Apache-2.0 -/
module
public meta import Lean
public import CertiFFI.Card.Walk.Control
public import CertiFFI.Card.Walk.Read
public import CertiFFI.Card.Walk.PairStore

/-! Select a memory instruction from the current row and discharge its
closed decoder obligations. The supplied facts describe the actual access.
Use `with_gpr` to prove unchanged registers explicitly for stores on recursive traces.
The application must still tie its address and effect to the symbolic rows. -/
public meta section
namespace CertiFFI.Card.Walk.Decode
open IsaWitness.Release.Export.SvebM1b (btLocs)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open Lean Meta Elab Tactic
open CertiFFI.Card.Rules.Release.Export
open S3RebuildCfg SvebM1b
set_option autoImplicit false

/-- Constructor, field slices, and number of closed operand checks. -/
def memory (w : Nat) : TacticM (Name × List (Nat × Nat) × Nat) := do
  let pair := [(31,1),(15,7),(10,5),(5,5),(0,5)]
  let imm := [(10,12),(5,5),(0,5)]
  let unsigned := (30,1) :: imm
  match w &&& 0xffc00000 with
  | 0xa9800000 => return (``Table.pushPair,pair,3)
  | 0xa9400000 => return (``Table.readPair,pair,4)
  | 0xa8c00000 => return (``Table.popPair,pair,6)
  | 0xa9000000 => return (``Table.storePairX,pair,2)
  | 0x29000000 => return (``Table.storePairW,pair,2)
  | 0x39000000 => return (``Table.writeByte,imm,0)
  | 0x79000000 => return (``Table.writeHalf,imm,0)
  | 0xb9000000 | 0xf9000000 => return (``Table.writeScalar,unsigned,0)
  | 0xb9400000 | 0xf9400000 => return (``Table.readScalar,unsigned,1)
  | _ =>
    if w &&& 0xbfe00c00 == 0xb8600800 then
      return (``Table.readIndexed,[(30,1),(16,5),(13,3),(12,1),(5,5),(0,5)],4)
    throwError "unsupported memory instruction {w}"

elab "walk_mem " valid:term ", " access:term gprGoal:(" with_gpr")? : tactic => withMainContext do
  let (w,i,n) ← siteWord
  let (name,layout,k) ← memory w
  let lem := mkIdent name
  let args ← fields w layout
  let cert ← `(term| (by decide +kernel))
  let checks := Array.replicate k cert
  let word ← `(term| ($(quote w) : BitVec 32))
  let stack ← if (w >>> 5) % 32 == 31 then `(term| ?_)
    else `(term| (by intro eq; exact False.elim ((by decide +kernel : _ ≠ 31) eq)))
  let align ← `(term| ?_)
  let width ← `(term| (by unfold Table.Width; decide +kernel))
  let side := if name == ``Table.popPair || name == ``Table.readPair then #[]
    else if name == ``Table.pushPair || name == ``Table.storePairW || name == ``Table.storePairX
      then #[align] else #[width,align]
  let isWrite := [``Table.pushPair,``Table.storePairW,``Table.storePairX,``Table.writeScalar,
    ``Table.writeByte,``Table.writeHalf].contains name
  let gp ← if isWrite && gprGoal.isNone then `(term| rfl) else `(term| ?_)
  let sp ← if name == ``Table.popPair || name == ``Table.pushPair then `(term| ?_) else `(term| rfl)
  let view ← if isWrite then `(term| ?_) else `(term| rfl)
  evalTactic (← `(tactic| (
    have ck : ChecksFor (rebuildAvoid ++ fpLocs ++ btLocs) $word := ⟨$cert,$cert⟩
    have next := Table.Valid.checked $valid $(quote i) $word $(quote n) rfl rfl $cert ck $cert $cert
    have hw := Table.Valid.wordAt $valid $(quote i) $word rfl
    refine $lem $valid next $args (by rw [hw]; decide +kernel) (by rw [hw]; decide +kernel)
      $checks* $access ?_ $stack $side* ?_ $gp $sp $view ?_
    all_goals first | exact (fun _ => True.intro) | exact (fun _ _ _ _ => True.intro) | skip)))

end CertiFFI.Card.Walk.Decode
end
