/- SPDX-License-Identifier: Apache-2.0 -/
module
public meta import Lean
public import CertiFFI.Card.Walk.Values
public import CertiFFI.Card.Walk.Csel

/-! Field selection is an elaboration hint. The theorem application still
checks the classifier, encoder, register constraints and next row. -/
public meta section
namespace CertiFFI.Card.Walk.Decode
open IsaWitness.Release.Export.Walk (copyW maskX sumX)
open IsaWitness.Release.Export.SvebM1b (btLocs)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.KitL1 (addSubImmU addSubImmU_val32 addSubImmU_val64 addrRelU gprVec_projRegs selectU)
open Lean Meta Elab Tactic
open CertiFFI.Card.Rules.Release.Export
open KitL1 S3RebuildCfg SvebM1b
open IsaWitness.Std.UserView
set_option autoImplicit false

def closedNat (e : Expr) : MetaM Nat := do
  let v ← withTransparency .all (whnf e)
  let some n ← getNatValue? v | throwError "expected a closed number, got {v}"
  return n

def siteWord : TacticM (Nat × Nat × Nat) := do
  let_expr Table.Block a _ i _ := (← getMainTarget) | throwError "expected a Table.Block"
  let w := mkApp2 (mkConst ``Table.word) a i
  return (← closedNat (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 32) w),
    ← closedNat i, ← closedNat (mkApp (mkConst ``Table.len) a))

def fields (w : Nat) (layout : List (Nat × Nat)) : TermElabM Term := do
  let args := layout.toArray.map fun (lo,n) => Syntax.mkNumLit (toString ((w >>> lo) % 2^n))
  `(⟨$args,*⟩)

def scalar (w : Nat) : TacticM (Name × List (Nat × Nat) × Nat) := do
  let imm := [(31,1),(0,5),(5,5),(10,12),(22,1)]
  let shift := [(31,1),(22,2),(16,5),(10,6),(5,5),(0,5)]
  let mask := [(31,1),(22,1),(16,6),(10,6),(5,5),(0,5)]
  match w &&& 0x7f800000 with
  | 0x11000000 => return (``addGpr,imm,3)
  | 0x51000000 => return (``subGpr,imm,3)
  | 0x71000000 => return (``subsImm,imm,2)
  | 0x12000000 => return (``andImm,mask,6)
  | 0x53000000 => return (``ubfm,mask,5)
  | _ =>
    if w &&& 0x7f200000 == 0x2a000000 then return (``orr,shift,3)
    if w &&& 0x7f200000 == 0x0b000000 then return (``addShift,shift,3)
    if w &&& 0x7f200000 == 0x6b000000 then return (``subsShift,shift,3)
    if w &&& 0x9f000000 == 0x90000000 then return (``adrp,[(29,2),(5,19),(0,5)],2)
    let cond := [(31,1),(16,5),(12,4),(5,5),(0,5)]
    if w &&& 0x7fe00c00 == 0x1a800000 then return (``csel,cond,2)
    if w &&& 0x7fe00c00 == 0x1a800400 then return (``csinc,cond,2)
    throwError "unsupported register instruction {w}"

elab "walk_reg " valid:term : tactic => withMainContext do
  let (w,i,n) ← siteWord
  let (name,layout,k) ← scalar w
  let lem := mkIdent name
  let args ← fields w layout
  let cert ← `(term| (by decide +kernel))
  let checks := Array.replicate k cert
  let word ← `(term| ($(quote w) : BitVec 32))
  let norm ← if name == ``addGpr || name == ``subGpr then
      if w >>> 31 == 1 then `(tactic| rw [addSubImmU_val64 _ _ _ (by rfl),h.op64] at post)
      else `(tactic| rw [addSubImmU_val32 _ _ _ (by decide),h.op64] at post)
    else if name == ``subsImm then `(tactic| (unfold addSubImmU at post; rw [h.op64] at post))
    else if name == ``adrp then `(tactic| (unfold addrRelU at post; rw [h.userPC] at post))
    else if name == ``csel || name == ``csinc then
      `(tactic| (unfold selectU at post; rw [gprVec_projRegs,h.gpr] at post))
    else if name == ``orr then `(tactic| (unfold orrValue at post; rw [gprVec_projRegs,h.gpr] at post))
    else `(tactic| rw [gprVec_projRegs,h.gpr] at post)
  evalTactic (← `(tactic| (
    intro u h
    have ck : ChecksFor (rebuildAvoid ++ fpLocs ++ btLocs) $word := ⟨$cert,$cert⟩
    have next := Table.Valid.checked $valid $(quote i) $word $(quote n) rfl rfl $cert ck $cert $cert
    obtain ⟨t,_,_,post⟩ := $lem (w := $word) h.cur.ready (h.cur.guard next.cont next.nr) $args $checks*
    $norm:tactic
    try rw [copyW] at post
    try rw [sumX] at post
    try rw [maskX] at post
    refine ⟨t,h.reg $valid next post ?_ ?_ rfl rfl ?_⟩
    all_goals first | exact (fun _ _ => True.intro) | (solve | decide +kernel) | skip)))

end CertiFFI.Card.Walk.Decode
end
