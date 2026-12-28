/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Decode
public import CertiFFI.Card.Walk.Control
public import CertiFFI.Card.Walk.Branch
public import CertiFFI.Card.Walk.ReadByte
public import CertiFFI.Card.Walk.BcondKept
public import CertiFFI.Card.Walk.Write
public meta import CertiFFI.Card.Walk.Decode

/-! Walk tactics for a row whose index is not a closed numeral, as in a loop. The word is given as
a numeral with a proof that the row holds it. Every claim is still checked by the applied lemma. -/
public meta section
namespace CertiFFI.Card.Walk.Decode
open IsaWitness.Release.Export.Walk (copyW maskX sumX)
open IsaWitness.Release.Export.SvebM1b (btLocs)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.KitL1 (addSubImmU addSubImmU_val32 addSubImmU_val64 addrRelU gprVec_projRegs selectU)
open Lean Meta Elab Tactic
open CertiFFI.Card.Rules.Release.Export
open KitL1 S3RebuildCfg SvebM1b
set_option autoImplicit false

/-- A register instruction at a row with word `w`: `hw : a.word i = w`, `hi : i + 1 < a.len`. -/
elab "walk_reg_at " valid:term ", " wn:num ", " hw:term ", " hi:term : tactic => withMainContext do
  let w := wn.getNat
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
    have next := Table.Valid.checked $valid _ $word _ rfl (Eq.symm $hw) $hi ck $cert $cert
    have cur := h.cur
    have cont := next.cont
    have nr := next.nr
    rw [$hw:term] at cur cont nr
    obtain ⟨t,_,_,post⟩ := $lem (w := $word) cur.ready (cur.guard cont nr) $args $checks*
    $norm:tactic
    try rw [copyW] at post
    try rw [sumX] at post
    try rw [maskX] at post
    refine ⟨t,h.reg $valid next (by rw [$hw:term]; exact post) ?_ ?_ ?_ ?_ ?_⟩)))

/-- A branch at a row with word `w`. -/
elab "walk_branch_at " valid:term ", " wn:num ", " hw:term ", " hi:term : tactic => withMainContext do
  let w := wn.getNat
  let (name,args) ← if w &&& 0x7f000000 == 0x34000000 then
      pure (``Table.cbzStep, ← fields w [(31,1),(5,19),(0,5)])
    else if w &&& 0x7f000000 == 0x35000000 then
      pure (``Table.cbnzStep, ← fields w [(31,1),(5,19),(0,5)])
    else if w &&& 0xff000010 == 0x54000000 then
      pure (``Table.bcondStep, ← fields w [(5,19),(0,4)])
    else throwError "unsupported branch instruction {w}"
  let lem := mkIdent name
  let cert ← `(term| (by decide +kernel))
  let word ← `(term| ($(quote w) : BitVec 32))
  evalTactic (← `(tactic| (
    have ck : ChecksFor (rebuildAvoid ++ fpLocs ++ btLocs) $word := ⟨$cert,$cert⟩
    have next := Table.Valid.checked $valid _ $word _ rfl (Eq.symm $hw) $hi ck $cert $cert
    refine $lem $valid next $args (by rw [$hw:term]; decide +kernel) (by rw [$hw:term]; decide +kernel)
      ?_ ?_ ?_ ?_ ?_ ?_)))

/-- `B.cond` at a row with word `w`, keeping the flags for the next row's test. -/
elab "walk_bcond_kept_at " valid:term ", " wn:num ", " hw:term ", " hi:term : tactic => withMainContext do
  let w := wn.getNat
  let args ← fields w [(5,19),(0,4)]
  let cert ← `(term| (by decide +kernel))
  let word ← `(term| ($(quote w) : BitVec 32))
  evalTactic (← `(tactic| (
    have ck : ChecksFor (rebuildAvoid ++ fpLocs ++ btLocs) $word := ⟨$cert,$cert⟩
    have next := Table.Valid.checked $valid _ $word _ rfl (Eq.symm $hw) $hi ck $cert $cert
    refine Table.bcondStepKept $valid next $args (by rw [$hw:term]; decide +kernel)
      (by rw [$hw:term]; decide +kernel) ?_ ?_ ?_ ?_ ?_ ?_)))

/-- A byte load or store at a row with word `w`. Leaves address, access, row and test goals. -/
elab "walk_byte_at " valid:term ", " wn:num ", " hw:term ", " hi:term ", " access:term : tactic =>
    withMainContext do
  let w := wn.getNat
  let cert ← `(term| (by decide +kernel))
  let word ← `(term| ($(quote w) : BitVec 32))
  let args ← fields w [(10,12),(5,5),(0,5)]
  let width ← `(term| (by unfold Table.Width; decide +kernel))
  let stack ← `(term| (by intro eq; exact False.elim ((by decide +kernel : _ ≠ 31) eq)))
  let body ← if w &&& 0xffc00000 == 0x39000000 then
      `(tactic| refine Table.writeByte $valid next $args (by rw [$hw:term]; decide +kernel)
        (by rw [$hw:term]; decide +kernel) $access ?_ $stack $width ?_ ?_ ?_ ?_ ?_ ?_)
    else if w &&& 0xffc00000 == 0x39400000 then
      `(tactic| refine Table.readByte $valid next $args (by rw [$hw:term]; decide +kernel)
        (by rw [$hw:term]; decide +kernel) $cert $access ?_ $stack $width ?_ ?_ ?_ ?_ ?_ ?_)
    else throwError "unsupported byte instruction {w}"
  evalTactic (← `(tactic| (
    have ck : ChecksFor (rebuildAvoid ++ fpLocs ++ btLocs) $word := ⟨$cert,$cert⟩
    have next := Table.Valid.checked $valid _ $word _ rfl (Eq.symm $hw) $hi ck $cert $cert
    $body:tactic)))

end CertiFFI.Card.Walk.Decode
end
