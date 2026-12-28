/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.DecodeAt
public import CertiFFI.Card.Walk.SubShift
public meta import CertiFFI.Card.Walk.Decode

/-! `SUB` with a register operand at a row whose index need not be a numeral. -/
public meta section
namespace CertiFFI.Card.Walk.Decode
open IsaWitness.Release.Export.SvebM1b (btLocs)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.KitL1 (gprVec_projRegs)
open Lean Meta Elab Tactic
open CertiFFI.Card.Rules.Release.Export
open KitL1 S3RebuildCfg SvebM1b
set_option autoImplicit false

/-- `SUB Xd, Xn, Xm` at a row with word `w`. Leaves: pc, gpr, sp, view, test. -/
elab "walk_sub_at " valid:term ", " wn:num ", " hw:term ", " hi:term : tactic => withMainContext do
  let w := wn.getNat
  unless w &&& 0x7f200000 == 0x4b000000 do throwError "not a register SUB {w}"
  let args ← fields w [(31,1),(22,2),(16,5),(10,6),(5,5),(0,5)]
  let cert ← `(term| (by decide +kernel))
  let word ← `(term| ($(quote w) : BitVec 32))
  evalTactic (← `(tactic| (
    intro u h
    have ck : ChecksFor (rebuildAvoid ++ fpLocs ++ btLocs) $word := ⟨$cert,$cert⟩
    have next := Table.Valid.checked $valid _ $word _ rfl (Eq.symm $hw) $hi ck $cert $cert
    have cur := h.cur
    have cont := next.cont
    have nr := next.nr
    rw [$hw:term] at cur cont nr
    obtain ⟨t,_,_,post⟩ := subShift (w := $word) cur.ready (cur.guard cont nr) $args $cert $cert $cert
    rw [gprVec_projRegs,h.gpr] at post
    refine ⟨t,h.reg $valid next (by rw [$hw:term]; exact post) ?_ ?_ ?_ ?_ ?_⟩)))

end CertiFFI.Card.Walk.Decode
end
