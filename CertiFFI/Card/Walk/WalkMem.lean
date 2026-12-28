/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.DecodeAt
public import CertiFFI.Card.Walk.MemoryDecode
public import CertiFFI.Card.Walk.Immediate
public meta import CertiFFI.Card.Walk.Decode
public meta import CertiFFI.Card.Walk.MemoryDecode

/-! Memory steps, the unconditional branch and `MOVZ` at a row whose index need not be a
numeral. -/
public meta section
namespace CertiFFI.Card.Walk.Decode
open IsaWitness.Release.Export.SvebM1b (btLocs)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.KitL1 (gprVec_projRegs)
open Lean Meta Elab Tactic
open CertiFFI.Card.Rules.Release.Export
open KitL1 S3RebuildCfg SvebM1b
set_option autoImplicit false

/-- A pair push/pop or a scalar/indexed load at a row with word `w`. Leaves, in order: address,
stack alignment (only for a stack base), access alignment (not for pair loads), pc, gpr, sp,
view, test. -/
elab "walk_mem_at " valid:term ", " wn:num ", " hw:term ", " hi:term ", " access:term : tactic =>
    withMainContext do
  let w := wn.getNat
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
  evalTactic (← `(tactic| (
    have ck : ChecksFor (rebuildAvoid ++ fpLocs ++ btLocs) $word := ⟨$cert,$cert⟩
    have next := Table.Valid.checked $valid _ $word _ rfl (Eq.symm $hw) $hi ck $cert $cert
    refine $lem $valid next $args (by rw [$hw:term]; decide +kernel) (by rw [$hw:term]; decide +kernel)
      $checks* $access ?_ $stack $side* ?_ ?_ ?_ ?_ ?_)))

/-- `B` at a row with word `w`. Leaves: target bound, pc, gpr, sp, view, test. -/
elab "walk_jump_at " valid:term ", " wn:num ", " hw:term ", " hi:term : tactic => withMainContext do
  let w := wn.getNat
  unless w &&& 0xfc000000 == (5 <<< 26) do throwError "not an unconditional branch {w}"
  let cert ← `(term| (by decide +kernel))
  let word ← `(term| ($(quote w) : BitVec 32))
  let imm ← `(term| ($(quote (w % 2^26)) : BitVec 26))
  evalTactic (← `(tactic| (
    have ck : ChecksFor (rebuildAvoid ++ fpLocs ++ btLocs) $word := ⟨$cert,$cert⟩
    have next := Table.Valid.checked $valid _ $word _ rfl (Eq.symm $hw) $hi ck $cert $cert
    refine Table.jumpStep $valid next $imm (by rw [$hw:term]; decide +kernel)
      (by rw [$hw:term]; decide +kernel) ?_ ?_ ?_ ?_ ?_ ?_)))

/-- `MOVZ` at a row with word `w`. Leaves: pc, gpr, sp, view, test. -/
elab "walk_movz_at " valid:term ", " wn:num ", " hw:term ", " hi:term : tactic => withMainContext do
  let w := wn.getNat
  unless w &&& 0x7f800000 == 0x52800000 do throwError "not a MOVZ {w}"
  let args ← fields w [(31,1),(21,2),(5,16),(0,5)]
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
    obtain ⟨t,_,_,post⟩ := movz (w := $word) cur.ready (cur.guard cont nr) $args $cert $cert $cert
    rw [gprVec_projRegs,h.gpr] at post
    refine ⟨t,h.reg $valid next (by rw [$hw:term]; exact post) ?_ ?_ ?_ ?_ ?_⟩)))

end CertiFFI.Card.Walk.Decode
end
