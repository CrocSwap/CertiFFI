/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.DecodeAt
public import CertiFFI.Card.Walk.BytePost
public meta import CertiFFI.Card.Walk.Decode

/-! Post-index byte load/store at a row whose index need not be a numeral. -/
public meta section
namespace CertiFFI.Card.Walk.Decode
open IsaWitness.Release.Export.SvebM1b (btLocs)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open Lean Meta Elab Tactic
open CertiFFI.Card.Rules.Release.Export
open KitL1 S3RebuildCfg SvebM1b
set_option autoImplicit false

/-- `LDRB`/`STRB` post-index at a row with word `w`. Leaves: addr, pc, gp, sp, view, test. -/
elab "walk_byte_post_at " valid:term ", " wn:num ", " hw:term ", " hi:term ", " access:term : tactic =>
    withMainContext do
  let w := wn.getNat
  let cert ← `(term| (by decide +kernel))
  let word ← `(term| ($(quote w) : BitVec 32))
  let args ← fields w [(12,9),(5,5),(0,5)]
  let stack ← `(term| (by intro eq; exact False.elim ((by decide +kernel : _ ≠ 31) eq)))
  let lem ← if w &&& 0xffe00c00 == 0x38400400 then pure (mkIdent ``Table.readBytePost)
    else if w &&& 0xffe00c00 == 0x38000400 then pure (mkIdent ``Table.writeBytePost)
    else throwError "unsupported post-index byte instruction {w}"
  evalTactic (← `(tactic| (
    have ck : ChecksFor (rebuildAvoid ++ fpLocs ++ btLocs) $word := ⟨$cert,$cert⟩
    have next := Table.Valid.checked $valid _ $word _ rfl (Eq.symm $hw) $hi ck $cert $cert
    refine $lem $valid next $args (by rw [$hw:term]; decide +kernel)
      (by rw [$hw:term]; decide +kernel) $cert $access ?_ $stack ?_ ?_ ?_ ?_ ?_)))

end CertiFFI.Card.Walk.Decode
end
