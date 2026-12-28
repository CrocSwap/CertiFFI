/- SPDX-License-Identifier: Apache-2.0 -/
module
public meta import Lean
public import CertiFFI.Card.Walk.Branch
public import CertiFFI.Card.Walk.Thread
public import CertiFFI.Card.Walk.Terminal
public import CertiFFI.Card.Walk.Decode

public section
namespace CertiFFI.Card.Walk
open IsaWitness.Release.Export.SvebM1b (btLocs)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)

theorem Table.Valid.wordAt {a : Table} (_valid : a.Valid) (i : Nat) (w : BitVec 32)
    (h : a.word i = w) : a.word i = w := h

end CertiFFI.Card.Walk
end

public meta section
namespace CertiFFI.Card.Walk.Decode
open IsaWitness.Release.Export.SvebM1b (btLocs)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open Lean Meta Elab Tactic
open CertiFFI.Card.Rules.Release.Export
open KitL1 S3RebuildCfg SvebM1b
set_option autoImplicit false

elab "walk_branch " valid:term : tactic => withMainContext do
  let (w,i,n) ← siteWord
  let (name,args) ← if w &&& 0x7f000000 == 0x34000000 then
      pure (``Table.cbzStep, ← fields w [(31,1),(5,19),(0,5)])
    else if w &&& 0xff000010 == 0x54000000 then
      pure (``Table.bcondStep, ← fields w [(5,19),(0,4)])
    -- B and BL share bits 30:26. Bit 31 selects the link variant.
    else if (w >>> 26) % 32 == 0b00101 then
      pure ((if w >>> 31 == 0 then ``Table.jumpStep else ``Table.blStep),
        ← `(term| ($(quote (w % 2^26)) : BitVec 26)))
    else throwError "unsupported branch instruction {w}"
  let lem := mkIdent name
  let cert ← `(term| (by decide +kernel))
  let word ← `(term| ($(quote w) : BitVec 32))
  evalTactic (← `(tactic| (
    have ck : ChecksFor (rebuildAvoid ++ fpLocs ++ btLocs) $word := ⟨$cert,$cert⟩
    have next := Table.Valid.checked $valid $(quote i) $word $(quote n) rfl rfl $cert ck $cert $cert
    have hw := Table.Valid.wordAt $valid $(quote i) $word rfl
    refine $lem $valid next $args (by rw [hw]; decide +kernel) (by rw [hw]; decide +kernel)
      ?_ ?_ ?_ rfl rfl ?_
    all_goals try exact True.intro)))

elab "walk_tls " valid:term : tactic => withMainContext do
  let (w,i,n) ← siteWord
  let word ← `(term| ($(quote w) : BitVec 32))
  evalTactic (← `(tactic| (
    have hw := Table.Valid.wordAt $valid $(quote i) $word rfl
    refine Table.thread $valid (show $(quote i)+1 < $(quote n) from by decide)
      $(quote (w % 32)) (by rw [hw]; decide +kernel) (by rw [hw]; decide +kernel)
      (by decide) (by rw [hw]; decide +kernel) (by rw [hw]; decide +kernel)
      ?_ ?_ ?_ rfl rfl ?_
    all_goals try exact (fun _ => True.intro))))

end CertiFFI.Card.Walk.Decode
end
