/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Access
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtSha256CompressRegion
public import CertiFFI.Card.Walk.Snapshot

/-! Instantiation of the generated compression region up to its final RET. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Compression
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card
open Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open Gen.CtSha256CompressBlocks
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Std.UserView

variable {E : Env} {base : BitVec 64} {c : Call}

structure Image (E : Env) (base : BitVec 64) : Prop where
  good : E.Safe
  det : CodeDet E.code
  code : CodeAt E base
  low : ∀ i, i < Gen.CtSha256Compress.count → (pcAt base i).toNat < 2 ^ 55

private theorem Image.target (im : Image E base) (j : Nat) (hj : j < Gen.CtSha256Compress.count)
    {i : Nat} {imm : BitVec 19}
    (off : BitVec.ofNat 64 (4 * i) + Sail.BitVec.signExtend (imm ++ 0#2) 64 =
      BitVec.ofNat 64 (4 * j)) :
    (Walk.Table.destination (pcAt base i) imm).toNat < 2 ^ 55 := by
  unfold Walk.Table.destination pcAt
  rw [BitVec.add_assoc, off]
  exact im.low j hj

/-- From entry to the RET site, conditional on the generated code and call requirements. -/
theorem contract (im : Image E base) (hr : Requirements E base c) :
    Contract E (pcAt base 0) (pcAt base (Gen.CtSha256Compress.count - 1))
      (atSnap c.s₀ c.init) (holds c.s₀ (Post c)) := by
  refine Gen.CtSha256CompressRegion.region_contract E base 15 47 63 _ _
    (holds c.s₀ (Loading c 16)) (holds c.s₀ (ExpandingWords c 48)) (holds c.s₀ (Finished c))
    (fun k => holds c.s₀ (Loading c (15-k)))
    (fun k => holds c.s₀ (ExpandingWords c (47-k)))
    (fun k => holds c.s₀ (Running c (63-k))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact establish (block0 E im.good im.det c.s₀ base _ _ _ _ im.code
      (Frame.access _ _ _ _ _ hr.saves)) (enter base hr)
  · intro k hk
    apply fromHolds
    rintro ⟨g,sp,fl,V⟩ h
    let i : Fin 16 := ⟨15-(k+1), by omega⟩
    have flag := (Input.advance base g sp fl V _ _ i h.2).2
    rw [show 15-k = i.val+1 by dsimp [i]; omega]
    refine establish (block1_taken E im.good im.det c.s₀ base g sp fl V _ im.code
      (loadAccess hr i h) (im.target 6 (by decide) (by decide +kernel)) ?_) (load base g sp fl V i h)
    exact flag.trans (by simp [i]; omega)
  · apply fromHolds
    rintro ⟨g,sp,fl,V⟩ h
    let i : Fin 16 := ⟨15, by decide⟩
    exact establish (block1_fall E im.good im.det c.s₀ base g sp fl V _ im.code
      (loadAccess hr i h) (im.target 6 (by decide) (by decide +kernel))
      (Input.advance base g sp fl V _ _ i h.2).2) (load base g sp fl V i h)
  · apply fromHolds
    rintro ⟨g,sp,fl,V⟩ h
    exact establish (block2 E im.good im.det c.s₀ base g sp fl V _ im.code
      (loadedAccess hr h)) (loaded base g sp fl V h)
  · intro k hk
    apply fromHolds
    rintro ⟨g,sp,fl,V⟩ h
    let n := 47-(k+1)
    have hn : n < 48 := by unfold n; omega
    have flag := (Expansion.advance base g sp fl V _ n hn h.2).2
    rw [show 47-k = n+1 by unfold n; omega]
    refine establish (block3_taken E im.good im.det c.s₀ base g sp fl V _ _ _ im.code
      (Expansion.access _ _ _ _ _ (h.1.slots hr) hn h.2)
      (im.target 14 (by decide) (by decide +kernel)) ?_) (expand base g sp fl V n hn h)
    exact flag.trans (by simp [n]; omega)
  · apply fromHolds
    rintro ⟨g,sp,fl,V⟩ h
    have hn : 47 < 48 := by decide
    exact establish (block3_fall E im.good im.det c.s₀ base g sp fl V _ _ _ im.code
      (Expansion.access _ _ _ _ _ (h.1.slots hr) hn h.2)
      (im.target 14 (by decide) (by decide +kernel))
      (Expansion.advance base g sp fl V _ 47 hn h.2).2) (expand base g sp fl V 47 hn h)
  · apply fromHolds
    rintro ⟨g,sp,fl,V⟩ h
    exact establish (block4 E im.good im.det c.s₀ base g sp fl V _ _ _ _ _ _ _ _ im.code
      (setupAccess hr h)) (setup base g sp fl V hr h)
  · intro k hk
    apply fromHolds
    rintro ⟨g,sp,fl,V⟩ h
    let n := 63-(k+1)
    have hn : n < 64 := by unfold n; omega
    have flag := (Rounds.advance base g sp fl V _ _ _ n _ hn hr.table h.2).2
    rw [show 63-k = n+1 by unfold n; omega]
    refine establish (block5_taken E im.good im.det c.s₀ base g sp fl V _ _ im.code
      (roundAccess hr n hn h) (im.target 48 (by decide) (by decide +kernel)) ?_)
      (round base g sp fl V hr n hn h)
    exact flag.trans (by simp [n]; omega)
  · apply fromHolds
    rintro ⟨g,sp,fl,V⟩ h
    have hn : 63 < 64 := by decide
    exact establish (block5_fall E im.good im.det c.s₀ base g sp fl V _ _ im.code
      (roundAccess hr 63 hn h) (im.target 48 (by decide) (by decide +kernel))
      (Rounds.advance base g sp fl V _ _ _ 63 _ hn hr.table h.2).2)
      (last base g sp fl V hr h)
  · apply fromHolds
    rintro ⟨g,sp,fl,V⟩ h
    exact establish (block6 E im.good im.det c.s₀ base g sp fl V _ _ _ _ _ _ im.code
      (tailAccess hr h)) (exitPost base g sp fl V h)

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Compression
end
