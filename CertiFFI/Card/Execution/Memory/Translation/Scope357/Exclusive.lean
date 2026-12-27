/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Memory.Translation.Scope357.Bits
public import IsaWitness.Release.Export.Memory.Translation.Scope357.Cases

open IsaWitness.Release.Export.Memory.Translation.Scope357 (Safe Scoped safe_call safe_cases safe_eod)
@[expose] public noncomputable section
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Forms.Impl IsaWitness.Forms.System.Missing11
namespace CertiFFI.Card.Execution.Memory.Translation.Scope357
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000


open IsaWitness.Forms.Impl.Forms.LoadStore.Exclusive
open IsaWitness.Forms.Impl.LdstKit

private theorem base {k : BitVec 64 → Prog} (r : BitVec 5) (h : ∀ addr, Safe (k addr)) :
    Safe (IsaWitness.Forms.Impl.LdstKit.baseProg r k) := by
  unfold IsaWitness.Forms.Impl.LdstKit.baseProg
  split
  · exact fun _ => ⟨⟨fun _ _ => ⟨⟨trivial, trivial⟩, trivial⟩,
      fun _ v => h v _⟩, fun v => h v _⟩
  · exact fun _ v => h v _

private theorem load (a unk : Bool) (n : Nat) (r t u : BitVec 5)
    (hu : unk = true → n = 32) :
    Safe (ExclPairLoad.exclLoadPairProg a n unk r t u) := by
  have spe : Safe (speExtendedTail (ExclPairLoad.exclArBit a) 1#1 0#1 true) :=
    fun _ => ⟨⟨fun _ _ => ⟨⟨trivial, trivial⟩, trivial⟩, fun _ => trivial⟩, trivial⟩
  unfold ExclPairLoad.exclLoadPairProg
  dsimp only
  intro G draw acc
  refine base r ?_ _
  intro addr
  refine safe_call (fun _ => ⟨⟨trivial, trivial⟩, trivial⟩) ?_
  intro _
  split
  · rename_i h
    rw [ite_eq_left (hu h)]
    exact fun _ _ => spe _
  split
  · refine safe_call (fun _ => ⟨⟨trivial, trivial⟩, trivial⟩) ?_
    intro data G be
    cases be <;> exact spe _
  · let reads : Prog :=
      .call (fun _ => .mem (.read (BitVec.addInt addr 0) 8 acc)) fun w =>
        setX t w (.call (fun _ => .mem (.read (BitVec.addInt addr 8) 8 acc)) fun v =>
          setX u v (speExtendedTail (ExclPairLoad.exclArBit a) 1#1 0#1 true))
    have ok : Safe reads :=
      fun _ => ⟨fun _ _ => ⟨⟨trivial, trivial⟩, trivial⟩,
        fun _ => ⟨fun _ _ => ⟨⟨trivial, trivial⟩, trivial⟩, fun _ => spe _⟩⟩
    split
    · exact safe_call (fun _ => ⟨⟨trivial, trivial⟩, trivial⟩) (fun _ => ok)
    · exact ok

private theorem pair (b a : Bool) (n : Nat) (r t u : BitVec 5)
    (no : t.toNat = u.toNat → n = 32) :
    Safe (ExclPairLoad.exclLoadPairCUProg b a n r t u) := by
  unfold ExclPairLoad.exclLoadPairCUProg ExclStoreCU.cuStep
  split
  · rename_i he
    intro G rank
    dsimp only
    split
    · exact safe_eod (p := .raise (fun _ => exception.Error_ExceptionTaken ())) b
        (fun _ => trivial) _
    · exact safe_eod (p := .raise (fun _ => exception.Error_Undefined ())) b
        (fun _ => trivial) _
    · exact safe_eod b (load _ _ _ _ _ _ (fun _ => no (beq_iff_eq.mp he))) _
  · exact safe_eod b (load _ _ _ _ _ _ (by simp))

theorem ldxp_scoped : Scoped LDXP.data := by
  refine safe_cases LDXP.prog _ _ LDXP.encode ?_
  intro b x h
  apply pair
  intro he
  by_cases hs : x.sz = 1#1
  · have e : x.Rt = x.Rt2 := BitVec.eq_of_toNat_eq he
    have bad := h.1.2.1
    unfold LDXP.encode at bad
    rw [hs, ← e, ldxpOverlap128Word_pair _ (.inl rfl)] at bad
    contradiction
  · simp [LDXP.elsz, hs]

theorem ldaxp_scoped : Scoped LDAXP.data := by
  refine safe_cases LDAXP.prog _ _ LDAXP.encode ?_
  intro b x h
  apply pair
  intro he
  by_cases hs : x.sz = 1#1
  · have e : x.Rt = x.Rt2 := BitVec.eq_of_toNat_eq he
    have bad := h.1.2.1
    unfold LDAXP.encode at bad
    rw [hs, ← e, ldxpOverlap128Word_pair _ (.inr rfl)] at bad
    contradiction
  · simp [LDAXP.elsz, hs]


end CertiFFI.Card.Execution.Memory.Translation.Scope357
