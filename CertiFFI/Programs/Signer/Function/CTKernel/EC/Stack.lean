/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.CalleeFrame
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.BlockGlue

/-! Split the incoming stack window at the EC prologue and transport the
callee's part to the actual state reached by a BL. -/
open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
open IsaWitness.Release.Export.KitMem (Untagged)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.EC
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Rules.Release.Export KitMem
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open OSWitness.Machine
set_option autoImplicit false

variable {E : Env} {s t : State} {sp : BitVec 64} {frame depth d : Nat}

theorem frame_subset_scratch (sp : BitVec 64) (frame depth : Nat) (q : BitVec 64)
    (h : InRange (sp - BitVec.ofNat 64 frame) frame q) :
    InStackScratch sp (frame + depth) q := by
  obtain ⟨j,hj,rfl⟩ := h
  refine ⟨depth + j, by omega, ?_⟩
  rw [BitVec.ofNat_add, BitVec.ofNat_add]
  bv_omega

theorem callee_subset_scratch (sp : BitVec 64) (frame : Nat) (hd : d ≤ depth) (q : BitVec 64)
    (h : InStackScratch (sp - BitVec.ofNat 64 frame) d q) :
    InStackScratch sp (frame + depth) q := by
  obtain ⟨j,hj,rfl⟩ := h
  refine ⟨depth - d + j, by omega, ?_⟩
  have eq : BitVec.ofNat 64 (depth - d) + BitVec.ofNat 64 d = BitVec.ofNat 64 depth := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel hd]
  have cancel (a b c : BitVec 64) : a - (b + c) + b = a - c := by bv_omega
  rw [BitVec.ofNat_add, BitVec.ofNat_add, ← eq, ← BitVec.sub_sub, ← BitVec.add_assoc, cancel]

abbrev StackWindow (E : Env) (s : State) (sp : BitVec 64) (frame depth : Nat) :=
  StackBudget E s (sp - BitVec.ofNat 64 (frame + depth)) (frame + depth)

theorem StackWindow.split (h : StackWindow E s sp frame depth) :
    StackBudget E s (sp - BitVec.ofNat 64 frame - BitVec.ofNat 64 depth) (depth + frame) := by
  unfold StackWindow at h
  rw [BitVec.ofNat_add, ← BitVec.sub_sub] at h
  rwa [Nat.add_comm depth frame]

theorem StackWindow.localFrame (h : StackWindow E s sp frame depth) (hd : 16 ∣ depth) :
    StackBudget E s (sp - BitVec.ofNat 64 frame) frame :=
  h.split.own hd

theorem StackWindow.atCall (h : StackWindow E s sp frame depth)
    (w : Walks (seeReset s) (seeReset t)) (ht : t.regs.SP_EL0 = sp - BitVec.ofNat 64 frame)
    (hle : d ≤ depth) (hd : 16 ∣ depth - d) :
    StackBudget E t (t.regs.SP_EL0 - BitVec.ofNat 64 d) d := by
  rw [ht]
  exact (h.split.callee hle hd).carry w

theorem StackWindow.separate (h : StackWindow E s sp frame depth) (hle : d ≤ depth) :
    DisjointRange (sp - BitVec.ofNat 64 frame) frame
      (sp - BitVec.ofNat 64 frame - BitVec.ofNat 64 d) d := by
  rintro q ⟨j,hj,rfl⟩ ⟨k,hk,eq⟩
  exact own_disj_callee h.split hle hj ⟨k,hk,by rw [eq]; rfl⟩

open CertiFFI.Card.Walk.OpStep
open S3Rebuild S3RebuildCfg SvebM1b CycleKeepsUser
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)

/-- Only the linked state needs a mapped LR. The same step leaves the
read-only data protected by P unchanged. -/
theorem linkedEntry {u : State} {pc : BitVec 64} {P : BitVec 64 → Prop}
    (mapped : ∃ w, E.code (pc + 4#64) w)
    (low : ∀ q, P q → Untagged q)
    (mem : MemAgreeOn P s u)
    (link : atState s (u.regs.gpr.set 30 (pc + 4#64) (by decide)) u.regs.SP_EL0
      none (el0ReadByte? (seeReset u)) t) :
    (∃ w, E.code (gprAt t 30) w) ∧ MemAgreeOn P s t := by
  constructor
  · rw [gprAt_of_atState link (by decide), Vector.getElem_set_self]
    exact mapped
  · intro q hq
    rw [el0ReadByte_of_atState link (low q hq), el0ReadByte_seeReset]
    exact mem q hq

end CertiFFI.Programs.Signer.Function.CTKernel.EC
end
