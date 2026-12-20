/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Early
public import CertiFFI.Card.Rules.Release.Export.AbiBytes
public import CertiFFI.Programs.Signer.Function.Card.IsCanonical.Claim

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl
open OSWitness.Contract OSWitness.Linux OSWitness.Machine
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step (el0ReadByte_seeReset)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local instance] SveV1Closed.modelFacts_ForArch SveV1Closed.step_StepFacts
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_PropsWalk

open CertiFFI.Programs.Signer.Function.Card.IsCanonical
open CertiFFI.Card.OS.Standard (abiView)
open IsaWitness.Std.UserView.Abi (read64)
open SvebM1b

variable {s : State} {base pa : VA}

def args (a : Scalar) (b : VA) (s : State) : Ent :=
  ⟨s.regs.gpr, s.regs.SP_EL0, a.l0.toBitVec, a.l1.toBitVec, a.l2.toBitVec, a.l3.toBitVec,
    a.l4.toBitVec, a.l5.toBitVec, a.l6.toBitVec, a.l7.toBitVec, userMem s, b⟩

private theorem pairBytes (lo hi : VA) (j : Nat) :
    (pair16 lo hi).extractLsb' (8 * j) 8 =
      if j < 8 then lo.extractLsb' (8 * j) 8 else hi.extractLsb' (8*(j-8)) 8 := by
  split <;> apply BitVec.eq_of_getLsbD_eq <;> intro i h
  · simp only [pair16, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
      BitVec.getLsbD_append,h,decide_true,Bool.true_and,ite_eq_left (show 8 * j + i < 64 by omega)]
  · simp only [pair16, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
      BitVec.getLsbD_append,h,decide_true,Bool.true_and,ite_eq_right (show ¬8 * j + i < 64 by omega)]
    rw [show 8 * j + i-64 = 8*(j-8) + i by omega]

private theorem pairAt (sys : EntryS base pa s) (bound : pa.toNat + 72 ≤ 2^55)
    (n : Nat) (hn : n + 16 ≤ 64) {lo hi : VA}
    (a : read64 (abiView (userSide s)) (pa + BitVec.ofNat 64 (8+n)) = some lo)
    (b : read64 (abiView (userSide s)) (pa + BitVec.ofNat 64 (16+n)) = some hi) :
    LineCert.LdpView (pa + BitVec.ofNat 64 (8+n)) lo hi (seeReset s) := by
  have bytes : ∀ j < 16, el0ReadByte? (seeReset s) (pa + BitVec.ofNat 64 (8+n) + BitVec.ofNat 64 j) =
      some ((pair16 lo hi).extractLsb' (8 * j) 8) := by
    intro j hj
    rw [el0ReadByte_seeReset,pairBytes]
    split
    · exact AbiBytes.read64_bytes a j (by omega)
    · have eq : pa + BitVec.ofNat 64 (8+n) + BitVec.ofNat 64 j =
          pa + BitVec.ofNat 64 (16+n) + BitVec.ofNat 64 (j-8) := by
        rw [BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add,
          show 8+n+j = 16+n+(j-8) by omega]
      rw [eq]
      exact AbiBytes.read64_bytes b (j-8) (by omega)
  refine ⟨sys.rdd,bytes,?_,by rw [BitVec.toNat_add,BitVec.toNat_ofNat]; omega⟩
  intro j hj
  have eq : pa + BitVec.ofNat 64 (8+n) + BitVec.ofNat 64 j =
      pa + 8 + BitVec.ofNat 64 (n+j) := by
    rw [BitVec.ofNat_add,BitVec.ofNat_add,BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have hb := bytes j hj
  rw [eq] at hb ⊢
  exact sys.leaf (n+j) (by omega) (by rw [hb]; rfl)

theorem inputOfEntry {e : IscE Scalar} (b : VA)
    (entry : iscEntry iscLimbs base e (userSide s)) (sys : EntryS base e.pa s) :
    Input (args e.a b s) s := by
  have a : (args e.a b s).a = e.pa := entry.1.x0
  constructor <;> rw [a]
  · exact pairAt sys entry.1.bound 0 (by decide) (entry.1.obj 0 (by decide)) (entry.1.obj 1 (by decide))
  · exact pairAt sys entry.1.bound 16 (by decide) (entry.1.obj 2 (by decide)) (entry.1.obj 3 (by decide))
  · exact pairAt sys entry.1.bound 32 (by decide) (entry.1.obj 4 (by decide)) (entry.1.obj 5 (by decide))
  · exact pairAt sys entry.1.bound 48 (by decide) (entry.1.obj 6 (by decide)) (entry.1.obj 7 (by decide))

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
