/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Caller
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0FeIsZeroRun
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0FeNormCert

/-! Decode the caller before and after the linked normalization. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0FeIsZero
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open IsaWitness.Release.TwoRun
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Walk.Listing
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open CT0Route CT0KernelEnv CT0ScIsZero CT0Caller
open IsaWitness.Forms.Impl.Forms.LoadStore
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 5000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore

/-- X0 is public until the final pair of data loads. X30 is hidden at
the restore, and recovered from the actual caller continuation. -/
def mask (k : Nat) : Nat → Bool :=
  if k ≤ 10 then CT0FeNorm.mask
  else if k = 11 then fun _ => true else callerGpr (fun _ => true) 7

def instr (imm : BitVec 26) (k : Nat) :=
  if k = 8 then CT0Bl.word imm else CtFeIsZero.words k

def loadOp (k : Nat) : LdpOffset.Fields := CT0ReadLeaf.fields CtFeIsZero.listing k

def storeOp (k : Nat) : StpOffset.Fields :=
  match CtFeIsZero.operands k with
  | .stp x => x
  | _ => ⟨0,0,0,0,0⟩

def addOp (k : Nat) : IsaWitness.Forms.Impl.Forms.AddSubImm.Fields :=
  match CtFeIsZero.operands k with
  | .addImm x | .subImm x => x
  | _ => ⟨0,0,0,0,0⟩

def readAt (k : Nat) := k = 1 ∨ k = 5 ∨ k = 9 ∨ k = 10 ∨ k = 11
def writeAt (k : Nat) := k = 2 ∨ k = 4 ∨ k = 7

theorem readCheck {k : Nat} (h : readAt k) :
    (loadOp k).sf = 1#1 ∧ LdpOffset.ovLDP (loadOp k) = false ∧
    LdpOffset.data.encode (loadOp k) = CtFeIsZero.words k ∧
    ((loadOp k).Rn.toNat < 31 → mask k (loadOp k).Rn.toNat = false) ∧
    mask k (loadOp k).Rt.toNat = true ∧ mask k (loadOp k).Rt2.toNat = true := by
  rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem writeCheck {k : Nat} (h : writeAt k) :
    (storeOp k).sf = 1#1 ∧ StpOffset.ovST (storeOp k) = false ∧
    StpOffset.data.encode (storeOp k) = CtFeIsZero.words k ∧
    ((storeOp k).Rn.toNat < 31 → mask k (storeOp k).Rn.toNat = false) := by
  rcases h with rfl|rfl|rfl <;> decide +kernel

def rd (k : Nat) (h : readAt k) :=
  IsaWitness.Release.TwoRun.LdpExact.offset (loadOp k) (readCheck h).1 (readCheck h).2.1

def extra (c : Context) (k : Nat) : State → Prop := by
  classical
  exact if h : readAt k then Load c (rd k h)
    else if writeAt k then Store c (storeOp k) else Core c

theorem retDec (c : Context) : Dec c (mask 18) (mask 18) (CtFeIsZero.words 18) (Core c) := by
  have d := ret_pair_between (mask 18) (fun _ h => h) (kernelPub_mono (by
    intro i hi
    simp [mask,callerGpr,scIsZeroSecGpr] at hi ⊢
    omega)) c.sec c.r0
  have sub (s : State) (h : Core c s) : extraAt c.r0 c.sec 7 s :=
    ⟨h.1,h.2.1,fun a => False.elim (by omega),h.2.2.2.1,fun _ => h.2.2.2.2 trivial⟩
  constructor
  · refine SPairM.mono ?_ ?_ (fun _ _ h => h) (fun _ _ h => h) d
    · intro s t h
      exact ⟨h.1,⟨h.2.1.1,h.2.1.2.1,sub _ h.2.1.2.2⟩,⟨h.2.2.1,h.2.2.2.1,sub _ h.2.2.2.2⟩⟩
    intro s t h
    have back (u : State) (a : extraAt c.r0 c.sec 7 u) : Core c u :=
      ⟨a.1,a.2.1,fun b => b.elim,a.2.2.2.1,fun _ => a.2.2.2.2 rfl⟩
    exact ⟨h.1,⟨h.2.1.1,h.2.1.2.1,back _ h.2.1.2.2⟩,⟨h.2.2.1,h.2.2.2.1,back _ h.2.2.2.2⟩⟩
  intro s h
  exact ok_all (fun _ => true) c.sec c.r0 7 (by decide) s ⟨h.1,h.2.1,sub _ h.2.2⟩

theorem localDec [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    (events : IsaWitness.Release.TwoRun.StpWord.WriteEvents) (c : Context) (imm : BitVec 26) (k : Nat) (hk : k < 19) :
    Dec c (mask k) (mask k) (instr imm k) (extra c k) ∧ Framed (instr imm k) (extra c k) := by
  unfold extra
  split
  · rename_i h
    obtain ⟨sf,ov,enc,vis,r,r'⟩ := readCheck h
    have ne : k ≠ 8 := by unfold readAt at h; omega
    rw [instr,ite_eq_right ne,← enc]
    exact ⟨loadDec c (mask k) _ sf ov vis r r',loadFrame c _ _⟩
  rename_i nr
  split
  · rename_i h
    obtain ⟨sf,ov,enc,vis⟩ := writeCheck h
    have ne : k ≠ 8 := by unfold writeAt at h; omega
    rw [instr,ite_eq_right ne,← enc]
    exact ⟨storeDec events c (mask k) _ sf ov vis,storeFrame c _ _⟩
  rename_i nw
  refine ⟨?_,coreFrame c _⟩
  by_cases h : k = 8
  · subst k; exact branchDec c (mask 8) imm
  rw [instr,ite_eq_right h]
  by_cases r : k = 18
  · subst k; exact retDec c
  apply regDec
  unfold readAt at nr
  unfold writeAt at nw
  by_cases a : k = 0
  · subst k
    exact CT0StackReg.subPublic (f := mask 0) (addOp 0) (by decide +kernel)
  by_cases m : k = 3 ∨ k = 6 ∨ k = 17
  · rcases m with rfl|rfl|rfl
    · exact CT0StackReg.addPublic (f := mask 3) (addOp 3) (by decide +kernel)
    · exact CT0StackReg.addPublic (f := mask 6) (addOp 6) (by decide +kernel)
    · exact CT0StackReg.addPublic (f := mask 17) (addOp 17) (by decide +kernel)
  have ok : (CtFeIsZero.operands k).encode = CtFeIsZero.words k ∧
      CT0Reg.checkMore (mask k) (CtFeIsZero.operands k) = true := by
    have rem : k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 := by omega
    rcases rem with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  rw [← ok.1]
  exact CT0Reg.checkedMore (fun _ h => h) _ ok.2

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0FeIsZero
