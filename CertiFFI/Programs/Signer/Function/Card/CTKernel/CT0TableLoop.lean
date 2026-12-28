/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0TableBlocks

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Table
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Programs.Signer.Function.CTKernel Gen CtTableSelect CtTableSelectBlocks EC
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open CT0Route CT0KernelEnv
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 1800000

variable {c : Context} {E : Env} {P : State → Prop} {b : Public}

variable {i : Nat}

structure Args (b : Public) (i : Nat) (s : State) : Prop extends Cursor b i s where
  dst : s.regs.gpr[0] = b.sp - 120#64
  src : s.regs.gpr[1] = b.row i

def beforeCall (b : Public) (i j : Nat) (s : State) :=
  (j = 2 → s.regs.gpr[0] = b.sp - 120#64) ∧
  (j = 3 → s.regs.gpr[1] = b.row i) ∧ (j = 6 → Args b i s)

theorem setupSnap {s t : State} {j : Nat} (h : Cursor b i s)
    (st : block1State s (c.base listing) s.regs.gpr s.regs.SP_EL0 none (mem s) j t) :
    beforeCall b i j t := by
  have slot : (b1_g_17 (c.base listing) s.regs.gpr s.regs.SP_EL0 none (mem s))[0] =
      b.sp - 120#64 := by
    rw [b1_g_17,getElem_setIfInBounds_eq _ (by decide),addImm_sp_val _ _ _ 0 8,h.sp]
    bv_omega
  have src : (b1_g_18 (c.base listing) s.regs.gpr s.regs.SP_EL0 none (mem s))[1] =
      b.row i := by
    rw [b1_g_18,getElem_setIfInBounds_eq' _ (by decide) (by decide),mov_orr_val _ 21 1 (by decide)]
    change (b1_g_17 _ _ _ _ _)[21] = _
    rw [b1_g_17,getElem_setIfInBounds_ne _ (by decide) (by decide),
      b1_g_16,getElem_setIfInBounds_ne _ (by decide) (by decide),h.row]
  refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> simp only [block1State] at st
  · rw [st.2.1,slot]
  · rw [st.2.1,src]
  · refine ⟨⟨st.2.2.1.trans h.sp,?_,?_⟩,?_,?_⟩ <;> rw [st.2.1] <;>
      simp only [b1_g_21,b1_g_20,b1_g_19] <;>
      (repeat rw [getElem_setIfInBounds_ne _ (by decide) (by decide)])
    · simp only [b1_g_18,b1_g_17,b1_g_16]
      repeat rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      exact h.row
    · simp only [b1_g_18,b1_g_17,b1_g_16]
      repeat rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
      exact h.counter
    · rw [b1_g_18,getElem_setIfInBounds_ne _ (by decide) (by decide),slot]
    · exact src

def Boundary (E : Env) (c : Context) (P : State → Prop) (b : Public) (i a k : Nat) :=
  ∀ s, reached P a s → Region.At E (c.pc listing k) s ∧ Cursor b i s

theorem setupSegment (im : Image E c) (h : Boundary E c P b i (start i) 15) :
    Segment E c P (start i) 15 6 (beforeCall b i) := by
  refine ⟨fun s hs => (h s hs).1,?_⟩
  intro s hs j pos bound
  obtain ⟨pc,cur⟩ := h s hs
  rw [addr _ _ (by decide)] at pc
  obtain ⟨t,r,_,ht,st⟩ := block1Prefix E im.good im.det s _ s.regs.gpr s.regs.SP_EL0 none
    (mem s) im.code ⟨trivial⟩ j pos bound s pc (atState_of_walk (Walks.refl _))
  rw [addr _ _ (by omega)]
  exact ⟨t,r,ht,setupSnap (c := c) cur st⟩

def cmp (i : Nat) :=
  (ArmFull.Functions.AddWithCarry (BitVec.ofNat 64 (i+2))
    (AddSubImm.opnd2 true 16#64) (AddSubImm.cin true)).2

theorem guard : ∀ i : Fin 15, condHolds 1#4 (cmp i.val) = decide (i.val+1 < 15) := by
  decide +kernel

def afterCall (b : Public) (i j : Nat) (s : State) :=
  (j = 2 → s.regs.gpr[21] = b.row (i+1)) ∧
  (j = 3 → Cursor b (i+1) s ∧ flagsMatch (some (cmp i)) s)

theorem updateSnap {s t : State} {j : Nat} (h : Cursor b i s)
    (st : block2State s (c.base listing) s.regs.gpr s.regs.SP_EL0 none (mem s) j t) :
    afterCall b i j t := by
  let base := c.base listing
  let g := s.regs.gpr
  let sp := s.regs.SP_EL0
  let v := mem s
  have count : (b2_g_23 base g sp none v)[22] = BitVec.ofNat 64 (i+2) := by
    rw [b2_g_23,getElem_setIfInBounds_eq _ (by decide),addImm_gpr_val _ _ _ 22 22 1 (by decide)]
    change s.regs.gpr[22] + BitVec.ofNat 64 1 = _
    rw [h.counter,← BitVec.ofNat_add]
  have row : (b2_g_24 base g sp none v)[21] = b.row (i+1) := by
    rw [b2_g_24,getElem_setIfInBounds_eq _ (by decide),addImm_gpr_val _ _ _ 21 21 72 (by decide)]
    change (b2_g_23 _ _ _ _ _)[21] + BitVec.ofNat 64 72 = _
    rw [b2_g_23,getElem_setIfInBounds_ne _ (by decide) (by decide)]
    change s.regs.gpr[21] + _ = _
    rw [h.row,Public.row,Public.row,BitVec.add_assoc,← BitVec.ofNat_add,Nat.mul_add,Nat.mul_one]
  have n : (b2_g_24 base g sp none v)[22] = BitVec.ofNat 64 (i+2) := by
    rw [b2_g_24,getElem_setIfInBounds_ne _ (by decide) (by decide),count]
  have flags : b2_fl_25 base g sp none v = cmp i := by
    change (ArmFull.Functions.AddWithCarry
      (IsaWitness.Release.Export.KitL1.op64U 22#5 (snapRegs (pcAt base 24) (b2_g_24 base g sp none v) sp 0#4))
      (AddSubImm.opnd2 true (AddSubImm.immOf 16#12 0#1)) (AddSubImm.cin true)).2 = _
    simp only [IsaWitness.Release.Export.KitL1.op64U,snapRegs,show (22#5).toNat < 31 by decide,↓reduceDIte]
    change (ArmFull.Functions.AddWithCarry (b2_g_24 base g sp none v)[22] _ _).2 = _
    rw [n]; rfl
  refine ⟨?_,?_⟩ <;> rintro rfl <;> simp only [block2State] at st
  · rw [st.2.1]; exact row
  · refine ⟨⟨st.2.2.1.trans h.sp,?_,?_⟩,?_⟩
    · rw [st.2.1,b2_g_25,getElem_setIfInBounds_ne _ (by decide) (by decide)]; exact row
    · rw [st.2.1,b2_g_25,getElem_setIfInBounds_ne _ (by decide) (by decide)]; exact n
    · rw [← flags]; exact st.2.2.2.1

theorem updateSegment (im : Image E c) (h : Boundary E c P b i (resume i) 22) :
    Segment E c P (resume i) 22 3 (afterCall b i) := by
  refine ⟨fun s hs => (h s hs).1,?_⟩
  intro s hs j pos bound
  obtain ⟨pc,cur⟩ := h s hs
  rw [addr _ _ (by decide)] at pc
  obtain ⟨t,r,_,ht,st⟩ := block2Prefix E im.good im.det s _ s.regs.gpr s.regs.SP_EL0 none
    (mem s) im.code ⟨trivial⟩ j pos bound s pc (atState_of_walk (Walks.refl _))
  rw [addr _ _ (by omega)]
  exact ⟨t,r,ht,updateSnap (c := c) cur st⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Table
end
