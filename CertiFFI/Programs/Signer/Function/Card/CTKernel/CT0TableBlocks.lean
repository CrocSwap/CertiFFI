/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0TableSpan
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.BlockGlue
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtTableSelectBlocks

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

theorem addr (c : Context) (k : Nat) (hk : k < 41) :
    c.pc listing k = pcAt (c.base listing) k :=
  ite_eq_right (Nat.ne_of_lt hk)

open IsaWitness.Std.Translate

abbrev mem (s : State) := el0ReadByte? (seeReset s)

structure Image (E : Env) (c : Context) : Prop where
  good : E.Safe
  det : CodeDet E.code
  code : CodeAt E (c.base listing)

structure Cursor (b : Public) (i : Nat) (s : State) : Prop where
  sp : s.regs.SP_EL0 = b.sp - 128#64
  row : s.regs.gpr[21] = b.row i
  counter : s.regs.gpr[22] = BitVec.ofNat 64 (i+1)

structure Start (E : Env) (c : Context) (b : Public) (s : State) : Prop where
  pc : Region.At E (c.pc listing 0) s
  sp : s.regs.SP_EL0 = b.sp
  out : s.regs.gpr[0] = b.out
  lr : s.regs.gpr[30] = c.ret
  page : (b0_g_4 (c.base listing) s.regs.gpr s.regs.SP_EL0 none (mem s))[21] = b.page
  table : (b0_g_5 (c.base listing) s.regs.gpr s.regs.SP_EL0 none (mem s))[21] = b.table
  ok : Block0Ok E s (c.base listing) s.regs.gpr s.regs.SP_EL0 none (mem s)

def initial (b : Public) (j : Nat) (t : State) :=
  (j = 4 → t.regs.gpr[21] = b.page) ∧ (j = 5 → t.regs.gpr[21] = b.table) ∧
  (j = 8 → t.regs.gpr[19] = b.out) ∧ (j = 15 → Cursor b 0 t)

private theorem initSnap {s t : State} {j : Nat} (h : Start E c b s)
    (st : block0State s (c.base listing) s.regs.gpr s.regs.SP_EL0 none (mem s) j t) :
    initial b j t := by
  refine ⟨?_,?_,?_,?_⟩ <;> rintro rfl <;> simp only [block0State] at st
  · rw [st.2.1]; exact h.page
  · rw [st.2.1]; exact h.table
  · rw [st.2.1,b0_g_8,getElem_setIfInBounds_eq' _ (by decide) (by decide),
      mov_orr_val _ 0 19 (by decide)]
    change (b0_g_7 _ _ _ _ _)[0] = _
    simp only [b0_g_7,b0_g_5,b0_g_4,b0_g_3]
    repeat rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact h.out
  · constructor
    · rw [st.2.2.1,b0_sp_1,subImm_sp_val _ _ _ 31 128,h.sp]; rfl
    · rw [st.2.1,b0_g_10,getElem_setIfInBounds_ne _ (by decide) (by decide),
        b0_g_8,getElem_setIfInBounds_ne _ (by decide) (by decide),
        b0_g_7,getElem_setIfInBounds_ne _ (by decide) (by decide),h.table]
      simp [Public.row]
    · rw [st.2.1,b0_g_10,getElem_setIfInBounds_ne _ (by decide) (by decide),
        b0_g_8,getElem_setIfInBounds_ne _ (by decide) (by decide),
        b0_g_7,getElem_setIfInBounds_ne _ (by decide) (by decide),
        b0_g_5,getElem_setIfInBounds_ne _ (by decide) (by decide),
        b0_g_4,getElem_setIfInBounds_ne _ (by decide) (by decide),
        b0_g_3,getElem_setIfInBounds_eq _ (by decide)]
      unfold IsaWitness.Release.Export.KitL1.moveWideG MoveWide.moveResult
      simp only [show (⟨0,0,1,22⟩ : MoveWide.Fields).sf = 1#1 ↔ False by decide,
        show (ArmFull.MoveWideOp.MoveWideOp_Z == ArmFull.MoveWideOp.MoveWideOp_N) = true ↔ False by decide,
        show (ArmFull.MoveWideOp.MoveWideOp_Z == ArmFull.MoveWideOp.MoveWideOp_K) = true ↔ False by decide,
        ↓reduceIte]
      decide

theorem initSegment (im : Image E c) (beginning : ∀ s, P s → Start E c b s) :
    Segment E c P 0 0 15 (initial b) := by
  constructor
  · rw [reached_zero]; exact fun s hs => (beginning s hs).pc
  intro s hs j pos bound
  rw [reached_zero] at hs
  have h := beginning s hs
  have pc := h.pc
  rw [addr _ _ (by decide)] at pc
  obtain ⟨t,r,_,ht,st⟩ := block0Prefix E im.good im.det s _ _ _ _ _ im.code h.ok j pos bound
    s pc (atState_of_walk (Walks.refl _))
  rw [addr _ _ (by omega)]
  exact ⟨t,r,ht,initSnap h st⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Table
end
