/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0TableLoop

@[expose] public noncomputable section
attribute [local instance] CertiFFI.Programs.Signer.Function.Card.CTKernel.Load.signed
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

open CT0Plan CT0LabelPlan CtTableSelectRoute
open IsaWitness.Release.Export.FormInventory (fullInventory)
variable {i : Nat}

def calleePC (c : Context) := (c.child listing 21).pc CtGeCmov.listing 0

structure ChildStart (c : Context) (b : Public) (i : Nat) (s : State) : Prop extends Args b i s where
  lr : s.regs.gpr[30] = c.pc listing 22

theorem invoke (im : Image E c) (base : c.base = Shared.base)
    (bl : E.code (c.pc listing 21) (words 21)) (target : ∃ w, E.code (calleePC c) w)
    {s : State} (pc : Region.At E (c.pc listing 21) s) (args : Args b i s) :
    ∃ t, Trace 1 s t ∧ Region.At E (calleePC c) t ∧ ChildStart c b i t := by
  obtain ⟨w,hw⟩ := target
  have linkEq : Table.destination (c.pc listing 21) 67108800#26 = calleePC c := by
    change _ = c.pc CtGeCmov.listing 0
    exact CT0LabelPlan.link (k := 21) (delta := BitVec.ofInt 64 (4 * (-43)))
      (by decide) (by decide +kernel) (linkedOfCheck placed base 21 (by decide) rfl)
  have low : (Table.destination (c.pc listing 21) 67108800#26).toNat < 2^55 := by
    rw [linkEq]; have := im.good.low _ _ hw; omega
  obtain ⟨t,r,_,ht,st⟩ := stepBlTimed (s₀ := s) (g := s.regs.gpr)
    (sp := s.regs.SP_EL0) (fl := none) (V := mem s) im.good im.det 67108800#26 bl hw
    (continues_of_ok (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    low linkEq s pc (atState_of_walk (Walks.refl _))
  refine ⟨t,r,ht,⟨⟨⟨st.2.2.1.trans args.sp,?_,?_⟩,?_,?_⟩,?_⟩⟩
  · rw [st.2.1,getElem_setIfInBounds_ne _ (by decide) (by decide),args.row]
  · rw [st.2.1,getElem_setIfInBounds_ne _ (by decide) (by decide),args.counter]
  · rw [st.2.1,getElem_setIfInBounds_ne _ (by decide) (by decide),args.dst]
  · rw [st.2.1,getElem_setIfInBounds_ne _ (by decide) (by decide),args.src]
  · rw [st.2.1,getElem_setIfInBounds_eq _ (by decide),addr c 21 (by decide),addr c 22 (by decide)]
    unfold pcAt; bv_omega

def successor (i : Nat) := if i+1 < 15 then 15 else 26

theorem branch (im : Image E c) (hi : i < 15) {s : State}
    (pc : Region.At E (c.pc listing 25) s) (cur : Cursor b (i+1) s)
    (flags : flagsMatch (some (cmp i)) s) :
    ∃ t, Trace 1 s t ∧ Region.At E (c.pc listing (successor i)) t ∧ Cursor b (i+1) t := by
  let base := c.base listing
  have dst : Table.destination (pcAt base 25) 524278#19 = pcAt base 15 :=
    bcond_taken_eq base entry 25 15 _ (by decide)
  have low : (Table.destination (pcAt base 25) 524278#19).toNat < 2^55 := by
    rw [dst]
    obtain ⟨w,hw⟩ := im.code.2 15 (by decide)
    have bound : (pcAt base 15).toNat + 4 ≤ 2^55 := im.good.low _ _ hw; omega
  have lt : successor i < 41 := by unfold successor; split <;> decide
  have next : (if condHolds 1#4 (cmp i) then Table.destination (pcAt base 25) 524278#19
      else pcAt base 25 + 4#64) = pcAt base (successor i) := by
    rw [dst,guard ⟨i,hi⟩]
    simp only [successor,decide_eq_true_eq]
    split <;> unfold pcAt <;> bv_omega
  have st : atState s s.regs.gpr s.regs.SP_EL0 (some (cmp i)) (mem s) s :=
    ⟨Walks.refl _,rfl,rfl,flags,fun _ _ => rfl⟩
  rw [addr _ _ (by decide)] at pc
  rw [addr _ _ lt]
  obtain ⟨w,hw⟩ := im.code.2 _ lt
  obtain ⟨t,r,_,ht,post⟩ := stepBcondTimed (fl := cmp i) (s₀ := s) (g := s.regs.gpr)
    (sp := s.regs.SP_EL0) (V := mem s) im.good im.det ⟨524278,1⟩
    (im.code.1 25 (by decide)) hw (continues_of_ok (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) low next s pc st
  exact ⟨t,r,ht,post.2.2.1.trans cur.sp,by rw [post.2.1,cur.row],by rw [post.2.1,cur.counter]⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Table
end
