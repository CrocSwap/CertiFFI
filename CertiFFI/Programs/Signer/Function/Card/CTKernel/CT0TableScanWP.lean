/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0TableMemory
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0TableLoop

open IsaWitness.Release.Export.KitMem (Untagged)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.TableRecorded
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Entry CertiFFI.Card.Interrupt
open CertiFFI.Card.Rules.Release.Export KitMem SvebM1b
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 700000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

open CtTableSelectBlocks CertiFFI.Programs.Signer.Function.CTKernel.EC
noncomputable def pub : CT0Table.Public := ⟨0,Shared.layout.rodataBase + 72#64,bottom,top⟩
variable {i : Nat} {s t : State} {Q : State → Prop}
theorem ScanInv.cur (h : ScanInv i s) : CT0Table.Cursor pub i s := ⟨h.sp,h.ptr,h.count⟩

def GroupProof := ∀ {i : Nat} {s : State} {Q : State → Prop}, i < 15 → ScanInv i s →
  s.regs.gpr[0] = top - 120#64 → s.regs.gpr[1] = row i → s.regs.gpr[30] = pcAt base 22 →
  (∀ t, ScanInv i t → Q t) → groupMove env scope base leaf (pcAt base 22) Q s

theorem keepRead {p : VA} {n : Nat} {d : BitVec (n*8)}
    (h : ReadOK s (bytes s) p n d) (w : Walks (seeReset s) (seeReset t))
    (eq : ∀ q, Untagged q → bytes t q = bytes s q) : ReadOK t (bytes t) p n d := by
  refine ⟨?_,fun j hj => w.normal (h.normal j hj),h.low⟩
  intro j hj
  apply Eq.trans (eq _ ?_) (h.bytes j hj)
  have := h.low
  unfold Untagged
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem advance {j : Nat} (h : ScanInv i s) (c : CT0Table.Cursor pub j t)
    (out : t.regs.gpr[19] = bottom) (w : Walks (seeReset s) (seeReset t))
    (eq : ∀ q, Untagged q → bytes t q = bytes s q) : ScanInv j t := by
  obtain ⟨lo,rd⟩ := h.saved
  exact ⟨h.live.next w eq h.live.present,c.sp,out,c.row,c.counter,lo,keepRead rd w eq⟩


noncomputable def prepare := seq (CtTableSelectRecorded.pre1 env scope base)
  (seq (bl 67108800) (groupMove env scope base leaf (pcAt base 22)))

theorem prepareWP (child : GroupProof) (h : ScanInv i s) (hi : i < 15)
    (k : ∀ t, ScanInv i t → Q t) : prepare Q s := by
  refine ⟨s.regs.gpr,s.regs.SP_EL0,none,bytes s,⟨trivial⟩,⟨Walks.refl _,rfl,rfl,trivial,fun _ _=>rfl⟩,?_⟩
  intro t pc st
  have args := (CT0Table.setupSnap (c:=context 0) (j:=6) h.cur st).2.2 rfl
  simp only [block1State] at st
  have out : t.regs.gpr[19] = bottom := by
    rw [st.2.1,b1_g_21,b1_g_20,b1_g_19,b1_g_18,b1_g_17,b1_g_16]
    repeat rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact h.out
  have a := advance h args.toCursor out st.1 st.2.2.2.2
  intro u bp w
  have b : ScanInv i u := by
    refine advance a ⟨bp.sp.trans a.sp,?_,?_⟩ ?_ w
      (fun q _ => (IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset u q).trans (bp.frame q))
    all_goals rw [bp.gpr]; simp; first | exact a.ptr | exact a.count | exact a.out
  refine child hi b ?_ ?_ ?_ (fun _ h' => k _ h')
  · rw [bp.gpr]; simp; exact args.dst
  · rw [bp.gpr]; simp; exact args.src
  · rw [bp.gpr,pc.1]; simp; decide +kernel

theorem updated (h : ScanInv i s)
    (k : ∀ t, ScanInv (i+1) t → flagsMatch (some (CT0Table.cmp i)) t → Q t) :
    CtTableSelectRecorded.pre2 env scope base Q s := by
  refine ⟨s.regs.gpr,s.regs.SP_EL0,none,bytes s,⟨trivial⟩,⟨Walks.refl _,rfl,rfl,trivial, fun _ _=>rfl⟩,?_⟩
  intro t _ st
  obtain ⟨c,f⟩ := (CT0Table.updateSnap (c:=context 0) (j:=3) h.cur st).2 rfl
  simp only [block2State] at st
  have out : t.regs.gpr[19] = bottom := by
    rw [st.2.1,b2_g_25,b2_g_24,b2_g_23]
    repeat rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    exact h.out
  have a := advance h c out st.1 st.2.2.2.2
  exact k t a f

theorem oneScan (child : GroupProof) (h : ScanInv i s) (hi : i < 15)
    (k : ∀ t, ScanInv (i+1) t → Q t) :
    scan env scope base leaf (if i+1 < 15 then 15 else 26) Q s := by
  refine prepareWP (Q:=seq (CtTableSelectRecorded.pre2 env scope base) (test env base (if i+1 < 15 then 15 else 26)) Q) child h hi (fun _ h' => updated h' ?_)
  intro t a f
  refine ⟨CT0Table.cmp i,bytes t,⟨Walks.refl _,rfl,rfl,f,fun _ _ => rfl⟩,?_,?_⟩
  · have g : condHolds 1#4 (CT0Table.cmp i) = decide (i+1 < 15) := CT0Table.guard ⟨i,hi⟩
    rw [g]
    by_cases e : i+1 < 15 <;> simp only [e,decide_true,decide_false,↓reduceIte] <;> decide +kernel
  intro u _ post
  apply k
  exact advance a ⟨post.2.2.1.trans a.sp,by rw [post.2.1]; exact a.ptr,
    by rw [post.2.1]; exact a.count⟩ (by rw [post.2.1]; exact a.out) post.1 post.2.2.2.2

theorem scansFrom (child : GroupProof) (n : Nat) (h : ScanInv i s) (e : i+n = 14)
    (k : ∀ t, ScanInv 15 t → Q t) : scans env scope base leaf n Q s := by
  induction n generalizing i s with
  | zero =>
    have : i = 14 := by omega
    subst i
    exact oneScan (Q:=Q) (i:=14) child h (by decide) k
  | succ n ih =>
    rw [scans]
    have a := oneScan (Q:=scans env scope base leaf n Q) child h (by omega)
      (fun _ b => ih b (by omega))
    rw [ite_eq_left (by omega : i+1 < 15)] at a
    exact a
end CertiFFI.Programs.Signer.Function.Card.CTKernel.TableRecorded
end
