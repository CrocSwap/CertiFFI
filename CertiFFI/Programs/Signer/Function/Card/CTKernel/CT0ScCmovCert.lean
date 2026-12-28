/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Stp
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Destination
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScCmovCT1

/-! The two private writes of the scalar conditional move. -/
open IsaWitness.Release.TwoRun.StoreFrame (Destination)
open IsaWitness.Release.TwoRun.StpWord (Facts WriteEvents addr)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScCmov
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk.CT0Step (CT0FnCert)
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Std.Cycle (RunG)
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.StpWord
open CertiFFI.Card.Rules.Release.TwoRun.StoreFrame
open CT0KernelEnv CtScCmovBlocks CtScCmov
open IsaWitness.Forms.Impl.Forms.LoadStore
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Config

def privateEntry (E : Env) (base retPC : BitVec 64) (sec : Nat → Prop) (r0 : Regs) (a : State) :=
  Entry E base retPC sec r0 a ∧ Destination (fun p => ¬ sec p) (seeReset a) a.regs.gpr[0] 32

def extraStore (r0 : Regs) (sec : Nat → Prop) (k : Nat) (s : State) : Prop :=
  extra r0 sec k s ∧ (store k → Facts (fun p => ¬ sec p) (addr (storeFields k) s) s)

theorem rn {k : Nat} (h : store k) : (storeFields k).Rn.toNat ≠ 31 := by
  rcases h with rfl | rfl <;> decide +kernel

theorem storeAuthority {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base retPC : BitVec 64} (code : CodeAt E base) {r0 : Regs} {sec : Nat → Prop}
    {k : Nat} (hk : k < count) {s : State}
    (reach : reached (privateEntry E base retPC sec r0) k s) :
    CT0ScIsZero.AuthorityFor sec r0 mask (words k) (extraStore r0 sec k) s := by
  obtain ⟨a,⟨h,d⟩,run⟩ := reach
  obtain ⟨⟨⟨wc,walk,ex⟩,fr⟩,_⟩ := authority good det code hk (s := s) ⟨a,h,run⟩
  refine ⟨⟨wc,walk,ex,?_⟩,fr⟩
  intro hs
  obtain ⟨_,cur,_,st⟩ := prefixFacts good det code hk h.start h.dest h.src run
  obtain ⟨wr,al,_⟩ := st hs
  obtain ⟨_,_,_,b⟩ := cur.ready.start
  have dest := (CT0Destination.cmov good det code hs h.start h.dest h.src run d).1
  rw [CT0Stp.addrReset]
  refine ⟨IsaWitness.Release.Export.TwoRunLdpScope.ldpScope_of_ready fr b.H ex.2.2.2.1 _ ?_ wr.access.low,
    b.H.hdataBacked,dest,wr.access.low,wr.normal,al⟩
  exact beq_iff_eq.mp al

theorem decodeAll [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    (events : WriteEvents) (sec : Nat → Prop) (r0 : Regs) (k : Nat) (hk : k < count) :
    let D := kernelDLab mask sec (words k) r0 (extraStore r0 sec k)
    SPairM eraseValue D D (kernelELab mask sec (fun _ => True)) Eq
      (__DecodeExecute (real := Rat) .__A64 (words k) : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 (words k)) ∧
    ∀ s, D.sinv s → ∃ u, (__DecodeExecute (real := Rat) .__A64 (words k) : SailM Unit) s =
      .ok () u := by
  dsimp only
  by_cases h : store k
  · have enc : StpOffset.data.encode (storeFields k) = words k := by
      rcases h with rfl | rfl <;> decide +kernel
    rw [← enc]
    refine CT0Stp.pairedWord events _ ?_ ?_ (rn h) mask ?_ sec r0 _
      (fun _ e => e.1.2.1) (fun _ e => e.2 h)
    · rcases h with rfl | rfl <;> decide +kernel
    · rcases h with rfl | rfl <;> decide +kernel
    · rcases h with rfl | rfl <;> decide +revert +kernel
  have e : extraStore r0 sec k = extra r0 sec k := by funext s; simp [extraStore,h]
  rw [e]
  exact decodeNonStore sec r0 k hk h

open CertiFFI.Card.Rules.Release.TwoRun (ct0ClaimV_iff)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0T6 (ct0V_of_words)
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0AsmFrame
open CT0ScIsZero (extra_reg extra_fetch)
open IsaWitness.ModelIface.Step.TwoRun

def cmovCert [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    (events : WriteEvents) {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base retPC : BitVec 64} {retW : BitVec 32}
    (code : CodeAt E base) (back : E.code retPC retW) (sec : Nat → Prop) (r0 : Regs) :
    let P := privateEntry E base retPC sec r0
    CT0FnCert [listing] (kernelLLab mask sec (reached P 0))
      (kernelLLab mask sec (reached P count)) := by
  intro P
  let L := fun k => kernelLLab mask sec (reached P k)
  refine CT0FnCert.straightLeaf ct1_spec L count ?_
  intro k hk
  let D := kernelDLab mask sec (words k) r0 (extraStore r0 sec k)
  let B := kernelELab mask sec (fun _ => True)
  apply lockstepCert_of_ct0ClaimV_one (L := fun i => L (k + i))
  refine ct0ClaimV_iff.mpr ?_
  have dec := decodeAll events sec r0 k hk
  have hh := CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0T6.ct0V_of_words (real := Rat) (inv := fullInventory)
    (L := fun i => L (k + i)) (D := fun _ => D) (E := fun _ => B)
    (w := fun _ => words k) (N := 1)
    (fun _ _ => dec.1) (fun _ _ => dec.2)
    (by
      intro i hi s t h
      have : i = 0 := by omega
      subst i
      have a := storeAuthority good det code hk (s := s) (r0 := r0) (sec := sec) h.2.1
      have b := storeAuthority good det code hk (s := t) (r0 := r0) (sec := sec) h.2.2
      exact ⟨⟨⟨CT0ScIsZero.agreeReset (s := s) (t := t) h.1.regs, h.1.choice, h.1.occ, h.1.mem,
        trivial,trivial⟩,a.1,b.1⟩,a.2,b.2⟩)
    (fun _ _ _ _ h e => reached_up h e)
    (by
      intro i hi
      have : i = 0 := by omega
      subst i
      rintro s ⟨a,ha,r⟩
      exact progress good det code back k hk s ⟨a,ha.1.start,r⟩)
    (fun _ _ => rfl)
    (fun _ _ _ _ lo => lo)
    (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ h => h.1) (fun _ _ _ h => h.1)
    (by
      intro _ _ s t h o m e w
      have ax := extra_reg h.2.2.1 o m e w
      refine ⟨w,walkBaseM_obs o h.2.1,ax,?_⟩
      intro hs
      rw [CT0Stp.addrObs _ (rn hs) o]
      exact CT0Stp.reg (h.2.2.2 hs) o m w ax.2.2.2.1)
    (by
      intro _ _ s t _ _ _ h o c p r m w
      have ax := extra_fetch h.2.2.1 o c p r m w
      refine ⟨w,walkBaseM_obs o h.2.1,ax,?_⟩
      intro hs
      rw [CT0Stp.addrObs _ (rn hs) o]
      exact CT0Stp.fetch (h.2.2.2 hs) o c p m h.1 w ax.2.2.2.1)
    (fun _ _ _ _ h => kernelD_walk h)
    (fun _ _ => kernelPub_pc mask) (fun _ _ => kernelPub_ok mask) (fun _ _ => kernelPub_ok mask)
    (fun _ _ => kernelPub_ctl mask) (fun _ _ => kernelPub_bound mask) (fun _ _ => kernelPub_bound mask)
  exact hh.2

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScCmov
end
