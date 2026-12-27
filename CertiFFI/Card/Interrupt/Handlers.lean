/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.ReplayWrites
public import CertiFFI.Card.Interrupt.PairHandlers
public import CertiFFI.Card.Interrupt.ReferenceCalls
public import CertiFFI.Card.Interrupt.Fault
public import CertiFFI.Card.Interrupt.Crossing

/-! Site-independent memory replay. The reference and actual decoder
inputs are fixed before the two independent descriptor draws. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Machine OSWitness.Linux
open IsaWitness.Std (State Loc)
open IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl.Mem (accGPR0)
open IsaWitness.Release.Export.TwoRunCallNodes
open CertiFFI.Card.Rules.Release.Export
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
set_option autoImplicit false
set_option maxRecDepth 24000

variable {P : VA → Prop} {k l : LinuxK} {p : RunStep} {s m b r a : State}
  {c d : Cfg} {obs W : List Loc} {see : Int}

theorem DataStart.readResult {v : VA} {n al : Nat} {u t : State} {x y : BitVec (n * 8)}
    (h : DataStart P k p l s r a) (sp : SpanAt P v n al) (clean : Replay.CleanSpan p v n)
    (left : ReadPack r v n x) (right : ReadPack a v n y)
    (pr : ReadPrefix r u) (pa : ReadPrefix a t) :
    x = y ∧ PairMem P p.pre s u.mem t.mem := by
  constructor
  · apply IsaWitness.Release.Export.SvebM1b.eq_of_bytes
    intro j hj
    obtain ⟨q,px,bx⟩ := left j hj
    obtain ⟨z,py,by'⟩ := right j hj
    have eq := h.mem.clean h.left h.right h.start h.cr h.ca (sp.covers j hj)
      (sp.small hj) (clean j hj) px py
    exact Option.some.inj (bx.symm.trans (eq.trans by'))
  · refine (h.advance pr.walk pa.walk ?_ ?_).mem
    · rintro q ⟨w,lo,tr⟩ diff
      exact (diff (pr.unchanged q ⟨w,lo,(h.refWalk.translated_iff w q).mpr tr⟩).symm).elim
    · rintro q ⟨w,lo,tr⟩ diff
      exact (diff (pa.unchanged q ⟨w,lo,(h.actWalk.translated_iff w q).mpr tr⟩).symm).elim


theorem CallPair.unaligned (h : CallPair P k p l s m b c d)
    {v : VA} {n al : Nat} (sp : SpanAt P v n al) (clean : Replay.CleanSpan p v n)
    (call : AccessDescriptor → IsaWitness.Std.Mem.Call (BitVec (n * 8)))
    (node : ∀ {z cfg}, CallFacts P z cfg → ∀ tc D,
      let acc := accGPR0 .MemOp_LOAD false false tc D z.regs
      ReadOutcome z cfg acc v n (call acc))
    (tc : Bool) (dr da : AccessDescriptor) :
    Handler P p s m b obs see .MemOp_LOAD tc dr da call := by
  intro r a x u g inp rel run
  obtain ⟨data,left,right⟩ := h.atCall g inp rel
  have ref := node left tc dr
  have act := node right tc da
  dsimp only at ref act
  rw [g] at ref
  rw [inp.regs] at act
  rcases ref with ⟨val,last,ok,bytes,pr⟩ | ⟨_,bad,_⟩
  · rw [run] at ok
    cases ok
    rcases act with ⟨y,t,eq,other,pa⟩ | ⟨t,err,mid,flag,addr,prior,abort⟩
    · obtain ⟨rfl,mem⟩ := data.readResult sp clean bytes other pr pa
      exact .inl ⟨t,eq,rel.regs pr.regs pa.regs mem⟩
    · refine .inr ⟨_,t,err,liftFault inp ?_⟩
      intro final _
      refine ⟨rfl,mid,d,_,addr,flag,abort,.inr rfl,prior.regs,prior.walk,?_⟩
      rintro q ⟨w,lo,tr⟩ diff
      exact (diff (prior.unchanged q ⟨w,lo,(data.actWalk.translated_iff w q).mpr tr⟩).symm).elim
  · rw [run] at bad
    cases bad

variable [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
  [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts] [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]

theorem CallPair.calls (h : CallPair P k p l s m b c d) (see : Int) (op : MemOp) :
    Replay.GprCalls (Related obs replayWrites m.regs b.regs (PairMem P p.pre s)) (CallFault P s p.pre b)
      m.mem b.mem (Register.SEE.set see m.regs) (Register.SEE.set see b.regs)
      op (@Replay.Allowed P p op) := by
  constructor
  · intro x y rel
    have ag := rel.1.left (.bBool .SPESampleInFlight) (by decide +kernel)
    have eq := congrArg (fun r : Regs => r.bank_Bool .SPESampleInFlight)
      (ag _ (.head _))
    exact Eq.trans (show Register.SPESampleInFlight.get x.regs =
      Register.SPESampleInFlight.get m.regs from eq.symm) h.ref.controls.off.speIdle
  intro tc dr da α call allowed
  cases allowed with
  | @load v n size sp clean =>
    apply pairedRead
    · intro r a g i rel
      obtain ⟨data,left,right⟩ := h.atCall g i rel
      obtain ⟨pr,ramR⟩ := left.load size sp tc dr
      obtain ⟨pa,ramA⟩ := right.load size sp tc da
      rw [g] at pr ramR
      rw [i.regs] at pa ramA
      exact data.loadOk sp size clean pr pa
        (accGPR0_load false tc dr _) (accGPR0_load false tc da _)
        (accGPR0_unordered _ false tc dr _) (accGPR0_unordered _ false tc da _)
        ramR ramA
    · intro r last a t ca g i _ abort
      rw [sp.scalarAligned size] at abort
      exact liftFault i (Fault.first abort)
  | @store v n value size sp =>
    apply pairedWrite
    · intro r a g i rel
      obtain ⟨data,left,right⟩ := h.atCall g i rel
      obtain ⟨pr,ramR⟩ := left.store size sp tc dr
      obtain ⟨pa,ramA⟩ := right.store size sp tc da
      rw [g] at pr ramR
      rw [i.regs] at pa ramA
      exact data.storeOk sp size value pr pa
        (accGPR0_store false tc dr _) (accGPR0_store false tc da _)
        ramR ramA
    · intro r last a t ca g i _ abort
      rw [sp.scalarAligned size] at abort
      exact liftFault i (Fault.first abort)
  | load4 sp clean =>
    exact h.unaligned sp clean _ (fun f => f.single (.inl rfl) sp) tc dr da
  | load8 sp clean =>
    exact h.unaligned sp clean _ (fun f => f.single (.inr rfl) sp) tc dr da
  | @loadPairAny va _ sp clean =>
    by_cases eq : va.toNat % 8 = 0
    · exact h.loadPair (.inr rfl) ⟨sp.low,eq,sp.covers⟩ clean tc dr da
    · exact h.unaligned sp clean _ (fun f => f.misalignedPair sp eq) tc dr da
  | storePairW value sp => exact h.storePair (.inl rfl) (sp.pairW (by decide)) value tc dr da
  | storePairWAt value sp div => exact h.storePair (.inl rfl) (sp.pairW div) value tc dr da
  | loadPairW sp div clean => exact h.loadPair (.inl rfl) (sp.pairW div) clean tc dr da
  | loadPair sp clean => exact h.loadPair (.inr rfl) sp clean tc dr da
  | storePair value sp => exact h.storePair (.inr rfl) sp value tc dr da

end CertiFFI.Card.Interrupt
end
