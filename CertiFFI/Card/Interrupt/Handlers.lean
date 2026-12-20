/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.ReplayWrites
public import CertiFFI.Card.Interrupt.Calls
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
attribute [local instance] SveV1Closed.step_StepFacts SveV1Closed.modelFacts_ForArch
set_option autoImplicit false
set_option maxRecDepth 24000

variable {P : VA → Prop} {k l : LinuxK} {p : RunStep} {s m b r a : State}
  {c d : Cfg} {obs W : List Loc} {see : Int}

structure CallPair (P : VA → Prop) (k : LinuxK) (p : RunStep) (l : LinuxK)
    (s m b : State) (c d : Cfg) : Prop where
  initial : DataStart P k p l s m b
  ref : CallFacts P m c
  act : CallFacts P b d

def CallFault (P : VA → Prop) (s ref b r last a : State) (e : exception) (t : State) : Prop :=
  (∃ i, a.regs = Register.SEE.set i b.regs) ∧ Fault P s ref r last a e t

theorem liftFault {last t : State} {e : exception}
    (i : Replay.Inputs m.mem b.mem (Register.SEE.set see b.regs) r a)
    (f : Replay.TailStop (Fault P s p.pre) r last a e t) :
    Replay.TailStop (CallFault P s p.pre b) r last a e t :=
  fun z eq => ⟨⟨see,i.regs⟩,f z eq⟩

private theorem cfgSee {u z : State} (g : z.regs = Register.SEE.set see u.regs) :
    ∀ v, cfgAt z v = cfgAt u v := fun v =>
  (IsaWitness.Std.Translate.Proof.cfgAt_regs_only
    (IsaWitness.Std.Kit.Closure.WKeep.W Register.SEE see u) z v g).trans
    (IsaWitness.Std.UserView.SeeScope.cfgAt_See u see v)

theorem CallPair.atCall (h : CallPair P k p l s m b c d)
    (g : r.regs = Register.SEE.set see m.regs)
    (i : Replay.Inputs m.mem b.mem (Register.SEE.set see b.regs) r a)
    (rel : Related obs W m.regs b.regs (PairMem P p.pre s) r a) :
    DataStart P k p l s r a ∧ CallFacts P r c ∧ CallFacts P a d :=
  ⟨⟨h.initial.start,h.initial.left,h.initial.right,h.initial.refTables,h.initial.actTables,
    fun v => (cfgSee g v).trans (h.initial.cr v),
    fun v => (cfgSee i.regs v).trans (h.initial.ca v),rel.2⟩,
    h.ref.atCall see g i.left,h.act.atCall see i.regs i.right⟩

theorem DataStart.storePairWOk {v : VA} {x y : ArmFull.AccessDescriptor}
    (h : DataStart P k p l s r a) (sp : SpanAt P v 8 8) (value : BitVec (8 * 8))
    (pr : Profile r v 8 x c) (pa : Profile a v 8 y d) (sr : StoreAcc x) (sa : StoreAcc y)
    (ramR : RamP r c x v 8) (ramA : RamP a d y v 8) :
    StorePairOk (PairMem P p.pre s) x y v 8 value r a := by
  refine ⟨c,d,pr,pa,.inl rfl,sr,sa,ramR,ramA,?_⟩
  intro fin finR act ref
  have al : isAligned v (8 / 2) = true := sp.half
  rw [al] at ref act
  exact (h.write sp (.ofFull pr) (.ofFull pa) sr sa ref act (fun _ _ => rfl)).mem

variable [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
  [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts] [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]

theorem CallPair.calls (h : CallPair P k p l s m b c d) (see : Int) (op : MemOp) :
    Replay.GprCalls (Related obs replayWrites m.regs b.regs (PairMem P p.pre s)) (CallFault P s p.pre b)
      m.mem b.mem (Register.SEE.set see m.regs) (Register.SEE.set see b.regs)
      op (@Replay.Allowed P p op) := by
  constructor
  · intro x y rel
    have ag := rel.1.left (.bBool .SPESampleInFlight) (by decide +kernel)
    have eq := congrArg (fun r : IsaWitness.Std.Regs => r.bank_Bool .SPESampleInFlight)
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
  | @storePairW v value sp =>
    apply pairedWriteP
    · intro r a g i rel
      obtain ⟨data,left,right⟩ := h.atCall g i rel
      obtain ⟨pr,ramR⟩ := left.storePairW sp tc dr
      obtain ⟨pa,ramA⟩ := right.storePairW sp tc da
      rw [g] at pr ramR
      rw [i.regs] at pa ramA
      exact data.storePairWOk sp value pr pa
        (accGPR0_store false tc dr _) (accGPR0_store false tc da _)
        ramR ramA
    · intro r last a t ca g i _ abort
      rw [sp.half] at abort
      exact liftFault i (Fault.first abort)
  | @loadPair v sp clean =>
    by_cases q : inQuantity16 v 16
    · apply pairedReadP
      · intro r a g i rel
        obtain ⟨data,left,right⟩ := h.atCall g i rel
        obtain ⟨pr,ramR⟩ := left.loadPairIn sp q tc dr
        obtain ⟨pa,ramA⟩ := right.loadPairIn sp q tc da
        rw [g] at pr ramR
        rw [i.regs] at pa ramA
        exact data.loadPairOk sp clean pr pa
          (accGPR0_load false tc dr _) (accGPR0_load false tc da _)
          (accGPR0_unordered _ false tc dr _) (accGPR0_unordered _ false tc da _)
          ramR ramA
      · intro r last a t ca g i _ abort
        rw [show isAligned v (16 / 2) = true from sp.alignedAt] at abort
        exact liftFault i (Fault.first abort)
    · apply pairedReadX
      · intro r a g i rel
        obtain ⟨data,left,right⟩ := h.atCall g i rel
        obtain ⟨pr,ramR⟩ := left.loadPairCross sp q tc dr
        obtain ⟨pa,ramA⟩ := right.loadPairCross sp q tc da
        rw [g] at pr ramR
        rw [i.regs] at pa ramA
        exact data.loadCrossOk sp clean pr pa
          (accGPR0_load false tc dr _) (accGPR0_load false tc da _)
          ramR ramA
      · intro r last a t ca g i _ abort
        exact liftFault i (Fault.first abort)
      · intro r last a t cr ca low high actual ir ia g i rel pr pa _ _ a0 abort
        exact liftFault i ((h.atCall g i rel).1.readFault pa a0 abort)
  | @storePair v value sp =>
    by_cases q : inQuantity16 v 16
    · apply pairedWriteP
      · intro r a g i rel
        obtain ⟨data,left,right⟩ := h.atCall g i rel
        obtain ⟨pr,ramR⟩ := left.storePairIn sp q tc dr
        obtain ⟨pa,ramA⟩ := right.storePairIn sp q tc da
        rw [g] at pr ramR
        rw [i.regs] at pa ramA
        exact data.storePairOk sp value pr pa
          (accGPR0_store false tc dr _) (accGPR0_store false tc da _)
          ramR ramA
      · intro r last a t ca g i _ abort
        rw [show isAligned v (16 / 2) = true from sp.alignedAt] at abort
        exact liftFault i (Fault.first abort)
    · apply pairedWriteX
      · intro r a g i rel
        obtain ⟨data,left,right⟩ := h.atCall g i rel
        obtain ⟨pr,ramR⟩ := left.storePairCross sp q tc dr
        obtain ⟨pa,ramA⟩ := right.storePairCross sp q tc da
        rw [g] at pr ramR
        rw [i.regs] at pa ramA
        exact data.storeCrossOk sp pr pa
          (accGPR0_store false tc dr _) (accGPR0_store false tc da _)
          ramR ramA
      · intro r last a t ca g i _ abort
        exact liftFault i (Fault.first abort)
      · intro r last a t cr ca low high actual ir ia g i rel pr pa lo _ act r0 r1 a0 abort
        exact liftFault i ((h.atCall g i rel).1.writeFault sp pr pa
          (accGPR0_store false tc dr _) (accGPR0_store false tc da _) r0 r1 a0
          (fun j hj => (act j hj).trans (lo j hj).symm) abort)

end CertiFFI.Card.Interrupt
end
