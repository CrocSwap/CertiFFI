/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.ReplayWrites
public import CertiFFI.Card.Interrupt.ReadFlag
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

variable [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
  [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts] [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]


abbrev Handler (P : VA → Prop) (p : RunStep) (s m b : State) (obs : List Loc)
    (see : Int) (op : MemOp) (tc : Bool) (dr da : AccessDescriptor)
    {α : Type} (call : AccessDescriptor → IsaWitness.Std.Mem.Call α) : Prop :=
  Replay.PairedAt (Related obs replayWrites m.regs b.regs (PairMem P p.pre s))
    (Replay.TailStop (CallFault P s p.pre b)) (fun x => x = Register.SEE.set see m.regs)
    m.mem b.mem (Register.SEE.set see b.regs)
    (accGPR0 op false false tc dr (Register.SEE.set see m.regs))
    (accGPR0 op false false tc da (Register.SEE.set see b.regs)) call

theorem CallPair.loadPair (h : CallPair P k p l s m b c d) {v : VA} {n : Nat}
    (w : n = 8 ∨ n = 16) (sp : SpanAt P v n (readHalf n)) (clean : Replay.CleanSpan p v n)
    (tc : Bool) (dr da : AccessDescriptor) :
    Handler P p s m b obs see .MemOp_LOAD tc dr da
      (fun a => IsaWitness.Std.Mem.Call.readP v n a true) := by
  by_cases q : inQuantity16 v n
  · apply pairedReadP
    · intro r a g i rel
      obtain ⟨data,left,right⟩ := h.atCall g i rel
      obtain ⟨pr,ramR⟩ := left.loadPairIn w sp q tc dr
      obtain ⟨pa,ramA⟩ := right.loadPairIn w sp q tc da
      rw [g] at pr ramR
      rw [i.regs] at pa ramA
      exact data.loadPairOk w sp clean pr pa
        (accGPR0_load false tc dr _) (accGPR0_load false tc da _)
        (accGPR0_unordered _ false tc dr _) (accGPR0_unordered _ false tc da _)
        ramR ramA
    · intro r last a t ca g i _ abort
      rw [sp.pairAligned w] at abort
      exact liftFault i (Fault.first abort)
  · apply pairedReadX
    · intro r a g i rel
      obtain ⟨data,left,right⟩ := h.atCall g i rel
      obtain ⟨pr,ramR⟩ := left.loadPairCross w sp q tc dr
      obtain ⟨pa,ramA⟩ := right.loadPairCross w sp q tc da
      rw [g] at pr ramR
      rw [i.regs] at pa ramA
      exact data.loadCrossOk sp clean pr pa
        (accGPR0_load false tc dr _) (accGPR0_load false tc da _)
        ramR ramA
    · intro r last a t ca g i _ abort
      exact liftFault i (Fault.first abort)
    · intro r last a t cr ca low high actual ir ia g i rel pr pa _ _ a0 abort
      exact liftFault i ((h.atCall g i rel).1.readFault pa a0 abort)

theorem CallPair.storePair (h : CallPair P k p l s m b c d) {v : VA} {n : Nat}
    (w : n = 8 ∨ n = 16) (sp : SpanAt P v n (readHalf n)) (value : BitVec (n * 8))
    (tc : Bool) (dr da : AccessDescriptor) :
    Handler P p s m b obs see .MemOp_STORE tc dr da
      (fun a => IsaWitness.Std.Mem.Call.writeP v n a true value) := by
  by_cases q : inQuantity16 v n
  · apply pairedWriteP
    · intro r a g i rel
      obtain ⟨data,left,right⟩ := h.atCall g i rel
      obtain ⟨pr,ramR⟩ := left.storePairIn w sp q tc dr
      obtain ⟨pa,ramA⟩ := right.storePairIn w sp q tc da
      rw [g] at pr ramR
      rw [i.regs] at pa ramA
      exact data.storePairOk w sp value pr pa
        (accGPR0_store false tc dr _) (accGPR0_store false tc da _)
        ramR ramA
    · intro r last a t ca g i _ abort
      rw [sp.pairAligned w] at abort
      exact liftFault i (Fault.first abort)
  · apply pairedWriteX
    · intro r a g i rel
      obtain ⟨data,left,right⟩ := h.atCall g i rel
      obtain ⟨pr,ramR⟩ := left.storePairCross w sp q tc dr
      obtain ⟨pa,ramA⟩ := right.storePairCross w sp q tc da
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
