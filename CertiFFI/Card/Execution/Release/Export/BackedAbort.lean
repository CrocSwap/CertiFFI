/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.SingleAbortV3
public import IsaWitness.Cycle.Export.UserCallBacking

@[expose] public noncomputable section
open IsaWitness.Std
open IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Cycle.Proof.User.Translation (ReadDescDisjoint)
open IsaWitness.Release.Instruction.Atomic IsaWitness.Std.Release
namespace CertiFFI.Card.Execution.Std.Leak
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable [IsaWitness.ModelIface.Step.StepFacts]
  [asf : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [sl : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]
  [sp : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
  [db : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]



open IsaWitness.Cycle.Proof.User.Translation (data_backed_at_call)
variable [IsaWitness.ModelIface.Step.S3Straddle.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]

theorem single_abortCutsV3_backed {W : Footprint} {sX s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (entry : MemPremises sX) (back : DataMemoryBacked sX)
    (whole : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (quantity : inQuantity16 va n)
    (inv : ExecInvW W sX s) (host : c.regime = .Regime_EL20) (sep : ReadDescDisjoint s) :
    (∀ (v : BitVec (n * 8)) (z : State), StoreAcc acc →
      Mem_set__2 va n acc false false v s = .error (.User (.Error_ExceptionTaken ())) z →
      NoSveData s z ∧ MemFaultCutV3 s z [(true, va, n)] 0 [] ∧
        0 < (accBytes [(true, va, n)]).length) ∧
    (∀ z, DataLoadAcc acc → (acc.acqsc || acc.acqpc || acc.relsc) = false →
      Mem_read__2 va n acc false false s = .error (.User (.Error_ExceptionTaken ())) z →
      NoSveData s z ∧ MemFaultCutV3 s z [(false, va, n)] 0 [] ∧
        0 < (accBytes [(false, va, n)]).length) := by
  have memory := memPremises_of_execInvW' back inv entry
  have little := (data_backed_at_call back inv).littleEndian acc.acctype
  obtain ⟨write, read⟩ := single_abortCutsV3 scope memory whole width quantity little inv host sep
  constructor
  · intro v z st ab
    have nf : (accessOf acc (IsAligned__1 va n)).fetch = false := by
      rcases st.gpr with g | g <;> unfold accessOf <;> rw [g] <;> rfl
    refine write v z st ?_ ab
    intro a ha pa attrs ng gp ok
    obtain ⟨ram, bound, _⟩ := quantityBacked_of_execInvW' back inv scope.cfg nf width quantity
      a ha pa attrs ng gp ok
    exact ⟨ram, bound⟩
  · intro z load unordered ab
    have nf : (accessOf acc (IsAligned__1 va n)).fetch = false := by
      rcases load.data with g | g <;> unfold accessOf <;> rw [g] <;> rfl
    exact read z load unordered
      (quantityBacked_of_execInvW' back inv scope.cfg nf width quantity) ab

variable {H : Handler} {s f g t : State}
theorem CutCoupled.single_load_abort_backed {va : BitVec 64} {n : Nat} {a : AccessDescriptor}
    {op : State → Call (BitVec (n * 8))} {cont : BitVec (n * 8) → Prog} {Wf : WriteFnR} {v : BitVec
      (n * 8)}
    {W : Footprint} {sX : State} {c : Cfg}
    (hs : op s = .mem (.read va n a)) (hf : op f = .mem (.read va n a))
    (flat : H (op f) f = .ok v g)
    (scope : InScope s va a c)
    (noHalves : (a.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (dataAcc : DataLoadAcc a)
    (notOrdered : (a.acqsc || a.acqpc || a.relsc) = false)
    (quantity : inQuantity16 va n) (entry : MemPremises sX) (back : DataMemoryBacked sX)
    (inv : ExecInvW W sX s) (host : c.regime = .Regime_EL20) (sep : ReadDescDisjoint s)
    (ab : Mem_read__2 va n a false false s = .error (.User (.Error_ExceptionTaken ())) t) :
    CutCoupled H plainAccsR Wf (.call op cont) s f := by
  have nf : (accessOf a (IsAligned__1 va n)).fetch = false := by
    rcases dataAcc.data with kind | kind <;> unfold accessOf <;> rw [kind] <;> rfl
  exact CutCoupled.single_load_abort hs hf flat scope noHalves width dataAcc notOrdered
    quantity (memPremises_of_execInvW' back inv entry)
    ((data_backed_at_call back inv).littleEndian a.acctype)
    (quantityBacked_of_execInvW' back inv scope.cfg nf width quantity) inv host sep ab

theorem CutCoupled.store_aborts_backed {va : BitVec 64} {n : Nat} {a : AccessDescriptor}
    {w : BitVec (n * 8)} {op : State → Call Unit} {cont : Unit → Prog}
    {W : Footprint} {sX : State} {c : Cfg} (pair : Bool)
    (hs : op s = .mem (.writePO va n a pair false w))
    (hf : op f = .mem (.writePO va n a pair false w)) (flat : H (op f) f = .ok () g)
    (scope : InScope s va a c) (store : StoreAcc a) (entry : MemPremises sX) (back :
      DataMemoryBacked sX)
    (single : pair = false →
      (a.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false ∧
      (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16))
    (paired : pair = true → a.acctype = .AccessType_GPR ∧ (n = 8 ∨ n = 16))
    (quantity : inQuantity16 va n)
    (inv : ExecInvW W sX s) (host : c.regime = .Regime_EL20) (sep : ReadDescDisjoint s)
    (ab : Mem_set__2 va n a pair false w s = .error (.User (.Error_ExceptionTaken ())) t) :
    CutCoupled H plainAccsR plainWritesR (.call op cont) s f := by
  have nf : (accessOf a (if pair then isAligned va (n / 2) else IsAligned__1 va n)).fetch =
      false := by
    rcases store.gpr with kind | kind <;> unfold accessOf <;> rw [kind] <;> rfl
  have width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by
    cases pair
    · exact (single rfl).2
    · have := (paired rfl).2
      omega
  refine CutCoupled.store_aborts pair hs hf flat scope store
    (memPremises_of_execInvW' back inv entry) single paired quantity
    ((data_backed_at_call back inv).littleEndian a.acctype) ?_ inv host sep ab
  intro alt ha pa attrs ng gp ok
  obtain ⟨ram, bound, _⟩ := quantityBacked_of_execInvW' back inv scope.cfg nf width quantity
    alt ha pa attrs ng gp ok
  exact ⟨ram, bound⟩

end CertiFFI.Card.Execution.Std.Leak
