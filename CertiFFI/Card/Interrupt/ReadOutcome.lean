/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.ReadDispatch

open IsaWitness.Release.Export.Interrupt (abortedLate)
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.ModelIface.Step.Export.PairRetrySupply IsaWitness.ModelIface.Step.Export.ScalarLdpSupply
open IsaWitness.Release.Export.TwoRunCallNodes IsaWitness.Release.Export.TwoRunCallProfile
open CertiFFI.Card.Rules.Release.Export
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

variable {s t : State} {v : BitVec 64} {c : Cfg} {acc : AccessDescriptor}
open OSWitness.Machine
open IsaWitness.Forms.Impl.Mem (accGPR0)

variable {P : VA → Prop} {n al : Nat}

def ReadOutcome (s : State) (c : Cfg) (acc : AccessDescriptor) (v : VA) (n : Nat)
    (m : IsaWitness.Std.Mem.Call (BitVec (n * 8))) : Prop :=
  ReadCases (ReadStop s c acc) m.run s (fun x u => ReadPack s v n x ∧ ReadPrefix s u)

theorem ReadOutcome.late {m : IsaWitness.Std.Mem.Call (BitVec (n * 8))}
    (out : ReadOutcome s c acc v n m)
    (err : m.run s = .error (.User (.Error_ExceptionTaken ())) t) :
    t.regs.PSTATE.EL ≠ 0#2 := by
  rcases out with ⟨_,_,ok,_⟩ | ⟨_,run,_,_,_,_,abort⟩
  · rw [err] at ok; cases ok
  · rw [err] at run; cases run; exact abortedLate abort.2.2.2.2.2

theorem ReadOutcome.ofBytes {m : IsaWitness.Std.Mem.Call (BitVec (n * 8))} {pair : Bool}
    (run : m.run s = (Sail.BitVec.castWidth <$> Mem_read__2 v n acc pair false) s)
    (out : ReadCases (ReadStop s c acc) (Mem_read__2 v n acc pair false) s
      (fun x u => ReadPack s v n x ∧ ReadPrefix s u)) :
    ReadOutcome s c acc v n m := by
  rcases out with ⟨x,u,ok,p⟩ | ⟨u,err,p⟩
  · refine .inl ⟨x,u,?_,p⟩
    simp [run,Functor.map,EStateM.map,ok,Sail.BitVec.castWidth]
  · exact .inr ⟨u,by simp only [run,Functor.map,EStateM.map,err],p⟩

variable [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts] [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]

/-- A single load of 4 or 8 bytes at any alignment, also across a 16-byte quantity. -/
theorem CallFacts.single (h : CallFacts P s c) (w : n = 4 ∨ n = 8) (sp : SpanAt P v n al)
    (tc : Bool) (D : AccessDescriptor) :
    let a := accGPR0 .MemOp_LOAD false false tc D s.regs
    ReadOutcome s c a v n (IsaWitness.Std.Mem.Call.read v n a) := by
  by_cases q : inQuantity16 v n
  · obtain ⟨p,ram⟩ := h.loadInside w sp q tc D
    have lr := accGPR0_load false tc D s.regs
    rcases read_node p lr (accGPR0_unordered _ false tc D s.regs) ram with
      ⟨x,u,run,post⟩ | ⟨u,err,witness,proj⟩
    · have read := readPostAligned p.gpr post
      obtain ⟨walk,unchanged⟩ := readEffects h.tables p.scope.cfg rfl read
      obtain ⟨_,_,_,_,_,_,_,regs,_⟩ := id read
      refine .inl ⟨x,u,by rcases w with rfl | rfl <;> simpa [Sail.BitVec.castWidth] using run,?_,regs,walk,unchanged⟩
      exact fun _ hi => loadedByte sp h.tables (.ofFull p) lr read hi
    · exact .inr ⟨u,err,s,_,v,ReadPrefix.frame rfl rfl,p.scope,p.gpr,p.ready,p.frame,witness,proj⟩
  · have mis : isAligned v n = false := Bool.eq_false_iff.mpr fun a =>
      q (IsaWitness.Std.Mem.Store.inQuantity16_of_aligned (by omega) a)
    have bad := IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts.isAligned1_false
      (hMF := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch) v n (by omega) mis
    exact ReadOutcome.ofBytes (pair := false) (by rcases w with rfl | rfl <;> rfl)
      (h.bytePath sp (by omega) false bad q tc D rfl)

theorem CallFacts.misalignedPair (h : CallFacts P s c) (sp : SpanAt P v 16 al)
    (mis : v.toNat % 8 ≠ 0) (tc : Bool) (D : AccessDescriptor) :
    let a := accGPR0 .MemOp_LOAD false false tc D s.regs
    ReadOutcome s c a v 16 (IsaWitness.Std.Mem.Call.readP v 16 a true) := by
  have q : ¬ inQuantity16 v 16 := by
    intro inside
    have := inQuantity16_toNat inside (by decide) (by decide)
    omega
  have bad := IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts.isAligned1_false
    (hMF := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch) v 8 (by decide) (by simp [isAligned,mis])
  exact ReadOutcome.ofBytes (pair := true) rfl
    (h.bytePath sp (.inr (.inr rfl)) true bad q tc D rfl)

end CertiFFI.Card.Interrupt
end
