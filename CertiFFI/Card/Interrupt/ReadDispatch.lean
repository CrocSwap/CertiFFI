/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.ReadPrefix
import IsaWitness.ModelIface.Step.Export.ReadCrossBytes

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

open IsaWitness.ModelIface.Arch.ArchFacts
open IsaWitness.Std.Translate.Proof (Runs)
open IsaWitness.Std.Regime

variable {P : VA → Prop} {n al : Nat}
variable [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts] [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]

def ReadCases {α : Type} (stop : State → Prop) (m : SailM α) (s : State)
    (ok : α → State → Prop) : Prop :=
  Runs m s ok ∨ ∃ t, m s = .error (.User (.Error_ExceptionTaken ())) t ∧ stop t

def ReadPack (s : State) (v : VA) (i : Nat) {w : Nat} (x : BitVec w) : Prop :=
  ∀ j < i, ReadByte s (v + BitVec.ofNat 64 j) (x.extractLsb' (8*j) 8)

theorem CallFacts.bytePath (h : CallFacts P s c) (sp : SpanAt P v n al)
    (width : n = 4 ∨ n = 8 ∨ n = 16) (pair : Bool)
    (mis : IsAligned__1 v (if pair then ((readHalf n : Nat) : Int) else (n : Int)) = false)
    (crossing : ¬ inQuantity16 v n)
    (tc : Bool) (D : AccessDescriptor) (desc : acc = accGPR0 .MemOp_LOAD false false tc D s.regs) :
    ReadCases (ReadStop s c acc) (Mem_read__2 v n acc pair false) s
      (fun x u => ReadPack s v n x ∧ ReadPrefix s u) := by
  have lo := sp.lowBase (by omega)
  have sc : InScope s v acc c := by
    rw [desc]
    exact scope h.controls (h.cfg v lo) (h.walk v lo) .MemOp_LOAD tc D
  have gpr : acc.acctype = .AccessType_GPR := by rw [desc]; rfl
  have lr : DataLoadAcc acc := by rw [desc]; exact accGPR0_load false tc D s.regs
  have ord : (acc.acqsc || acc.acqpc || acc.relsc) = false := by rw [desc]; rfl
  have little : runVal (BigEndian acc.acctype) s = some false := by
    rw [gpr]
    unfold runVal
    rw [IsaWitness.ModelIface.Arch.ArchFacts.LoadStore.Pair.Facts.bigEndian_run
      (hMF := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch) s sc.execEL0 sc.aarch64 sc.noA32 sc.aa64el0,
      h.controls.little]
  let valid := fun (_ : Nat) (r : Regs) (m : Std.ExtHashMap Nat (BitVec 8)) =>
    ∀ u : State, u.regs = r → u.mem = m → ReadPrefix s u
  let byteAt := fun (i : Nat) (x : BitVec 8) => ReadByte s (v + BitVec.ofNat 64 i) x
  have init : valid 0 s.regs s.mem := fun _ r m => ReadPrefix.frame r m
  have lane (i : Nat) (hi : i < n) (flag : Bool) (t : State) (_ : t.regs = s.regs)
      (prior : valid i t.regs t.mem) :
      IsaWitness.Std.Translate.Proof.NormalOrTakenWith (ReadStop s c acc)
        (AArch64_MemSingle_read (v + BitVec.ofNat 64 i) 1 acc flag) t
        (fun x u => u.regs = s.regs ∧ valid (i + 1) u.regs u.mem ∧ byteAt i x) := by
    have one : SpanAt P (v + BitVec.ofNat 64 i) 1 1 := sp.narrow i (by omega) rfl (by omega)
    rcases h.byte one (prior t rfl rfl) tc D desc flag with ⟨x, u, ok, pre, bx⟩ | fault
    · exact .inl ⟨x, u, ok, pre.regs, fun _ r m => pre.trans (.frame r m), bx⟩
    · exact .inr fault
  unfold readHalf at mis
  have out := IsaWitness.ModelIface.Step.Export.ReadCrossBytes.memRead2_byteCross_indexed
    (terminal := fun _ => ReadStop s c acc) (n := n) sc lr h.controls.memory
    (fun t frame =>
      IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MemReadCross.Facts.unalignedFaultsL_run
        (hMF := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch) (u := t) sc lr ord h.controls.memory frame.1)
    (by omega) pair mis crossing (by rw [gpr]; rfl) valid init byteAt lane
  rcases out with ⟨x, u, ok, _, pre, bytes⟩ | ⟨u, err, _, _, stop, _⟩
  · exact .inl ⟨x, u, ok, bytes little, pre u rfl rfl⟩
  · exact .inr ⟨u, err, stop⟩

end CertiFFI.Card.Interrupt
end
