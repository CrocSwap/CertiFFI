/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.WriteExec
public import IsaWitness.ModelIface.Step.Export.UserWriteAggregateV2

@[expose] public noncomputable section
open IsaWitness.Std
open IsaWitness.Std.Leak
open IsaWitness.Std.Leak.TypedMem
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace CertiFFI.Card.Execution.Std.Leak.TypedMem
set_option autoImplicit false
variable [IsaWitness.ModelIface.Step.StepFacts]


open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Release.Instruction.Syndrome
variable [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [IsaWitness.ModelIface.Step.S3DcKit.Facts]
  [IsaWitness.ModelIface.Step.S3Straddle.Facts]
  [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [IsaWitness.ModelIface.Step.S3WriteP.Facts]
  [IsaWitness.ModelIface.Step.S3DataAbort.Facts]
  [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
  [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]

namespace Recovered
variable {W : Footprint} {sX : State} {acc : AccessDescriptor}
    (ram : DataMemoryBacked sX) (mem : MemPremises sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (wb : WBMap sX) (hel : acc.el = EL0) (rel : Rel2.isReleaseAccType acc)
include ram mem host wb hel rel

/-- Successful low-first aggregate write, including both halves and the byte loop. -/
theorem write2_bytes (data : DataStoreAcc acc) (va : BitVec 64) (size : Nat) (ispair : Bool)
    (v : BitVec (size * 8))
    (hsz : SizeOK size) (hp : ispair = true → size = 8 ∨ size = 16)
    (ho : (acc.acqsc || acc.acqpc || acc.relsc) = true → isAligned va size = true) :
    Bytes W sX (VaRange true va size) (Mem_set__2 va size acc ispair false v) := by
  refine ReadContract.write2_bytes readFacts ram mem hel rel
    ⟨data.data,data.write,data.read,data.plain⟩ ?_ va size ispair v hsz hp ho
  intro q n al pair w width pairSize hq ord s u t inv hr
  cases u
  have ac : Access q n acc true := Access.of_quantity hel rel data.write width hq
  obtain ⟨pref,tr⟩ := single_write_actualV3 ac ram mem host wb inv hr
  refine ⟨(writeExec ac ram mem inv data pairSize hq ord hr).1,pref,fun b => ?_⟩
  have same := (Access.single_noSve (v := w) (aligned := al) (pair := pair)
    ac ram mem host wb inv hr).2.2
  rw [← same,runBytesV3,tr,traceBytes_one]

theorem memStore_bytes {s t : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {pair hi :
  Bool}
    {w : BitVec (n * 8)} (hW : WriteReady s va acc n pair hi)
    (hrun : (Mem.Call.writePO va n acc pair hi w).run s = .ok () t ∨
      (hi = false ∧ (Mem.Call.writeP va n acc pair w).run s = .ok () t) ∨
      (pair = false ∧ hi = false ∧ (Mem.Call.write va n acc w).run s = .ok () t))
    (inv : ExecInvW W sX s) :
    ExecInvW W sX t ∧ EventsPrefix s t ∧ ∀ b, b ∈ runBytes s t ↔ b ∈ accBytes [(true, va, n)] := by
  obtain ⟨_, _, I, data, _, width, hp, _, _, _, _, ho, _⟩ := hW
  have rel : Rel2.isReleaseAccType acc := ⟨data.data, I.nonsecure, I.plain⟩
  have finish (u : BitVec (n * 8)) (ok : Mem_set__2 va n acc pair false u s = .ok () t) :
      ExecInvW W sX t ∧ EventsPrefix s t ∧ ∀ b, b ∈ runBytes s t ↔ b ∈ accBytes [(true, va, n)] :=
        by
    obtain ⟨post, p, e⟩ := write2_bytes ram mem host wb I.el0 rel
      ⟨data.data,data.write,data.read,data.plain⟩ va n pair u
      width (fun h => (hp h).1) ho s () t inv ok
    exact ⟨post, p, fun b => (e b).trans (accBytes_one true va n b).symm⟩
  rcases hrun with ok | ⟨rfl, ok⟩ | ⟨rfl, rfl, ok⟩
  · simp only [Mem.Call.run] at ok
    cases pair
    · rw [nonpair_order] at ok
      exact finish w ok
    · rw [(hp rfl).2] at ok
      exact finish w ok
  · simp only [Mem.Call.run, Mem_set__1] at ok
    exact finish _ ok
  · simp only [Mem.Call.run, Mem_set] at ok
    exact finish _ ok

end Recovered
end CertiFFI.Card.Execution.Std.Leak.TypedMem
