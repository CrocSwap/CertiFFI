/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Frame
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Empty
public import IsaWitness.ModelIface.Step.Export.SveV1.P.StoreIdle
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Cycle
public import CertiFFI.Card.Execution.Release.Export.SveCycleTrace
public import IsaWitness.Release.Export.SveV1.V.Retire
public import IsaWitness.Release.Export.SveV1.V.Fetch
import IsaWitness.ModelIface.Step.Export.S3DcKit
public import CertiFFI.Card.Rules.Release.Export.SveV1.L.Exit
import IsaWitness.ModelIface.Arch.Export.UserIrqEvents
public import IsaWitness.Release.Export.SveV1.L.Entry
public import CertiFFI.Card.Execution.Release.Export.SveRegisterCuts
public import IsaWitness.Release.Export.UserSveFetch
public import IsaWitness.ModelIface.Step.Export.SveV1.L
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Arch.Export.NoUserFrames
import IsaWitness.ModelIface.Arch.Export.Pmu
import IsaWitness.ModelIface.Arch.Export.S3Interrupt
import IsaWitness.ModelIface.Arch.Export.S6
import IsaWitness.ModelIface.Arch.Export.SpePre
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Step.Export.S3Straddle
import IsaWitness.ModelIface.Step.Export.S3SyncEnd
import IsaWitness.ModelIface.Step.Export.HalfA4
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.ModelIface.Step.Export.S3ExecChain
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S3Fetch
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

@[expose] public noncomputable section
open IsaWitness.Std
open IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception Leak IsaWitness.Chip IsaWitness.Chip.GB10
attribute [local instance] stepSupplier
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

open Leak.TypedMem IsaWitness.Std.SimdLength
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
open IsaWitness.Std.Translate Exception.SvcDecode Bytes IsaWitness.Std.Mem
variable {real : Type} [SailReal real] {x s z t : State} {w : BitVec 32}

private theorem firstMaskBI {p : Nat} (m : BitVec p) (start n : Nat) :
    let active := fun i : Nat => Mask.active m 8 i
    let ids := (List.range' start n).filter active
    (∀ i, start ≤ i → i < start + n → active i = false) ∨
    ∃ i tail, ids = i :: tail ∧ start ≤ i ∧ i < start + n ∧ active i = true ∧
      ∀ j, start ≤ j → j < i → active j = false := by
  intro active
  induction n generalizing start with
  | zero => exact .inl (by intros; omega)
  | succ n ih =>
    dsimp only
    rw [List.range', List.filter_cons]
    cases h : active start
    · rw [ite_eq_right (by decide)]
      rcases ih (start+1) with all | ⟨i, tail, eq, lo, hi, on, prev⟩
      · left
        intro j low high
        by_cases e : j = start
        · exact e.symm ▸ h
        · exact all _ (by omega) (by omega)
      · refine .inr ⟨i, tail, eq, by omega, by omega, on, ?_⟩
        intro j low high
        by_cases e : j = start
        · exact e.symm ▸ h
        · exact prev _ (by omega) high
    · rw [ite_eq_left rfl]
      exact .inr ⟨start, _, rfl, Nat.le_refl _, by omega, h, by intros; omega⟩

theorem loadFirstBI {a : Ld1bBi.Fields} (path : LoadPatternBI x z a)
    (active : pValue (Ld1bBi.pg a)
      (Sail.Int.toNatChecked (Int.ediv (lengthAt x.regs).toNat 8)) x.regs ≠ 0) :
    let n := Sail.Int.toNatChecked (Int.ediv (lengthAt x.regs).toNat 8)
    let m := pValue (Ld1bBi.pg a) n x.regs
    let addr := Ld1bBi.address a.imm4.toInt n (base a.rn x.regs)
    ∃ v seed i tail b next u,
      let desc := accSVEV2 .MemOp_LOAD false true (a.rn.toNat != 31) seed v.regs
      GateFrame {x with regs := Register.SEE.set DeltaKey.ld1bBi.desc.see x.regs} v ∧
      ((List.range' 0 n).filter fun j : Nat => Mask.active m 8 j) = i :: tail ∧
      i < n ∧ Mask.active m 8 i = true ∧ (∀ j : Nat, j < i → Mask.active m 8 j = false) ∧
      Mem_read (addr i) 1 desc v = .ok b next ∧
      Completed (fun j => Mem_read (addr j) 1 desc) tail next u ∧ z.events = u.events := by
  intro n m addr
  obtain ⟨_, v, seed, _, _, frame, _, u, _, _, done, log, _⟩ := path
  rcases firstMaskBI m 0 n with all | ⟨i, tail, eq, _, hi, on, prev⟩
  · exfalso
    apply active
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [← loadMaskBit _ hj]
    have off : Mask.active m 8 j = false := all j (Nat.zero_le _) (by rw [Nat.zero_add]; exact hj)
    change Mask.active m 8 j = _
    rw [off]
    simp
  · rw [eq] at done
    cases done with
    | cons step rest =>
      exact ⟨v, seed, i, tail, _, _, u, frame, eq, by simpa using hi, on,
        fun j hj => prev _ (Nat.zero_le _) hj, step, rest, log⟩

end CertiFFI.Card.Rules.Std.SveV1
