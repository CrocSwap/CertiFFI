/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Comparator.Start

/-! The two numbers the comparator reads in its start state. Both are zero. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Inputs
open CertiFFI.Card.Interrupt.Entry
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Start
open OSWitness.Contract OSWitness.Linux OSWitness.Standard
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Runtime.Seal CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
open CertiFFI.Programs.Signer.Spec.Secp256k1 (Words)
open IsaWitness.Std.UserView.Abi (addr read64)
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open Sail ArmFull ArmFull.Functions
open IsaWitness.Forms.Impl
open IsaWitness.Release.Export.FormInventory (fullInventory)
open OSWitness.Machine
open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open IsaWitness.Release.Export.CodeFetchView (codeWord)
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open S3Rebuild IsaWitness.Release.Export.S3RebuildCfg.CfgCarry
open Forms.LogicalShift S3RebuildStart CycleKeepsUserOk
open IsaWitness.Release.Export.CodeFetchView (CodeAtPC)
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Runtime (LaunchRecord SignerFootprint)
open CertiFFI.Programs.Signer.Runtime.Seal CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open CertiFFI.Programs.Signer.Runtime.Seal.Evidence CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
open CertiFFI.Programs.Signer.Function.Card.LessThanBit (CardEntryU CardEntryS)
open CertiFFI.Card.Interrupt CertiFFI.Card.Walk
open OSWitness.Standard OSWitness.Linux OSWitness.Contract
open IsaWitness.Chip
open IsaWitness.Std (State)
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 40000
/-- The number zero, in four words. -/
def zeroWords : Words := ⟨0,0,0,0⟩
theorem zeros : ∀ i : Fin 4, ∀ j : Fin 8,
    (let v := addr (addr comparatorArg0 (8 + 8 * i.val)) j.val; (pageClass (page v)).isSome = true ∧ virtualByte v = 0) ∧
    (let v := addr (addr comparatorArg1 (8 + 8 * i.val)) j.val; (pageClass (page v)).isSome = true ∧ virtualByte v = 0) := by
  decide +kernel
theorem word {p : VA} (h : p = comparatorArg0 ∨ p = comparatorArg1) (i : Nat) (hi : i < 4) :
    read64 (CertiFFI.Card.OS.Standard.abiView (userSide sC)) (addr p (8 + 8 * i)) = some 0 := by
  have := IsaWitness.Release.Export.SvebAbiView.read64_of_bytes (0 : BitVec 64) (CertiFFI.Card.OS.Standard.abiView (userSide sC)) 0 (addr p (8 + 8 * i))
    (fun j hj => by
      rw [Nat.zero_add]
      have z : userMem sC (addr (addr p (8 + 8 * i)) j) = some 0 := by
        rcases h with rfl | rfl
        · exact (kept (objFar ⟨i,hi⟩ ⟨j,hj⟩).1).trans ((compMem (zeros ⟨i,hi⟩ ⟨j,hj⟩).1.1).trans
            (congrArg some (zeros ⟨i,hi⟩ ⟨j,hj⟩).1.2))
        · exact (kept (objFar ⟨i,hi⟩ ⟨j,hj⟩).2).trans ((compMem (zeros ⟨i,hi⟩ ⟨j,hj⟩).2.1).trans
            (congrArg some (zeros ⟨i,hi⟩ ⟨j,hj⟩).2.2))
      refine Eq.trans z ?_
      simp)
  simpa using this
theorem same {w : UInt64} {o : Option (BitVec 64)} (a : o = some w.toBitVec) (b : o = some 0) : w = 0 :=
  UInt64.toBitVec_inj.mp (Option.some.inj (a.symm.trans b))
/-- The words of the entry contract are those in memory, and they are all zero. -/
theorem inputs {e : LArgs} (x : XL record e kernel sC) (pa : e.pa = comparatorArg0) (pb : e.pb = comparatorArg1) :
    e.a = zeroWords ∧ e.b = zeroWords := by
  have a := fun i (hi : i < 4) => x.entry.objA i hi
  have b := fun i (hi : i < 4) => x.entry.objB i hi
  have a0 := same (a 0 (by decide)) (word (.inl pa) 0 (by decide))
  have a1 := same (a 1 (by decide)) (word (.inl pa) 1 (by decide))
  have a2 := same (a 2 (by decide)) (word (.inl pa) 2 (by decide))
  have a3 := same (a 3 (by decide)) (word (.inl pa) 3 (by decide))
  have b0 := same (b 0 (by decide)) (word (.inr pb) 0 (by decide))
  have b1 := same (b 1 (by decide)) (word (.inr pb) 1 (by decide))
  have b2 := same (b 2 (by decide)) (word (.inr pb) 2 (by decide))
  have b3 := same (b 3 (by decide)) (word (.inr pb) 3 (by decide))
  obtain ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,_,_,_⟩ := e
  simp only at a0 a1 a2 a3 b0 b1 b2 b3
  subst a0 a1 a2 a3 b0 b1 b2 b3
  exact ⟨rfl,rfl⟩
theorem result : (zeroWords.lessThanBit zeroWords).toBitVec = 0 := by decide +kernel
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Inputs
