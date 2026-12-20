/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.DecodeLimits
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Alloc.Code
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.FreeObj.Words
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Defs

/-! Reads of all exported decoder programs visited on the two paths.
The TPIDR read has a separate proof and no FormData entry. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Forms
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

def decoderReads : List Loc :=
  LdstKit.ldstReads ++ [.nzcv] ++
  [.HCRX_EL2,.GCSCRE0_EL1,.GCSPR_EL0,.TCR_EL1,.TCR_EL2,.SPESampleEvents].map Loc.bBitVec_64

def readCheck (w : BitVec 32) : Bool :=
  match allForms.find? (matchesForm · w) with
  | none => false
  | some f =>
    match Export.data f with
    | none => decide (f = .mrs_aarch64_instrs_system_register_system)
    | some d => d.reads.all fun l => decide (l ∈ decoderReads)

theorem readCheck_sound {w : BitVec 32} {f : Form} {d : FormData f}
    (check : readCheck w = true) (hit : allForms.find? (matchesForm · w) = some f)
    (data : Export.data f = some d) : d.reads ⊆ decoderReads := by
  simp only [readCheck,hit,data,List.all_eq_true,decide_eq_true_eq] at check
  exact fun _ hl => check _ hl

def callerIndices := List.range 43 ++ List.range' 46 7

theorem readsCaller : callerIndices.all (fun i => readCheck (word i)) = true := by decide +kernel
theorem readsComparator : (List.range 35).all (fun i => readCheck (words i)) = true := by decide +kernel
theorem readsAlloc : (List.range 27).all (fun i => readCheck (Alloc.warmWord i)) = true := by decide +kernel
theorem readsFree : (List.range 30).all (fun i => readCheck (FreeObj.words i)) = true := by decide +kernel

def selectedReads (w : BitVec 32) : List Loc :=
  match allForms.find? (matchesForm · w) with
  | none => []
  | some f => match Export.data f with
    | none => []
    | some d => d.reads

/-- Three visited rows already require every location in the inventory. -/
theorem readsNecessary :
    ∀ l ∈ decoderReads, l ∈ selectedReads (word 29) ++ selectedReads (word 47) ++
      selectedReads (word 14) := by decide +kernel

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
