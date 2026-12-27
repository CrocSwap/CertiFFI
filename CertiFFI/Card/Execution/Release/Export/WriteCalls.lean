/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import IsaWitness.Cycle.Export.S3CallSub
public import IsaWitness.Release.Export.UserReadAlignProjection
public import IsaWitness.Release.Export.ErrorCallScope
public import IsaWitness.ModelIface.Step.Interface.S3MemSet
open IsaWitness.Release.Export.Faults (ErrorCallQ)
open IsaWitness.Release.Export.Proof.Effects (ErrorCalls TakenRegs)
@[expose] public noncomputable section
open IsaWitness.Cycle.Proof.User.Faults
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Exception.Iesb
open IsaWitness.Std.Mem.Store IsaWitness.Std.Mem.Store.Atomic
open IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects
open IsaWitness.Release.Export.Faults IsaWitness.Release.Instruction.Syndrome
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
namespace CertiFFI.Card.Execution.Release.Export.WriteCalls
set_option autoImplicit false

variable
    [IsaWitness.ModelIface.Step.S3WriteP.Facts]
    [IsaWitness.ModelIface.Step.S3Straddle.Facts]
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [hSPr : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [hFT : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [hSec : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [hMH : IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [hDA : IsaWitness.ModelIface.Step.S3DataAbort.Facts]
    [hMS : IsaWitness.ModelIface.Step.S3MemSet.Facts]
    [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
    [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]

theorem writeV2_projection {W : Footprint} {sX u : State} (hB : DataMemoryBacked sX)
    (hM : Mem.Store.MemPremises sX) (hi : ExecInvP W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {v : BitVec (n * 8)}
    (hq : WithWriteV2 @PartTakenQ Mem.security0 Mem.tmeFlag u (.mem (.write va n acc v))) :
    RunOK2 (ExecInvP W sX) (fun t => projRegs t = projRegs sX) (TakenRegs sX)
      (Mem_set va n acc v u) := by
  have hI := hi.1
  obtain ⟨hWd, hEl, hSs, hTy, hTx, hNf, hFf, hLs, hTa, hA32, hWr, _, _, hRcw, _, _⟩ := hq
  obtain ⟨hEl0, hNs, hTx0⟩ := accFixed_of_execInvW' hI hEl hSs hTx
  have hPlain : acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false :=
    ⟨hTx0, hNf, hFf, hLs, hTa, hA32⟩
  obtain ⟨c, hSc⟩ := inScope_of_execInvW' hB hI va acc hEl0 hNs hTy hPlain
  have hNotNV2 : (acc.acctype == AccessType.AccessType_NV2) = false := by
    rcases hTy with h | h <;> rw [h] <;> rfl
  have hNotFetch : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases hTy with h | h <;> rw [h] <;> rfl
  have hFetchFalse : ∀ al, (Translate.accessOf acc al).fetch = false := fun al => by
    unfold Translate.accessOf; rcases hTy with h | h <;> rw [h] <;> rfl
  let Inv (t : State) : Prop := t.regs = u.regs ∧ TakenInv sX t
  have hRes := hMS.memSet_normal_or_taken (Inv := Inv) (Done := fun t => CycleEpilogueReady t ∧
      projRegs t = projRegs u) v
    ⟨rfl, hI.1.1.2.2.2.2.2⟩
    (fun t1 t2 ⟨hr1, hti1⟩ hr12 hm12 ht12 =>
      ⟨hr12.symm.trans hr1, takenInv_congr' hm12.symm ht12.symm hti1⟩)
    (fun t ht => ht.1)
    hSc hTy hWr hRcw hLs hTx0 (memPremises_of_execInvW' hB hI hM) hI.1.1.2.1.1.2.1 hWd
    (bigEndian_false_of_execInvW' hB hI _ hNotNV2)
    (fun t addr k al ⟨hrt, hTIt⟩ hk hqk _ => by
      obtain ⟨c', hSc'⟩ := inScope_of_sameRegs_takenInv' hB hI hrt hTIt addr acc
        hEl0 hNs hTy hPlain
      have hcfgU : Translate.cfgAt u addr = some c' := hFT.cfgAt_some_of_regs hSc'.cfg hrt.symm
      have hcfgX : Translate.cfgAt sX addr = some c' := (hI.1.1.2.2.2.2.1 addr).symm.trans hcfgU
      refine ⟨c', hSc', fun alt halt => ⟨?_, fun pa attrs ng gp hok => ?_⟩⟩
      · refine ⟨hrt, ?_⟩
        cases hu : alt.update with
        | none =>
          exact takenInv_congr' (e := t) (by simp [Translate.applyUpdate]) rfl hTIt
        | some upd =>
          exact takenInv_update_at' hTIt hcfgX halt hu rfl (by simp)
      · obtain ⟨hmm, hlt, _⟩ := quantityBacked_of_sameRegs_takenInv' hB hI hrt hTIt hSc'.cfg
          (hFetchFalse al) hk hqk alt halt pa attrs ng gp hok
        refine ⟨hmm, hlt, page_of_quantity' hk hqk halt hok, fun m' hdiff hdom => ⟨hrt, ?_⟩⟩
        have hMid : TakenInv sX { t with mem := Translate.applyUpdate c'.ee t.mem alt.update } := by
          cases hu : alt.update with
          | none =>
            exact takenInv_congr' (e := t) (by simp [Translate.applyUpdate]) rfl hTIt
          | some upd =>
            exact takenInv_update_at' hTIt hcfgX halt hu rfl (by simp)
        obtain ⟨alt0, h0, ho0⟩ := (takenInv_translate' hTIt hcfgX _).2 alt halt pa attrs ng gp hok
        exact takenInv_page' hB hMid hcfgX (hFetchFalse al) hWr h0 ho0 rfl hdiff hdom)
    (fun addr fault before ⟨hrb, _⟩ hsh hdata =>
      abort_projection_terminal hI.1.1 hdata before hrb addr fault before hsh rfl rfl)
    (fun addr before ⟨hrb, _⟩ =>
      alignmentAbort_taken_with_terminal acc addr hLs
        (abort_projection_terminal hI.1.1 hNotFetch before hrb))
  rcases hRes with ⟨t, hok, hrt, hTIt⟩ | ⟨tE, herr, ep, proj⟩
  · rw [hok]
    exact ⟨execInvW_of_sameRegs_takenInv' hI hrt hTIt, by rw [hrt]; exact hi.2⟩
  · rw [herr]
    exact ⟨by simp [AllowedExc, IsExceptionTaken], fun _ =>
      ⟨ep, proj.trans (projRegs_of_execInvP hi)⟩⟩

theorem writeErrorCalls {W : Footprint} {r : State}
    (back : DataMemoryBacked r) (mem : MemPremises r) (term : ∀ {α : Type}, Call α → Prop) :
    ErrorCalls @ErrorCallQ W [.write] r @term := by
  intro α a u hk hi hq
  cases a with
  | mem op =>
    cases op with
    | write va n acc v =>
      have res := writeV2_projection (va := va) (v := v) (acc := acc) back mem hi hq.scope
      refine ⟨fun _ => res, fun _ => ?_⟩
      change RunOK2 _ _ _ (Mem_set va n acc v u)
      cases eq : Mem_set va n acc v u with
      | ok => trivial
      | error e t => rw [eq] at res; cases e <;> exact res
    | _ => simp [Call.kind, Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | exc e => cases e <;> simp [Call.kind, Exc.kind] at hk
  | _ => simp [Call.kind] at hk

end CertiFFI.Card.Execution.Release.Export.WriteCalls
