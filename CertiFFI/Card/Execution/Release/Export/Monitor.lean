/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.RegisterProjection
public import IsaWitness.Cycle.Export.S3CallSub
public import IsaWitness.Release.Export.UserReadAlignProjection
public import IsaWitness.Release.Export.ErrorCallScope
open IsaWitness.Release.Export.Faults (ErrorCallQ)
open IsaWitness.Release.Export.Proof.Effects (ErrorCalls TakenRegs)
@[expose] public noncomputable section
open IsaWitness.Cycle.Proof.User.Faults
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Exception.Iesb
open IsaWitness.Std.Mem.Store
open IsaWitness.Std.Mem.ExclusiveMonitor IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects
open IsaWitness.Release.Export.Faults IsaWitness.Release.Instruction.Syndrome
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
namespace CertiFFI.Card.Execution.Release.Export.Monitor
set_option autoImplicit false
private theorem monitorAlt
    [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
    [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    {sX t : State} {va : BitVec 64} {acc : Translate.Access} {c : Translate.Cfg}
    {alt : Translate.Alt}
    (hTI : TakenInv sX t) (hcfgX : Translate.cfgAt sX va = some c)
    (halt : alt ∈ (Translate.translate c (Translate.memOf t) acc va).alts) :
    TakenInv sX { t with mem := Translate.applyUpdate c.ee t.mem alt.update } := by
  cases hu : alt.update with
  | none =>
    exact takenInv_congr' (e := t) (by simp [Translate.applyUpdate]) rfl hTI
  | some upd =>
    exact takenInv_update_at' hTI hcfgX halt hu rfl (by simp)

private theorem monitorStart [IsaWitness.ModelIface.ModelFacts.ForArch]
    [RestoreCompose.Facts] [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    {W : Footprint} {sX u : State}
    (hWd : W.Pairwise Exception.Disj) (hMon : Loc.bBool .__ExclusiveMonitorSet ∈ W)
    (hI : ExecInvP W sX u) : ExecInvP W sX (monitorSetState u) := by
  let fp : Footprint := [Loc.bBool .__ExclusiveMonitorSet]
  let g : Regs → Regs := fun r => Register.__ExclusiveMonitorSet.set true r
  have hfr : Footprint.Frames fp g := by
    intro r
    change (Loc.bBool .__ExclusiveMonitorSet).copy r (Register.__ExclusiveMonitorSet.set true r) = r
    cases r with
    | mk =>
      simp [Loc.copy, Register.__ExclusiveMonitorSet, Regs.ref_Bool]
      ext k
      by_cases hk : k = .__ExclusiveMonitorSet
      · subst hk; simp [RegMap.set]
      · simp [RegMap.set, hk]
  have dis : ∀ k ∈ errorOrderUserLocs, ∀ l ∈ fp, LocAlg.overlap k l = false := by
    unfold fp errorOrderUserLocs; decide +kernel
  exact ⟨execInvW_setExclusiveMonitor' hWd hMon hI.1, fun k hk =>
    LocAlg.agreeAt_trans (hI.2 k hk)
      (LocAlg.agreeAt_symm (LocAlg.frames_unchanged hfr (dis k hk) u.regs))⟩

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [RestoreCompose.Facts] [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
  [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
  [IsaWitness.ModelIface.Step.S3DataAbort.Facts]
  [hCS : IsaWitness.ModelIface.Step.S3CallSub.Facts]
  [leaves : IsaWitness.Cycle.Proof.S3V2Top.Leaves]
    [hAS : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [hSP : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]

private theorem monitorSubset {ks : List CallKind} {W : Footprint} {r : State}
    (term : ∀ {α : Type}, Call α → Prop)
    (dis : W.Pairwise Exception.Disj) (back : DataMemoryBacked r) (mem : Mem.Store.MemPremises r)
    (sub : ∀ k ∈ ks, k ∈ [CallKind.setExclusive, .exclusivePass])
    (mon : CallKind.setExclusive ∈ ks → Loc.bBool .__ExclusiveMonitorSet ∈ W) :
    ErrorCalls @ErrorCallQ W ks r @term := by
  intro α a u hk hi hq
  have member := hk
  replace hk := sub _ hk
  cases a with
  | mem op =>
    cases op with
    | setExclusive va size =>
      have mon := mon member
      obtain ⟨_, n, c, rfl, bound, scope, memory, sec⟩ :=
        (leaves.memExclusiveArgs_gap va size dis back mem hi.1).1 mon hq.scope
      have start := monitorStart dis mon hi
      have cfg : Translate.cfgAt r va = some c := (start.1.1.1.2.2.2.2.1 va).symm.trans scope.cfg
      have res := hCS.setExclusive_step (Inv := ExecInvP W r) (Done := TakenRegs r)
        scope memory sec bound
        (fun z alt member hr hm ht =>
          ⟨execInvW_of_sameRegs_takenInv' start.1 hr
            (takenInv_congr' (e := { monitorSetState u with
              mem := Translate.applyUpdate c.ee (monitorSetState u).mem alt.update })
              hm ht (monitorAlt start.1.1.1.2.2.2.2.2 cfg member)), by rw [hr]; exact start.2⟩)
        (fun before hr _ _ => by
          obtain ⟨t, run, ep, proj⟩ := alignmentAbort_taken_with_terminal _ va rfl
            (abort_projection_terminal start.1.1.1
              (acc := monitorAccess .MemOp_LOAD (monitorSetState u)) rfl before hr)
          exact ⟨t, run, fun _ => ⟨ep, proj.trans (projRegs_of_execInvP start)⟩⟩)
      rcases res with ⟨v, t, run, inv⟩ | ⟨t, run, done⟩
      · change (Call.mem (.setExclusive va n)).run u = _ at run
        rw [run]
        exact ⟨fun _ => inv, fun _ => trivial⟩
      · change (Call.mem (.setExclusive va n)).run u = _ at run
        rw [run]
        constructor <;> intro _ <;> exact ⟨by simp [AllowedExc, IsExceptionTaken], done⟩
    | exclusivePass va size =>
      obtain ⟨n, c, rfl, bound, scope, memory, sec⟩ :=
        (leaves.memExclusiveArgs_gap va size dis back mem hi.1).2 hq.scope
      have start := hi
      have cfg : Translate.cfgAt r va = some c := (start.1.1.1.2.2.2.2.1 va).symm.trans scope.cfg
      have res := hCS.exclusivePass_step (Inv := ExecInvP W r) (Done := TakenRegs r)
        scope memory sec bound
        (fun z alt member hr hm ht =>
          ⟨execInvW_of_sameRegs_takenInv' start.1 hr
            (takenInv_congr' (e := { u with
              mem := Translate.applyUpdate c.ee u.mem alt.update })
              hm ht (monitorAlt start.1.1.1.2.2.2.2.2 cfg member)), by rw [hr]; exact start.2⟩)
        (fun before hr _ _ => by
          obtain ⟨t, run, ep, proj⟩ := alignmentAbort_taken_with_terminal _ va rfl
            (abort_projection_terminal start.1.1.1
              (acc := monitorAccess .MemOp_STORE u) rfl before hr)
          exact ⟨t, run, fun _ => ⟨ep, proj.trans (projRegs_of_execInvP start)⟩⟩)
        (fun z alt fault _ hr _ _ shape access => by
          obtain ⟨t, run, ep, proj⟩ := abort_projection_terminal start.1.1.1
            (acc := monitorAccess .MemOp_STORE u) rfl z hr va fault z shape access rfl
          exact ⟨t, run, fun _ => ⟨ep, proj.trans (projRegs_of_execInvP start)⟩⟩)
      rcases res with ⟨v, t, run, inv⟩ | ⟨t, run, done⟩
      · change (Call.mem (.exclusivePass va n)).run u = _ at run
        rw [run]
        exact ⟨fun _ => inv, fun _ => trivial⟩
      · change (Call.mem (.exclusivePass va n)).run u = _ at run
        rw [run]
        constructor <;> intro _ <;> exact ⟨by simp [AllowedExc, IsExceptionTaken], done⟩
    | _ => simp [Call.kind, Mem.Call.kind] at hk
  | sys op => cases op <;> simp [Call.kind] at hk
  | userSys op => cases op <;> simp [Call.kind] at hk
  | exc e => cases e <;> simp [Call.kind, Exc.kind] at hk
  | _ => simp [Call.kind] at hk

theorem monitorErrorCalls {W : Footprint} {r : State} (term : ∀ {α : Type}, Call α → Prop)
    (dis : W.Pairwise Exception.Disj) (back : DataMemoryBacked r) (mem : Mem.Store.MemPremises r)
    (mon : Loc.bBool .__ExclusiveMonitorSet ∈ W) :
    ErrorCalls @ErrorCallQ W [.setExclusive, .exclusivePass] r @term := by
  exact monitorSubset @term dis back mem (fun _ h => h) (fun _ => mon)

theorem passErrorCalls {W : Footprint} {r : State} (term : ∀ {α : Type}, Call α → Prop)
    (dis : W.Pairwise Exception.Disj) (back : DataMemoryBacked r) (mem : Mem.Store.MemPremises r) :
    ErrorCalls @ErrorCallQ W [.exclusivePass] r @term :=
  monitorSubset @term dis back mem (by simp) (by simp)

theorem monitorErrorCalls_of_census {f : Form} {w : FormWitness f} {r : State}
    (term : ∀ {α : Type}, Call α → Prop) (fp : CensusFpOK w)
    (back : DataMemoryBacked r) (mem : Mem.Store.MemPremises r)
    (set : CallKind.setExclusive ∈ w.effects.calls) :
    ErrorCalls @ErrorCallQ (censusWritesFp w) [.setExclusive, .exclusivePass] r @term :=
  monitorErrorCalls @term fp.2.2.2.1 back mem
    (List.mem_insert_of_mem (List.mem_append_right _ (monitor_mem_callWrites set)))

end CertiFFI.Card.Execution.Release.Export.Monitor
