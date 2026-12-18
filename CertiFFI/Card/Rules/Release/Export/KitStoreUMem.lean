/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitStoreU
public import CertiFFI.Card.Rules.Release.Export.KitMem
public import CertiFFI.Card.Execution.Release.Export.WriteEntry
public import IsaWitness.ModelIface.Arch.Export.WriteCallPlan

/-!
# `Release.Export.KitStoreUMem`: the planned store's memory effect (Doug D1999; kit L3)

`writeCall_post`: a store call under `WriteReady` (naturally aligned, GPR, non-ordered stores
only) succeeds and gives `KitMem.PlannedWritePost`: registers unchanged, and under the card's
antecedents (`ReadDescDisjoint`, `WriteNoAlias` A1-A3) every low EL0-readable byte outside the
footprint is unchanged and footprint byte `j` reads byte `j` of the stored value (little-endian).
`storeU_mem`: `KitStore.storeU_instr` with this post, from a per-state `WriteReady` obligation.

Scope (reviewer-3 C3): the exclusive monitor is the register `__ExclusiveMonitorSet`, kept with
every register; `ClearExclusiveByAddress` is a `Unit` stub in the model, so nothing here says a
store clears the monitor. Release, exclusive, unaligned and pair stores are out of scope.
-/

@[expose] public noncomputable section
open CertiFFI.Card.Execution.Std.Leak.TypedMem.Recovered
namespace CertiFFI.Card.Rules.Release.Export.KitStore
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
open IsaWitness.Forms.Impl CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.KitLoad
open CertiFFI.Card.Rules.Release.Export.KitMem
set_option autoImplicit false

/-- The store's address `X[Rn] + off` at registers `r`. -/
abbrev storeVA (Rn : BitVec 5) (off : BitVec 64) (r : Regs) : BitVec 64 :=
  IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn r + off

/-- `Rt = 31` (XZR) stores zeros (reviewer-3 S3). -/
theorem storeData_zr (dsz : Nat) (hd : dsz = 8 ∨ dsz = 16 ∨ dsz = 32 ∨ dsz = 64) (r : Regs) :
    IsaWitness.Forms.Impl.LdstKit.storeData dsz 31 r = 0 := by
  rcases hd with rfl | rfl | rfl | rfl <;> rfl


variable [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]

/-- **A planned store call's post.** -/
theorem writeCall_post {s : State} {va : BitVec 64} {acc : AccessDescriptor} {n : Nat}
    (hW : IsaWitness.Std.Leak.WriteReady s va acc n false false)
    (hgpr : acc.acctype = AccessType.AccessType_GPR)
    (hplain : (acc.acqsc || acc.acqpc || acc.relsc) = false) (hal : isAligned va n = true)
    (w : BitVec (n * 8)) :
    ∃ t, (Mem.Call.write va n acc w).run s = .ok () t ∧ PlannedWritePost s va n w t := by
  obtain ⟨C, plan, I, A, M, size, -, scope, planEq, planOk, little, -, -, hlow⟩ := hW
  obtain ⟨t, hrun, hregs, -⟩ :=
    writeCallPlan I A M size planEq planOk little hgpr hplain hal w
  refine ⟨t, hrun, hregs, fun _ hna => ?_⟩
  obtain ⟨hA1, hA2, hA3⟩ := hna
  have hcfg : ∀ i < n, cfgAt s (va + BitVec.ofNat 64 i) = some C := fun i hi => (scope i hi).cfg
  have len := IsaWitness.Std.Leak.PlanProof.write_length planEq
  have entry (p) (hp : p ∈ plan) : ∃ j < n, p = plan[j]! := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    exact ⟨j, by omega, by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl⟩
  have view (j : Nat) (hj : j < n) :=
    CertiFFI.Card.Execution.Std.Leak.TypedMem.Recovered.entryView planEq hcfg hj
  have away : ∀ p ∈ plan, ∀ (y : BitVec 64) (c' : Cfg) (ac : Access), cfgAt s y = some c' →
      ∀ d ∈ (translate c' (memOf s) ac y).reads, ∀ i < 8, p.1 ≠ d + i := by
    intro p hp y c' ac hc d hd i hi he
    obtain ⟨j, hj, rfl⟩ := entry p hp
    exact hA2 j hj _ (view j hj).1 y c' ac hc d hd ⟨by omega, by omega⟩
  obtain ⟨t', hrun', -, hback, hout⟩ :=
    writeCallView I A M size scope planEq planOk little hgpr hplain hal hlow away w
  rw [hrun] at hrun'
  cases hrun'
  refine ⟨fun x hx hnot => hout x hx (fun pa hpa => ⟨?_, ?_⟩),
    fun j hj => hback j hj (view j hj).1⟩
  · intro p hp he
    obtain ⟨j, hj, rfl⟩ := entry p hp
    exact hnot (hA1 x hx j hj pa (by rw [← he]; exact (view j hj).1) hpa)
  · intro u hu i hi
    obtain ⟨p, hp, hpu⟩ := List.mem_filterMap.mp hu
    obtain ⟨k, hk, rfl⟩ := entry p hp
    exact hA3 x pa hx hpa k hk C _ (hcfg k hk) u.addr ((view k hk).2.2 u hpu) i hi

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

/-- **L3 `storeU_mem`**: `storeU_instr` with the planned store's post (`writeCall_post`), from a
per-state `WriteReady` and natural alignment of the write (reviewer-3 W3/S4: the `.ok`
obligation is explicit at every reachable pre-execute state). -/
theorem storeU_mem
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
    (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
        some W →
      ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv s c0 acc)
    (hcyc : InstrCycle real inv s t)
    (w : BitVec 32)
    (hfw : ∀ w' sF, __FetchInstr s.regs._PC s = .ok (.__A64, w') sF → w' = w)
    {f : Form} (D : FormData f) (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm w = some f)
    (E : IsaWitness.Forms.Impl.BtiStep.ExecSpec D.Fields) (see : Int) (ks : List Nat)
    (hc : D.cases = IsaWitness.Forms.Impl.BtiStep.cases E see ks)
    (x : D.Fields) (hx : D.encode x = w)
    (dsz : Nat) (Rn Rt : BitVec 5) (off : BitVec 64)
    (hE : E.prog x = IsaWitness.Forms.Impl.LdstKit.storeUProg dsz Rn Rt off)
    (hRn : Rn.toNat ≠ 31)
    (hpure : (Undef.model ModelGen.AccessDescriptor).Pure)
    (hready : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      btiFault { s0 with regs := Register.SEE.set see s0.regs } = false ∧
      ∀ (st : State) (Dc : AccessDescriptor),
        st.regs = Register.SEE.set see s0.regs → st.mem = s0.mem →
        IsaWitness.Std.Leak.WriteReady st (storeVA Rn off st.regs)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false true Dc st.regs)
          (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) false false ∧
        isAligned (storeVA Rn off st.regs) (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) = true)
    (endFp : Footprint)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs) :
    ∃ (sExec st t1 sMid : State),
      (∃ sF drawn, ReachExec s sF sExec drawn w) ∧ projRegs sExec = projRegs s ∧
      st.regs = Register.SEE.set see sExec.regs ∧ st.mem = sExec.mem ∧
      PlannedWritePost st (storeVA Rn off st.regs) (IsaWitness.Forms.Impl.LdstKit.dbytes dsz)
        (Sail.BitVec.castWidth (IsaWitness.Forms.Impl.LdstKit.storeData dsz Rt st.regs)) t1 ∧
      sMid.mem = t1.mem ∧ sMid.regs = storeRegs t1.regs ∧
      EndOfInstructionPost sMid t ∧
      ∀ l : Loc, (∀ y ∈ endFp, y.overlaps l = false) → Agree [l] sMid.regs t.regs := by
  refine storeU_instr I hI hCL hS4 hP hClean hDraws H hcyc w hfw D hdata hcf E see ks hc x hx
    dsz Rn Rt off hE hRn hpure _ (fun s0 hr => ⟨(hready s0 hr).1, fun st Dc est mst => ?_⟩)
    endFp hend
  obtain ⟨hW, hal⟩ := (hready s0 hr).2 st Dc est mst
  obtain ⟨t', hrun, hpost⟩ := writeCall_post hW rfl rfl hal _
  refine ⟨t', ?_, hpost⟩
  rw [← est]
  exact hrun

end CertiFFI.Card.Rules.Release.Export.KitStore
