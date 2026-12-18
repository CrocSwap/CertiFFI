/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.UserView.Interface.Abi
public import CertiFFI.Card.Rules.Release.Export.CallRule
public import CertiFFI.Card.Rules.Release.Export.KitBranchStep
public import CertiFFI.Card.Rules.Release.Export.KitBranchFrame

/-!
# `Release.Export.CallBlEntry`: a `BL` cycle meets `callRule`'s `BlEntryW` (Cards 2 Plan 2)

`CallRule.callRule` asks its caller for `BlEntryW`: every BL-executing step from the call site `s`
(one reaching the target) enters the callee's contract, with `X30 = pc + 4`, `SP` aligned, the
reservation and the pre, and keeps `SP`. Here:
* `blEntryW_of` (generic in the step relation and the projection): `BlEntryW` from the link and SP
  facts of the target-reaching steps, plus `SP` alignment at the call site and the callee's
  reservation and pre at the entry (the callee-specific part, which the caller supplies);
* `bl_entry_K`: an `.instr` cycle from EL0 at a `BL imm26` word lands at `BL.target`, with
  `X30 = PC + 4`, `SP_EL0` kept and the card frame kept (`KitBranchStep.bl_gpr_K` and
  `KitBranchFrame.bl_userV1_K`, under their hypotheses);
* `blEntryW_cycle`: the two composed for the step `InstrCycle real inv` and any projection that
  reads `pc`, `X30` and `sp` from `_PC`, `gpr[30]` and `SP_EL0`.
-/

@[expose] public noncomputable section
open CertiFFI.Card.Rules.Release.Export.CallRule
open CertiFFI.Card.Rules.Release.Export.KitBranch
open CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Rules.Std.Cycle.Call
open CertiFFI.Card.Rules.Std.Cycle.Call.CallContractW
open CertiFFI.Card.Rules.Std.Cycle.Call.CallView
open CertiFFI.Card.Rules.Std.UserView
open CertiFFI.Card.Rules.Std.UserView.Abi
namespace CertiFFI.Card.Rules.Release.Export.CallBlEntry
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms IsaWitness.Forms.Impl
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Std.Cycle.Call IsaWitness.Std.UserView.Abi CertiFFI.Card.Rules.Release.Export.CallRule
set_option autoImplicit false

/-- **`BlEntryW` from the step facts** (generic): if every target-reaching step from `s` sets
`X30 = pc + 4` and keeps `SP`, `SP` is aligned at `s`, and the callee's reservation and pre hold at
every such entry, then `BlEntryW` holds at `s`. -/
theorem blEntryW_of {St σ : Type} {step : St → St → Prop} {proj : St → CallViewW}
    {Resv : CallViewW → Nat → Prop} {target : VA} {C : CallContractW σ} {g : σ} {s : St}
    (hlink : ∀ u, step s u → (proj u).pc = target →
      (proj u).gpr 30 = (proj s).pc + 4 ∧ (proj u).sp = (proj s).sp)
    (hal : SpAligned (proj s).toView)
    (hres : ∀ u, step s u → (proj u).pc = target → Resv (proj u) C.stack)
    (hpre : ∀ u, step s u → (proj u).pc = target → C.pre (proj u) g) :
    BlEntryW step proj Resv target C g s := by
  intro u hsu hpc
  obtain ⟨hlr, hsp⟩ := hlink u hsu hpc
  refine ⟨⟨hpc, hlr, ?_, hres u hsu hpc, hpre u hsu hpc⟩, hsp⟩
  unfold SpAligned at hal ⊢
  have : (proj u).toView.sp = (proj s).toView.sp := hsp
  rw [this]
  exact hal

/-- **A `BL` cycle lands at the callee entry** (`bl_gpr_K` + `bl_userV1_K`): the next PC is the
target, `X30 = PC + 4`, `SP_EL0` is kept, and so is the card frame. -/
theorem bl_entry_K {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
    [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Step.S3Undef.Facts]
    [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
    (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
        some W →
      ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv s c0 acc)
    (hcyc : InstrCycle real inv s t) (hs0 : s.regs.PSTATE.EL = 0#2)
    (w : BitVec 32)
    (hfw : ∀ w' sF, __FetchInstr s.regs._PC s = .ok (.__A64, w') sF → w' = w)
    (hcf : classifyForm w = some Impl.Forms.Branch.BL.form)
    (x : BitVec 26) (hx : Impl.Forms.Branch.BL.encode x = w)
    (hbti : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      ∀ s' : State, s'.regs = Register.SEE.set Impl.Forms.Branch.BL.form.seeIndex s0.regs →
        btiFault s' = false)
    (hlow : (Impl.Forms.Branch.BL.target x s.regs).toNat < 2 ^ 55)
    (hend : ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) →
        Agree [l] sMid.regs t.regs) :
    t.regs._PC = Impl.Forms.Branch.BL.target x s.regs ∧
      t.regs.gpr[30] = s.regs._PC + 4#64 ∧ t.regs.SP_EL0 = s.regs.SP_EL0 ∧
      UserKeptV1 s.regs t.regs := by
  obtain ⟨hpc, hg, -, -⟩ := CertiFFI.Card.Rules.Release.Export.KitBranch.bl_gpr_K I hI hCL hS4 hP hClean
    hDraws H hcyc hs0 w hfw hcf x hx hbti hlow hend
  have hk := CertiFFI.Card.Rules.Release.Export.KitBranch.bl_userV1_K I hI hCL hS4 hP hClean hDraws H hcyc
    hs0 w hfw hcf x hx hbti hend
  refine ⟨hpc, ?_, hk.1.1, hk⟩
  rw [hg]
  simp

/-- **A `BL` call site meets `BlEntryW`** for the step `InstrCycle real inv`: every cycle from
`s` lands at the target with `X30 = pc + 4` and `SP` kept (`bl_entry_K`); `SP` alignment at `s`
and the callee's reservation and pre at the entry are the caller's. -/
theorem blEntryW_cycle {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
    [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Step.S3Undef.Facts]
    [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    {σ : Type} {proj : State → CallViewW} {Resv : CallViewW → Nat → Prop}
    {C : CallContractW σ} {g : σ}
    (hppc : ∀ y, (proj y).pc = y.regs._PC) (hplr : ∀ y, (proj y).gpr 30 = y.regs.gpr[30])
    (hpsp : ∀ y, (proj y).sp = y.regs.SP_EL0)
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
    (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
        some W →
      ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv s c0 acc)
    (hs0 : s.regs.PSTATE.EL = 0#2)
    (w : BitVec 32)
    (hfw : ∀ w' sF, __FetchInstr s.regs._PC s = .ok (.__A64, w') sF → w' = w)
    (hcf : classifyForm w = some Impl.Forms.Branch.BL.form)
    (x : BitVec 26) (hx : Impl.Forms.Branch.BL.encode x = w)
    (hbti : ∀ s0 : State, (∃ sF drawn, ReachExec s sF s0 drawn w) →
      ∀ s' : State, s'.regs = Register.SEE.set Impl.Forms.Branch.BL.form.seeIndex s0.regs →
        btiFault s' = false)
    (hlow : (Impl.Forms.Branch.BL.target x s.regs).toNat < 2 ^ 55)
    (hend : ∀ t, InstrCycle real inv s t →
      ∀ (sX sExec sMid : State) (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ExecForm real inv w sX sExec d cs → (∃ sF drawn, ReachExec s sF sX drawn w) →
      (cs.prog real d.fields).run sExec = .ok () sMid →
      ∀ l : Loc, (∀ y ∈ InstrFrame.endFp, y.overlaps l = false) →
        Agree [l] sMid.regs t.regs)
    (hal : SpAligned (proj s).toView)
    (hres : ∀ u, InstrCycle real inv s u → Resv (proj u) C.stack)
    (hpre : ∀ u, InstrCycle real inv s u → C.pre (proj u) g) :
    BlEntryW (InstrCycle real inv) proj Resv (Impl.Forms.Branch.BL.target x s.regs) C g s :=
  blEntryW_of
    (fun u hsu _ => by
      obtain ⟨-, hlr, hsp, -⟩ := bl_entry_K I hI hCL hS4 hP hClean hDraws H hsu hs0 w hfw hcf x
        hx hbti hlow (hend u hsu)
      exact ⟨by rw [hplr, hlr, hppc]; rfl, by rw [hpsp, hpsp, hsp]⟩)
    hal (fun u hsu _ => hres u hsu) (fun u hsu _ => hpre u hsu)

end CertiFFI.Card.Rules.Release.Export.CallBlEntry
