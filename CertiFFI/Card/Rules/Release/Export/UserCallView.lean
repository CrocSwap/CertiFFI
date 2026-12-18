/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.UserView.Interface.Abi
public import CertiFFI.Card.Rules.Release.Export.CallBlEntry
public import CertiFFI.Card.Rules.UserView.Export.Abi

/-!
# `Release.Export.UserCallView`: the EL0 call view of a machine state (Cards 2 Plan 2)

The projection `userCallView : State → CallViewW` the card's `callRule` instance reads, field by
field from the definitions the user frame already uses (`projRegs` / `UserKeptV1` /
`Translate.View`), at EL0:
* `pc` = `_PC`, `sp` = `SP_EL0`, `gpr i` = `X i`, `vlow i` = the low 128 bits of `Z i`;
* `fpcr`, `dit`, `ssbs`, `tpidr` = `FPCR`, `PSTATE.DIT`, `PSTATE.SSBS`, `TPIDR_EL0`;
* `mem` = `el0ReadByte?` (`projMem`), and `readable` / `exec` / `writable` = an EL0 data read /
  instruction fetch / aligned data write of the byte translates (`el0ReadPA?`, `el0FetchPA?`,
  `el0Write?`).

An EL0 call view: valid at EL0 instruction boundaries (every endpoint of an `.instr`
`InstrCycle`); a consumer projecting at an exception return must use `projRegs` (ELR form).
`readable` / `exec` / `writable` are permission (the translation succeeds), not backing: a callee
precondition that reasons about a buffer's bytes must state `mem va = some _` (or come with
`DataMemoryBacked`), not only `readable` (reviewer-3).

Laws: `pc_eq`, `lr_eq`, `sp_eq` (by definition), so `CallBlEntry.blEntryW_cycle` applies
(`blEntryW_user`); `preserved_of_userKeptV1`: a card frame (`UserKeptV1`) with X19-X29 kept gives
the AAPCS64 `Preserved` of the two views.
-/

@[expose] public noncomputable section
open CertiFFI.Card.Rules.Release.Export.CallBlEntry
open CertiFFI.Card.Rules.Release.Export.CallRule
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Rules.Std.Cycle.Call
open CertiFFI.Card.Rules.Std.Cycle.Call.CallContractW
open CertiFFI.Card.Rules.Std.Cycle.Call.CallView
open CertiFFI.Card.Rules.Std.Cycle.Call.CallViewW
open CertiFFI.Card.Rules.Std.UserView
open CertiFFI.Card.Rules.Std.UserView.Abi
namespace CertiFFI.Card.Rules.Release.Export.UserCallView
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms IsaWitness.Forms.Impl
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Std.Cycle.Call IsaWitness.Std.UserView.Abi CertiFFI.Card.Rules.Release.Export.CallRule
set_option autoImplicit false

/-- **The EL0 call view of a state.** -/
def userCallView (y : State) : CallViewW :=
  { pc := y.regs._PC
    sp := y.regs.SP_EL0
    gpr := fun i => y.regs.gpr[i]
    vlow := fun i => (y.regs._Z[i]).extractLsb' 0 128
    fpcr := y.regs.FPCR
    dit := y.regs.PSTATE.DIT
    ssbs := y.regs.PSTATE.SSBS
    mem := el0ReadByte? y
    readable := fun va => (el0ReadPA? y va).isSome
    exec := fun va => (el0FetchPA? y va).isSome
    tpidr := y.regs.bank_BitVec_64 .TPIDR_EL0
    writable := fun va => (el0Write? y va).isSome }

theorem pc_eq (y : State) : (userCallView y).pc = y.regs._PC := rfl
theorem lr_eq (y : State) : (userCallView y).gpr 30 = y.regs.gpr[30] := rfl
theorem sp_eq (y : State) : (userCallView y).sp = y.regs.SP_EL0 := rfl
theorem mem_eq (y : State) : (userCallView y).mem = projMem y := rfl

/-- **The card frame gives `Preserved`**: `UserKeptV1` (SP, `Z` low halves, FPCR, DIT, SSBS) with
X19-X29 kept. -/
theorem preserved_of_userKeptV1 {A B : State} (hk : UserKeptV1 A.regs B.regs)
    (hg : ∀ i : Fin 31, 19 ≤ i.val → i.val ≤ 29 → B.regs.gpr[i] = A.regs.gpr[i]) :
    Preserved (userCallView A).toView (userCallView B).toView := by
  refine ⟨fun i h1 h2 => hg i h1 h2, hk.1.1, fun i _ _ => ?_, hk.2.1, hk.2.2.1, hk.2.2.2.1⟩
  show ((B.regs._Z[i]).extractLsb' 0 128).extractLsb' 0 64 =
    ((A.regs._Z[i]).extractLsb' 0 128).extractLsb' 0 64
  rw [hk.1.2.2.2.2.2.2 i]

/-- The card frame keeps `TPIDR_EL0`. -/
theorem tpidr_of_userKeptV1 {A B : State} (hk : UserKeptV1 A.regs B.regs) :
    (userCallView B).tpidr = (userCallView A).tpidr := hk.2.2.2.2.1

/-- **A `BL` call site meets `BlEntryW` at the EL0 call view** (`blEntryW_cycle` at
`userCallView`). -/
theorem blEntryW_user {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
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
    {σ : Type} {Resv : CallViewW → Nat → Prop} {C : CallContractW σ} {g : σ}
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
    (hal : s.regs.SP_EL0.toNat % 16 = 0)
    (hres : ∀ u, InstrCycle real inv s u → Resv (userCallView u) C.stack)
    (hpre : ∀ u, InstrCycle real inv s u → C.pre (userCallView u) g) :
    BlEntryW (InstrCycle real inv) userCallView Resv (Impl.Forms.Branch.BL.target x s.regs) C g
      s :=
  CallBlEntry.blEntryW_cycle I hI pc_eq lr_eq sp_eq hCL hS4 hP hClean hDraws H hs0 w hfw hcf x hx
    hbti hlow hend hal hres hpre

end CertiFFI.Card.Rules.Release.Export.UserCallView
