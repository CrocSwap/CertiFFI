/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Card.LessThanBit.CT0Oblig
public import CertiFFI.Generic.Card.LessThanBit.Words

/-!
# `LessThanBit.CT0Card`: CT0 for pairs of card runs (rev 6 proposal, FOR REVIEW / Doug)

`CT0LessThanBit` (rev 5) starts from any pair in `LtbScope 0`. The proof route through the l6
card's per-word facts (irqwitness's `step_core'`) needs the card's own invariant `Inv k ∧ XView`
at every cycle start, including `k = 0`, which `LtbScope 0` does not give. Rev 6 adds it at the
entry and keeps everything else:
* `CardEntry … s`: for some limb values `a0..b3` and register file `g0` of THIS run (with
  `g0.x0 = pa`, `g0.x1 = pb`), the l6 card invariant `Inv … g0 0 s` and `XView … s` hold. The
  existential is per run, so the two runs may hold different secrets.
* `CT0LessThanBitC`: `CT0LessThanBit` with `CardEntry` on both start states. The pub labels, the
  35-step run, the observations and the end conditions are unchanged.
Chain labels (internal, not part of the claim): `ltbM k = ⟨(ltbLab k).lab, CardMid k⟩` for
`1 ≤ k ≤ 34`, where `CardMid k` = PC at word `k`, the card invariant at `k`, `WalkBaseM r0` (the
walk baseline with `EDSCR` pinned on bits below 25 only: each cycle's prefix writes `PipeAdv`
and bits 30:29) and `QuietPend`.
-/

@[expose] public section
open Sail ArmFull IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open IsaWitness.Std.UserView IsaWitness.Std.TwoRun IsaWitness.Release.TwoRun
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
namespace CertiFFI.Generic.Card.LessThanBit
set_option autoImplicit false

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
variable
  [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
  [IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI)]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
  {real : Type} [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)


/-- `WalkBase` with `EDSCR` pinned on bits `[0, 25)` only. -/
def WalkBaseM (r0 : Regs) (s : State) : Prop :=
  (∀ reg, walkOff64 reg = true → s.regs.bank_BitVec_64 reg = r0.bank_BitVec_64 reg) ∧
  s.regs.bank_BitVec_128 ._VTTBR_EL2 = r0.bank_BitVec_128 ._VTTBR_EL2 ∧
  (s.regs.bank_BitVec_32 ._EDSCR).extractLsb' 0 25 =
    (r0.bank_BitVec_32 ._EDSCR).extractLsb' 0 25 ∧
  s.regs.bank_BitVec_32 ._DBGPRCR = r0.bank_BitVec_32 ._DBGPRCR ∧
  s.regs.bank_BitVec_32 ._DBGOSDLR = r0.bank_BitVec_32 ._DBGOSDLR ∧
  s.regs.bank_BitVec_32 .GICC_CTLR = r0.bank_BitVec_32 .GICC_CTLR ∧
  s.regs.bank_Vector_Bool_32 .SPESampleCounterPending =
    r0.bank_Vector_Bool_32 .SPESampleCounterPending ∧
  s.regs.bank_Vector_Bool_32 .SPESampleCounterValid =
    r0.bank_Vector_Bool_32 .SPESampleCounterValid ∧
  s.regs.bank_Option_InterruptID .__GIC_Active = r0.bank_Option_InterruptID .__GIC_Active ∧
  s.regs.bank_Option_InterruptID .__GIC_Pending = r0.bank_Option_InterruptID .__GIC_Pending ∧
  s.regs.bank_Signal .DBGEN = r0.bank_Signal .DBGEN ∧
  s.regs.bank_Signal .SPIDEN = r0.bank_Signal .SPIDEN ∧
  s.regs.bank_Signal .RLPIDEN = r0.bank_Signal .RLPIDEN ∧
  s.regs.bank_Signal .RTPIDEN = r0.bank_Signal .RTPIDEN ∧
  s.regs.bank_Bool .__apply_effective_shareability =
    r0.bank_Bool .__apply_effective_shareability ∧
  pinPS s.regs.PSTATE = pinPS r0.PSTATE

variable (base pa pb : BitVec 64) (sec : Nat → Prop) (r0 : Regs)

/-- The l6 card invariant before word `k`, for some limb values and register file of this run. -/
def CardInv (k : Nat) (s : State) : Prop :=
  ∃ (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs), g0.x0 = pa ∧ g0.x1 = pb ∧
    Inv I hI (real := real) Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3 g0 k s ∧
    XView base pa pb a0 a1 a2 a3 b0 b1 b2 b3 s

/-- The card-run entry condition (rev 6's added conjunct). -/
def CardEntry (s : State) : Prop := CardInv I hI (real := real) base pa pb 0 s

/-- The chain's state invariant before word `k` (`1 ≤ k ≤ 34`). -/
def CardMid (k : Nat) (s : State) : Prop :=
  s.regs._PC = base + BitVec.ofNat 64 (4 * k) ∧ CardInv I hI (real := real) base pa pb k s ∧
  WalkBaseM r0 s ∧ IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs

/-- The chain label before word `k`: `ltbLab 0` with the card entry at `k = 0`, `CardMid`
after. -/
noncomputable def ltbM (k : Nat) : SLab where
  lab := (ltbLab base pa pb sec r0 k).lab
  sinv := fun s => if k = 0 then LtbScope base pa pb sec r0 0 s ∧
      CardEntry I hI (real := real) base pa pb s
    else CardMid I hI (real := real) base pa pb r0 k s

/-- **CT0 for pairs of card runs** (rev 6 proposal). -/
noncomputable def CT0LessThanBitC : Prop :=
  ∀ s s' t, SLow (ltbLab base pa pb sec r0 0) s s' →
    CardEntry I hI (real := real) base pa pb s → CardEntry I hI (real := real) base pa pb s' →
    IsaWitness.Std.Leak.UserContentRegsEq s.regs s'.regs →
    RunG (UserCycle real Words.invNoLs64) 35 s t →
    ∃ t', RunG (UserCycle real Words.invNoLs64) 35 s' t' ∧
      SameObs IsaWitness.Std.Leak.eraseValue s t s' t' ∧ t.regs._PC = s.regs.gpr[30] ∧
      t'.regs._PC = t.regs._PC ∧ Low (ltbLab base pa pb sec r0 35).lab t t'

end CertiFFI.Generic.Card.LessThanBit
