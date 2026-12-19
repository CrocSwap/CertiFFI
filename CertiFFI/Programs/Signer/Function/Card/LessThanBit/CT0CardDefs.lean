/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Oblig
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.WordsInventory

/-!
# `LessThanBit.CT0Card`: CT0 for pairs of card runs (rev 6.5)

`CT0LessThanBit` (rev 5) starts from any pair in `LtbScope 0`. The proof route through the l6
card's per-word facts (irqwitness's `step_core'`) needs the card's own invariant `Inv k ∧ XView`
at every cycle start, including `k = 0`, which `LtbScope 0` does not give. Rev 6 adds it at the
entry and keeps everything else:
* `CardEntryC … s`: for some limb values `a0..b3` and register file `g0` of THIS run (with
  `g0.x0 = pa`, `g0.x1 = pb`, the return address `g0.x30` outside the line and below `2^55`),
  the l6 card invariant `Inv … g0 0 s` and `XView … s` hold. The
  existential is per run, so the two runs may hold different secrets.
  `CardEntryC` also requires every code word's PA outside `sec` (`CodePAs`; rev 5 asked it of
  word 0 only, through `FetchReady`), `LdpEnv` (EL2&0 regime, `FEAT_NV2` off, last encoding not
  T16) and 8-byte aligned limb arrays `pa`, `pb`.
* `CT0LessThanBitC`: `CT0LessThanBit` with `CardEntryC` on both start states. The pub labels, the
  35-step run, the observations and the end conditions are unchanged.
Chain labels (internal, not part of the claim): `ltbM k = ⟨(ltbLab k).lab, CardMid k⟩` for
`1 ≤ k ≤ 34`, where `CardMid k` = PC at word `k`, the card invariant at `k`, `WalkBaseM r0` (the
walk baseline without `EDSCR`: each cycle's prefix writes it, and the walk reads only `HDE`,
which `Debug.Off` fixes) and `QuietPend`, plus the `sec` facts of the entry scope (limb PAs in
`sec`, fetch ready with
`¬ sec` public).
-/

@[expose] public section
open CertiFFI.Card.Rules.Std.Cycle
open Sail ArmFull IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open IsaWitness.Std.UserView IsaWitness.Std.TwoRun IsaWitness.Release.TwoRun
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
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


/-- `WalkBase` without `EDSCR`: every cycle's prefix writes it (`PipeAdv`, bits 30:29), and the
EL0 walk reads only its `HDE` bit, which `Debug.Off` fixes to zero in every scope state. -/
def WalkBaseM (r0 : Regs) (s : State) : Prop :=
  (∀ reg, walkOff64 reg = true → s.regs.bank_BitVec_64 reg = r0.bank_BitVec_64 reg) ∧
  s.regs.bank_BitVec_128 ._VTTBR_EL2 = r0.bank_BitVec_128 ._VTTBR_EL2 ∧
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

/-- Every code word's PA (all four bytes) lies outside `sec` (irqwitness: `FetchReady` at the
current PC alone cannot be kept, since `sec` may contain a later word's PA). -/
def CodePAs (base : BitVec 64) (sec : Nat → Prop) (s : State) : Prop :=
  ∀ j, j < 35 → ∀ c, Translate.cfgAt s (base + BitVec.ofNat 64 (4 * j)) = some c →
    ∀ pa u, Translate.okResult (Translate.translate c (Translate.memOf s)
      { fetch := true, read := false, write := false, aligned := true }
      (base + BitVec.ofNat 64 (4 * j))) = some (pa, u) → ∀ i, i < 4 → ¬ sec (pa.toNat + i)

variable (base pa pb : BitVec 64) (sec : Nat → Prop) (r0 : Regs)

/-- The l6 card invariant before word `k`, for some limb values and register file of this run
whose return address lies outside the 35-word line and below `2^55` (the card's own entry
facts). -/
def CardInv (k : Nat) (s : State) : Prop :=
  ∃ (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs), g0.x0 = pa ∧ g0.x1 = pb ∧
    ¬ CertiFFI.Card.Rules.Release.Export.SvebM1b.InLine base 35 g0.x30 ∧ g0.x30.toNat < 2 ^ 55 ∧
    Inv I hI (real := real) Words.invNoLs64 a0 a1 a2 a3 b0 b1 b2 b3 g0 k s ∧
    XView base pa pb a0 a1 a2 a3 b0 b1 b2 b3 s

/-- Per-state facts the LDP read pairing needs that the card invariant does not carry: the EL2&0
translation regime, `FEAT_NV2` off, and the last decoded encoding not T16 (irqwitness's audit of
`LoadReady`/`DataAbortReady`). The card's deployment state has them (`HostCfg`, the chip
features, A64-only code). -/
def LdpEnv (s : State) : Prop :=
  Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20 ∧
  featureAt s.regs .FEAT_NV2 = false ∧ s.regs.«__ThisInstrEnc» ≠ .__T16

/-- The card-run entry condition (rev 6's added conjunct): the card invariant at word 0, and
every code word's PA outside `sec`, `LdpEnv`, and both limb arrays 8-byte aligned. -/
def CardEntryC (s : State) : Prop :=
  CardInv I hI (real := real) base pa pb 0 s ∧ CodePAs base sec s ∧ LdpEnv s ∧
  pa.toNat % 8 = 0 ∧ pb.toNat % 8 = 0

/-- The chain's state invariant before word `k` (`1 ≤ k ≤ 34`). The `sec` facts (limb PAs
secret, code and tables public) are carried: the card invariant does not mention `sec`. -/
def CardMid (sec : Nat → Prop) (k : Nat) (s : State) : Prop :=
  s.regs._PC = base + BitVec.ofNat 64 (4 * k) ∧ CardInv I hI (real := real) base pa pb k s ∧
  WalkBaseM r0 s ∧ IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs ∧
  LimbPAs pa sec s ∧ LimbPAs pb sec s ∧ FetchReady (fun p => ¬ sec p) s ∧ CodePAs base sec s ∧
  featureAt s.regs .FEAT_GCS = false ∧ featureAt s.regs .FEAT_PMUv3_ICNTR = false ∧ LdpEnv s

/-- The chain label before word `k`: `ltbLab 0` with the card entry at `k = 0`, `CardMid`
after. -/
noncomputable def ltbM (k : Nat) : SLab where
  lab := (ltbLab base pa pb sec r0 k).lab
  sinv := fun s => if k = 0 then LtbScope base pa pb sec r0 0 s ∧
      CardEntryC I hI (real := real) base pa pb sec s
    else CardMid I hI (real := real) base pa pb r0 sec k s

/-- **CT0 for pairs of card runs** (rev 6 proposal). -/
noncomputable def CT0LessThanBitC : Prop :=
  ∀ s s' t, SLow (ltbLab base pa pb sec r0 0) s s' →
    CardEntryC I hI (real := real) base pa pb sec s →
    CardEntryC I hI (real := real) base pa pb sec s' →
    IsaWitness.Std.Leak.UserContentRegsEq s.regs s'.regs →
    RunG (UserCycle real Words.invNoLs64) 35 s t →
    ∃ t', RunG (UserCycle real Words.invNoLs64) 35 s' t' ∧
      SameObs IsaWitness.Std.Leak.eraseValue s t s' t' ∧ t.regs._PC = s.regs.gpr[30] ∧
      t'.regs._PC = t.regs._PC ∧ Low (ltbLab base pa pb sec r0 35).lab t t'

/-! ## Per-word step labels (O9b)

Word `k`'s instruction step runs from `ltbS k` (after `seeReset`) to `ltbES k`. Both must hold at
every intermediate state of the step, so they carry only frame-stable facts: `LtbCoreM` (the
static scope with `WalkBaseM`; at the start also `x0 = pa`, `x1 = pb` before word 33, which no
earlier word writes) and, at the start, the PC and `SEE = -1`. `I := LtbCoreM ∧ (x0, x1)` and
`R := PC ∧ SEE = -1` are the `I`/`R` of the decode rules (`decodeExecute_spair_of_srule_R`,
`retWord_hdec`, `ldp_decodeExecute_spairY`). The boundary label `ltbM k` is linked by `hsee`
(`O3C`) and the end label is upgraded to `ltbM (k + 1)` by the single-run step (`O13a`). -/

/-- The frame-stable static scope: `LtbScope` without the PC, the entry-only `x0`/`x1` and
`FetchReady` (which reads the fetch's access draw, so it does not survive `choiceOcc` changes; it is
a start-only fact, `ltbS0`), with `WalkBaseM`, plus `EmulatorTerminationOff` (for `StepReady`). -/
def LtbCoreM (s : State) : Prop :=
  CodeImage base s ∧ WalkBaseM r0 s ∧ LimbPAs pa sec s ∧ LimbPAs pb sec s ∧
  Debug.Off s ∧ Debug.UserCtx s ∧ featureAt s.regs .FEAT_NMI = false ∧
  IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs ∧
  featureAt s.regs .FEAT_TME = false ∧ BttNotReset s.regs ∧ EdesrZero s.regs ∧
  IsaWitness.Forms.TwoRun.ProfInv s.regs ∧ featureAt s.regs .FEAT_PMUv3_ICNTR = false ∧
  IsaWitness.Std.EmulatorTerminationOff s.regs

/-- Word `k`'s step start label (also its error label). -/
noncomputable def ltbS (k : Nat) : SLab where
  lab := IsaWitness.Forms.TwoRun.aluLab (ltbPub k) (fun p => ¬ sec p)
  sinv := fun s => (LtbCoreM base pa pb sec r0 s ∧
      (k < 33 → s.regs.gpr[0] = pa ∧ s.regs.gpr[1] = pb)) ∧
    (s.regs._PC = base + BitVec.ofNat 64 (4 * k) ∧ Register.SEE.get s.regs = -1)

/-- Word `k`'s cycle start label: `ltbS k` and the fetch precondition `FetchReady (¬ sec)`, which
is needed only before the fetch. -/
noncomputable def ltbS0 (k : Nat) : SLab where
  lab := (ltbS base pa pb sec r0 k).lab
  sinv := fun s => (ltbS base pa pb sec r0 k).sinv s ∧ FetchReady (fun p => ¬ sec p) s

/-- Word `k`'s step end label. -/
noncomputable def ltbES (k : Nat) : SLab where
  lab := (ltbLab base pa pb sec r0 (k + 1)).lab
  sinv := LtbCoreM base pa pb sec r0

/-- **O9b, word `k`**: the decode step of word `k` pairs from `ltbS k` to `ltbES k`. -/
def O9bWord (real : Type) [SailReal real] (k : Nat) : Prop :=
  SPairM IsaWitness.Std.Leak.eraseValue (ltbS base pa pb sec r0 k) (ltbS base pa pb sec r0 k)
    (ltbES base pa pb sec r0 k) Eq
    (__DecodeExecute (real := real) .__A64 (words k) : SailM Unit)
    (__DecodeExecute (real := real) .__A64 (words k))

/-- **O3C (hsee at the chain labels)**: the SEE reset maps related boundary pairs to related
step starts. -/
def O3CStmt : Prop :=
  ∀ k, k < 35 → ∀ s s' : State, SLow (ltbM I hI (real := real) base pa pb sec r0 k) s s' →
    SLow (ltbS0 base pa pb sec r0 k) (seeReset s) (seeReset s')

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
