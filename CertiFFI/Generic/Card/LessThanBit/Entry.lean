/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Card.LessThanBit.Rebuild
public import CertiFFI.Generic.Card.LessThanBit.EntryImage
public import IsaWitness.ModelIface.Step.Export.InterruptView
/-!
# CertiFFI.Generic.Card.LessThanBit.Entry

R5 (boss 14:09Z; surge): the join's body invariant at the card's entry, a MID-RUN state reached by
the caller's `BL` (reviewer-2 14:20Z: the launch-state form is vacuous, since `LaunchRegs` zeroes
x0/x1 and the card is not the ELF entry).

* `CardEntry`: the entry facts at a state `s` (Doug (5): PC = base, x0 = pa, x1 = pb, x30 = ret,
  ret outside the line; the code at `base` and the objects' limbs in ABI form; the rest of `XView`
  and the host configuration at the cycle start `seeReset s`; the Ready-0 hypotheses of
  `card_initV`).
* `h0_of_entry`: `CardEntry` gives the join's `BodyXV` at `s` with `g0 := track s.regs.gpr`,
  stated with its conjuncts unfolded (definitionally `BodyXV … (XView base g0.x0 g0.x1 …) … s`; the
  join's no-cite file keeps `BodyX`/`BodyXV`/`HostCfg`). `LinuxQuiet` at the entry's kernel state is
  the join's input, paired with this.
* Bridge: `seeReset` writes only `SEE`, not a translation-control location (`cfgAt_seeReset`), and
  keeps memory, so the EL0 read and fetch views and `CodeImage` agree at `s` and `seeReset s`.
-/
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.UserView.Abi IsaWitness.Std.Translate IsaWitness.Std.Cycle.Proof
open IsaWitness.Release.Export.CodeFetchView IsaWitness.Release.Export.SvebAbiView
open IsaWitness.Release.Export.SvebM1b IsaWitness.Cycle.Proof.L6
open IsaWitness.Cycle.Proof.S3V2.SeeRetryInv IsaWitness.Release.Export.S3Rebuild
open IsaWitness.Release.Export.CycleKeepsUserSplitPL IsaWitness.Release.Export.CycleKeepsUserSplitPT
open IsaWitness.Release IsaWitness.Release.Export.S3RebuildCfg
open IsaWitness.Release.Export.S3RebuildStart
open IsaWitness.Std.Release
set_option autoImplicit false

namespace CertiFFI.Generic.Card.LessThanBit

section Bridge
variable [IsaWitness.ModelIface.Step.StepFacts]

theorem el0ReadByte?_seeReset (s : State) (va : VA) :
    el0ReadByte? (seeReset s) va = el0ReadByte? s va := by
  simp only [el0ReadByte?, IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset]
  rfl

theorem el0FetchPA?_seeReset (s : State) (va : VA) :
    el0FetchPA? (seeReset s) va = el0FetchPA? s va := by
  simp only [el0FetchPA?, IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset]
  rfl

theorem codeImage_seeReset {base : VA} {s : State} (h : CodeImage base s) :
    CodeImage base (seeReset s) := by
  intro j hj
  obtain ⟨r0, r1, r2, r3, f0, f1, f2, f3⟩ := h j hj
  simp only [CodeAtPC, el0ReadByte?_seeReset, el0FetchPA?_seeReset]
  exact ⟨r0, r1, r2, r3, f0, f1, f2, f3⟩

end Bridge

section Close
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
  [IsaWitness.ModelIface.Step.S3Undef.Facts] [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
  [IsaWitness.ModelIface.Arch.S3Interrupt.Facts] [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  {real : Type} [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)

/-- **The card's entry facts** at a mid-run state `s` (the state after the caller's `BL`):
ABI facts at `s`, model facts at the cycle start `seeReset s`. `lb` is the ELF load base; the
card's line starts at `img.start lb = base`.

Discharge (reviewer-2): the USER-SIDE fields (`pc`, `x0`, `x1`, `x30`, `retOut`, `code`, `codeIs`,
`start`, `objA`, `objB`) read only what `abiView` reads, so the join's corollary takes them from the
run's user side at the entry index (`(x.states main)[i0]`). The SYSTEM fields (`rdd`, `leafA`,
`leafB`, `walks`, the bounds' page facts, `regime`, `tge`, `irq`, `chip`, `os`, `run`, `cfgScope`,
`emu`, `user`, `ls64`, `cfg0`, `btype`, `btypeNext`) are about the view state's system part and
come from the launch and OS-law invariants (R3/R4, D-VHE), not from a hardware observation;
`canon`/`invAll` are static. -/
structure CardEntry (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (base pa pb ret lb : VA) (img : Image)
    (s : State) : Prop where
  /-- Doug (5): the registers at entry. -/
  pc : s.regs._PC = base
  x0 : (track s.regs.gpr).x0 = pa
  x1 : (track s.regs.gpr).x1 = pb
  x30 : (track s.regs.gpr).x30 = ret
  retOut : ret ≠ base
  /-- The code: the image's bytes at the load base, EL0-readable and executable. -/
  code : CodeAt (abiView s) lb img
  codeIs : img.code = codeBytes
  start : img.start lb = base
  /-- The objects' limb fields (`ObjAt`'s `read64` clause). -/
  objA : ∀ i < 4, read64 (abiView s) (addr pa (8 + 8 * i)) = some ([a0, a1, a2, a3].getD i 0)
  objB : ∀ i < 4, read64 (abiView s) (addr pb (8 + 8 * i)) = some ([b0, b1, b2, b3].getD i 0)
  /-- The rest of `XView` at the cycle start (D-READDESCDISJ, D-NORMALLEAF, bounds, walks). -/
  rdd : L3A.ReadDescDisjoint (seeReset s)
  leafA : ∀ i, i < 32 →
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) (pa + 8 + BitVec.ofNat 64 i)
  leafB : ∀ i, i < 32 →
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) (pb + 8 + BitVec.ofNat 64 i)
  boundA : pa.toNat + 40 ≤ 2 ^ 55
  boundB : pb.toNat + 40 ≤ 2 ^ 55
  walks : FetchBacked base (seeReset s)
  boundBase : base.toNat + 140 ≤ 2 ^ 55
  /-- The host configuration (D-VHE: EL2&0 regime, `TGE = 1`; NS IRQs not routed to EL3). -/
  regime : Translate.runVal (ArmFull.Functions.TranslationRegime ArmFull.Functions.EL0)
      (seeReset s) = some .Regime_EL20
  tge : ArmFull.Functions._get_HCR_EL2_Type_TGE (ArmFull.Register.HCR_EL2.get (seeReset s).regs)
      = 1#1
  irq : ArmFull.Functions._get_SCR_EL3_Type_IRQ (ArmFull.Register.SCR_EL3.get (seeReset s).regs)
      = 0#1
  /-- The Ready-0 hypotheses of `card_initV`. -/
  chip : ChipPremises (seeReset s)
  os : OsMaintainedPremises (seeReset s)
  run : EntryRun (seeReset s)
  cfgScope : CfgScope (seeReset s)
  emu : ModelEmulatorOff (seeReset s)
  user : IsaWitness.Release.Export.CycleKeepsUserOk.userP (seeReset s)
  ls64 : featureAt (seeReset s).regs .FEAT_LS64 = true → ∀ f ∈ ls64Forms, inv f = none
  canon : ∀ (f : Form) (w : FormWitness f), inv f = some w →
    IsaWitness.Release.Export.L6Retry.fullInventory f = some w
  invAll : ∀ f, (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome → (inv f).isSome
  cfg0 : ∃ (c : Translate.Cfg) (acc : AccessDescriptor), ifetchAcc (seeReset s) = some acc ∧
    Translate.InScope (seeReset s) (seeReset s).regs._PC acc c ∧ c.oaBits < 56
  align : base.toNat % 4 = 0
  btype : (seeReset s).regs.PSTATE.BTYPE = 0#2
  btypeNext : Register.BTypeNext.get (seeReset s).regs = 0#2

variable (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
  (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
  (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
  (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
include hCL hS4 hP hClean hDraws

/-- **R5, `h0` at the card's entry.** `CardEntry` at `s` gives the join's body invariant at `s`
(`BodyXV … (XView base g0.x0 g0.x1 …) … base g0 s` unfolded, `g0 := track s.regs.gpr`): the body
at word 0 with `Inv` and `XView`, and the host configuration at the cycle start. -/
theorem h0_of_entry (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (base pa pb ret lb : VA) (img : Image)
    (s : State) (hE : CardEntry inv a0 a1 a2 a3 b0 b1 b2 b3 base pa pb ret lb img s) :
    (∃ k, k < 35 ∧ s.regs._PC = base + BitVec.ofNat 64 (4 * k) ∧
        Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 (track s.regs.gpr) k s ∧
        XView base (track s.regs.gpr).x0 (track s.regs.gpr).x1 a0 a1 a2 a3 b0 b1 b2 b3 s) ∧
      (Translate.runVal (ArmFull.Functions.TranslationRegime ArmFull.Functions.EL0) (seeReset s) =
          some .Regime_EL20 ∧
        ArmFull.Functions._get_HCR_EL2_Type_TGE (ArmFull.Register.HCR_EL2.get (seeReset s).regs)
          = 1#1 ∧
        ArmFull.Functions._get_SCR_EL3_Type_IRQ (ArmFull.Register.SCR_EL3.get (seeReset s).regs)
          = 0#1) := by
  obtain ⟨hcode, hdata⟩ := x_of_entry hE.code hE.codeIs hE.objA hE.objB
  rw [hE.start] at hcode
  have hcodeR := codeImage_seeReset hcode
  have hX : XView base (track s.regs.gpr).x0 (track s.regs.gpr).x1 a0 a1 a2 a3 b0 b1 b2 b3 s := by
    rw [hE.x0, hE.x1]
    refine ⟨hcodeR, hE.rdd, fun i hi => ⟨?_, hE.leafA i hi⟩, fun i hi => ⟨?_, hE.leafB i hi⟩,
      hE.boundA, hE.boundB, hE.walks, hE.boundBase⟩
    · rw [el0ReadByte?_seeReset]; exact (hdata i hi).1
    · rw [el0ReadByte?_seeReset]; exact (hdata i hi).2
  have hpcR : (seeReset s).regs._PC = base := hE.pc
  have hcode0 : ∃ e0 e1 e2 e3 : BitVec 8, codeWord e0 e1 e2 e3 = words 0 ∧
      CodeAtPC (seeReset s) (seeReset s).regs._PC e0 e1 e2 e3 := by
    refine ⟨cb 0 0, cb 0 1, cb 0 2, cb 0 3, codeWord_cb 0 (by omega), ?_⟩
    have h0 := hcodeR 0 (by omega)
    rw [hpcR]
    simpa using h0
  have hal0 : (seeReset s).regs._PC.toNat % 4 = 0 := by rw [hpcR]; exact hE.align
  have hL := card_initV I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 base s hE.pc
    hE.chip hE.os hE.run hE.cfgScope hE.emu hE.user hE.ls64 hE.canon hE.invAll hE.cfg0 hal0 hcode0
    hE.btype hE.btypeNext hX
  refine ⟨?_, hE.regime, hE.tge, hE.irq⟩
  rcases hL with ⟨k, hk, hpc, hInv, hXk⟩ | ⟨hret, -⟩
  · exact ⟨k, hk, hpc, hInv, hXk⟩
  · exact absurd (hE.pc.symm.trans (hret.trans hE.x30)) hE.retOut.symm

end Close

end CertiFFI.Generic.Card.LessThanBit
