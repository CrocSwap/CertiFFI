/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustV
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Entry
/-!
# CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTrust

A2 (l6-prove's TrustV plan; surge): the join's body invariant at a card-entry VIEW state from the
split entry facts. `CardEntryU` holds the user side, on `OSWitness.Standard.abiView (userSide s)`,
and transfers from the run by `hys`. `CardEntryS` holds the system side, from `TrustV`.

* `bodyXV_of_entry`: `CardEntryU (userSide s)`, `CardEntryS base pa pb s`, `EL = 0` and the static
  inventory facts give `BodyXV … (XView base g0.x0 g0.x1 …) … base g0 s` with
  `g0 := track s.regs.gpr`. It goes through R5's `h0_of_entry`: the OSWitness ABI view and
  IsaWitness's `CertiFFI.Card.Rules.Release.Export.SvebAbiView.abiView s` have the same `mem` (`el0ReadByte?`) and `gpr`. Their `pc`
  agrees at EL0, and an OSWitness-executable byte is fetchable (`V1Abi.abiView_exec`). The
  conditional leaf facts are discharged from the objects' bytes, which are readable.
* `EL = 0` is a hypothesis: neither half carries it, and `userSide`'s `pc`/`btype` are the live
  `_PC`/`PSTATE.BTYPE` only at EL0 (they are `ELR`/`SPSR` bits otherwise).
-/
open IsaWitness.Std.UserView.Abi (CodeAt)
open IsaWitness.Std.UserView.Abi (Image)
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.UserView.Abi
open IsaWitness.Std.UserView.Abi IsaWitness.Std.Translate IsaWitness.Std.Cycle.Proof
open IsaWitness.Release.Export.CodeFetchView
open CertiFFI.Card.Rules.Release.Export.SvebM1b IsaWitness.Cycle.Proof.User
open IsaWitness.Cycle.Proof.S3V2.SeeRetryInv CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open IsaWitness.Release CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.Export.S3RebuildStart
open IsaWitness.Std.Release OSWitness.Contract
set_option autoImplicit false

namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit

private theorem readLE_mem_congr {v w : View} (h : ∀ va, v.mem va = w.mem va) :
    ∀ (n : Nat) (p : VA), readLE v p n = readLE w p n
  | 0, _ => rfl
  | n + 1, p => by simp only [readLE, h, readLE_mem_congr h n]

section Split
variable [IsaWitness.ModelIface.Step.StepFacts] (inv : InventoryWitnesses)

private theorem cardEntry_of_split {a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64} {base pa pb ret lb : VA}
    {img : Image} {s : State}
    (hU : CardEntryU a0 a1 a2 a3 b0 b1 b2 b3 base pa pb ret lb img (userSide s))
    (hS : CardEntryS base pa pb s) (hEL : s.regs.PSTATE.EL = 0#2)
    (hls64 : featureAt (seeReset s).regs .FEAT_LS64 = true → ∀ f ∈ ls64Forms, inv f = none)
    (hcanon : ∀ (f : Form) (w : FormWitness f), inv f = some w →
      IsaWitness.Release.Export.FormInventory.fullInventory f = some w)
    (hinvAll : ∀ f, f ∉ ls64Forms → (IsaWitness.Release.Export.FormInventory.fullInventory f).isSome →
      (inv f).isSome) :
    CardEntry inv a0 a1 a2 a3 b0 b1 b2 b3 base pa pb ret lb img s := by
  have hmem : ∀ va, (CertiFFI.Card.OS.Standard.abiView (userSide s)).mem va =
      (CertiFFI.Card.Rules.Release.Export.SvebAbiView.abiView s).mem va := fun _ => rfl
  have hr64 : ∀ p, read64 (CertiFFI.Card.OS.Standard.abiView (userSide s)) p =
      read64 (CertiFFI.Card.Rules.Release.Export.SvebAbiView.abiView s) p := fun p => by
    unfold read64; rw [readLE_mem_congr hmem]
  have hcode : CodeAt (CertiFFI.Card.Rules.Release.Export.SvebAbiView.abiView s) lb img := by
    obtain ⟨hl, hb⟩ := hU.code
    exact ⟨hl, fun k hk => ⟨(hb k hk).1, CertiFFI.Card.OS.Standard.abiView_exec s _ (hb k hk).2⟩⟩
  have hA := fun i hi => (hr64 _).symm.trans (hU.objA i hi)
  have hB := fun i hi => (hr64 _).symm.trans (hU.objB i hi)
  obtain ⟨-, hdata⟩ := x_of_entry hcode hU.codeIs hA hB
  have hbt : s.regs.PSTATE.BTYPE = 0#2 := by
    have h := hU.btype
    simp only [userSide, OSWitness.Machine.userRegs, hEL] at h
    simpa using h
  exact
    { pc := (CertiFFI.Card.Rules.Release.Export.SvebAbiView.abiView_pc s hEL).symm.trans hU.pc
      x0 := hU.x0, x1 := hU.x1, x30 := hU.x30, retOut := hU.retOut
      code := hcode, codeIs := hU.codeIs, start := hU.start, objA := hA, objB := hB
      rdd := hS.rdd
      leafA := fun i hi => hS.leafA i hi (by
        rw [IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset, (hdata i hi).1]; rfl)
      leafB := fun i hi => hS.leafB i hi (by
        rw [IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset, (hdata i hi).2]; rfl)
      boundA := hU.boundA, boundB := hU.boundB, walks := hS.walks, boundBase := hU.boundBase
      regime := hS.host.1, tge := hS.host.2.1, irq := hS.host.2.2
      chip := hS.chip, os := hS.os, run := hS.run, cfgScope := hS.cfgScope, emu := hS.emu
      user := hS.user, ls64 := hls64, canon := hcanon, invAll := hinvAll, cfg0 := hS.cfg0
      align := hU.align, btype := hbt, btypeNext := hS.btypeNext }

end Split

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

variable (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
  (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
  (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
  (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
include hCL hS4 hP hClean hDraws

/-- **A2, the body invariant at a card-entry view state.** The split entry facts (`CardEntryU` on
the user side, `CardEntryS` from `TrustV`), `EL = 0` and the static inventory facts give the
join's `BodyXV` at `s` with `g0 := track s.regs.gpr`. -/
theorem bodyXV_of_entry (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (base pa pb ret lb : VA)
    (img : Image) (s : State)
    (hU : CardEntryU a0 a1 a2 a3 b0 b1 b2 b3 base pa pb ret lb img (userSide s))
    (hS : CardEntryS base pa pb s) (hEL : s.regs.PSTATE.EL = 0#2)
    (hls64 : featureAt (seeReset s).regs .FEAT_LS64 = true → ∀ f ∈ ls64Forms, inv f = none)
    (hcanon : ∀ (f : Form) (w : FormWitness f), inv f = some w →
      IsaWitness.Release.Export.FormInventory.fullInventory f = some w)
    (hinvAll : ∀ f, f ∉ ls64Forms → (IsaWitness.Release.Export.FormInventory.fullInventory f).isSome →
      (inv f).isSome) :
    BodyXV I hI (real := real) inv
      (XView base (track s.regs.gpr).x0 (track s.regs.gpr).x1 a0 a1 a2 a3 b0 b1 b2 b3)
      a0 a1 a2 a3 b0 b1 b2 b3 base (track s.regs.gpr) s :=
  h0_of_entry I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 base pa pb ret lb img s
    (cardEntry_of_split inv hU hS hEL hls64 hcanon hinvAll)

end Close

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
