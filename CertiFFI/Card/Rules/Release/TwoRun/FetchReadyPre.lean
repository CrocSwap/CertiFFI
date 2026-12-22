/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Fetch.Internal.CycleAddressBase
public import IsaWitness.Release.Export.TwoRunWord
public import CertiFFI.Card.Rules.Release.TwoRun.CycleFetchS0
public import IsaWitness.ModelIface.Step.Export.TwoRunEdscrHde

/-!
# `Release.TwoRun.FetchReadyPre`: `FetchReady` kept by the cycle prefix and the fetch address

For `instructionExecute_spair_fetchedW_nu₀`'s `hsinvP₀` / `hsinvA₀` at a start label with
`FetchReady`:
* `fetchReady_pipeReg`: the prefix's `EDSCR.PipeAdv := 1` write (`pipeReg`) keeps `FetchReady`
  (it changes neither `EDSCR.HDE` nor `EDSCR.STATUS`: `WalkCongr.EdscrHdeEq`).
* `fetchReady_fetchAddrSet`: the fetch address's `ShouldAdvanceIT := false`,
  `ShouldAdvanceSS := true` writes keep `FetchReady` (no translation or fetch query reads them:
  `write_keep`).
Not a CT0 claim.
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep
open IsaWitness.ModelIface.Step.TwoRun (fetchInstrRegs fetchAddrSet)
open IsaWitness.ModelIface.Arch.S3Fetch (pipeReg setReg)

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace CertiFFI.Card.Rules.Release.TwoRun.FetchPre
open IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Step.Export.TwoRunEdscrHde

theorem fetchReady_pipeReg {pubMem : Nat → Prop} {s : State}
    (hF : IsaWitness.Release.TwoRun.FetchReady pubMem s) :
    IsaWitness.Release.TwoRun.FetchReady pubMem (setReg pipeReg () s) := by
  have he : EdscrHdeEq { s with regs := fetchInstrRegs s.regs none }
      { setReg pipeReg () s with regs := fetchInstrRegs (setReg pipeReg () s).regs none } :=
    edscrHdeEq_pipe { s with regs := fetchInstrRegs s.regs none }
  have h0 := edscrHdeEq_pipe s
  refine {
    aligned := hF.aligned
    a64 := hF.a64
    legal := hF.legal
    el0 := hF.el0
    no32 := hF.no32
    secValid := hF.secValid
    nonSecure := hF.nonSecure
    ssOff := hF.ssOff
    mdeOff := hF.mdeOff
    hdeOff := h0.2.1 ▸ hF.hdeOff
    tlbOff := hF.tlbOff
    rmeOff := hF.rmeOff
    lse2On := hF.lse2On
    tables := fun va c acc hc => hF.tables va c acc ((cfgAt_edscrHdeEq he va).trans hc)
    inScope := by
      obtain ⟨acc, c, pa, upd, hacc, hty, hreg, hI, htr, hbytes⟩ := hF.inScope
      exact ⟨acc, c, pa, upd, (ifetchAcc_edscrHdeEq h0).symm.trans hacc, hty, hreg,
        inScope_edscrHdeEq he hI, htr, hbytes⟩ }

/-! ## The fetch address writes -/

write_keep ItKeep : Register.ShouldAdvanceIT
write_keep SsKeep : Register.ShouldAdvanceSS

#prop_gen ArmFull.Functions.AArch64_S1Enabled ItKeep CertiFFI.Card.Rules.Release.TwoRun.FetchPre.ItAuto by
  write_keep_inst_tac ItKeep CertiFFI.Card.Rules.Release.TwoRun.FetchPre.ItAuto
#prop_gen ArmFull.Functions.CurrentSecurityState ItKeep CertiFFI.Card.Rules.Release.TwoRun.FetchPre.ItAuto by
  write_keep_inst_tac ItKeep CertiFFI.Card.Rules.Release.TwoRun.FetchPre.ItAuto
#prop_gen ArmFull.Functions.AArch64_GenerateDebugExceptions ItKeep CertiFFI.Card.Rules.Release.TwoRun.FetchPre.ItAuto by
  write_keep_inst_tac ItKeep CertiFFI.Card.Rules.Release.TwoRun.FetchPre.ItAuto
#prop_gen ArmFull.Functions.HaltOnBreakpointOrWatchpoint ItKeep CertiFFI.Card.Rules.Release.TwoRun.FetchPre.ItAuto by
  write_keep_inst_tac ItKeep CertiFFI.Card.Rules.Release.TwoRun.FetchPre.ItAuto
#prop_gen ArmFull.Functions.CreateAccDescIFetch ItKeep CertiFFI.Card.Rules.Release.TwoRun.FetchPre.ItAuto by
  write_keep_inst_tac ItKeep CertiFFI.Card.Rules.Release.TwoRun.FetchPre.ItAuto
#prop_gen ArmFull.Functions.AArch64_S1Enabled SsKeep CertiFFI.Card.Rules.Release.TwoRun.FetchPre.SsAuto by
  write_keep_inst_tac SsKeep CertiFFI.Card.Rules.Release.TwoRun.FetchPre.SsAuto
#prop_gen ArmFull.Functions.CurrentSecurityState SsKeep CertiFFI.Card.Rules.Release.TwoRun.FetchPre.SsAuto by
  write_keep_inst_tac SsKeep CertiFFI.Card.Rules.Release.TwoRun.FetchPre.SsAuto
#prop_gen ArmFull.Functions.AArch64_GenerateDebugExceptions SsKeep CertiFFI.Card.Rules.Release.TwoRun.FetchPre.SsAuto by
  write_keep_inst_tac SsKeep CertiFFI.Card.Rules.Release.TwoRun.FetchPre.SsAuto
#prop_gen ArmFull.Functions.HaltOnBreakpointOrWatchpoint SsKeep CertiFFI.Card.Rules.Release.TwoRun.FetchPre.SsAuto by
  write_keep_inst_tac SsKeep CertiFFI.Card.Rules.Release.TwoRun.FetchPre.SsAuto
#prop_gen ArmFull.Functions.CreateAccDescIFetch SsKeep CertiFFI.Card.Rules.Release.TwoRun.FetchPre.SsAuto by
  write_keep_inst_tac SsKeep CertiFFI.Card.Rules.Release.TwoRun.FetchPre.SsAuto

theorem fetchAddr_W (s : State) :
    { s with regs := fetchAddrSet s.regs } =
      W Register.ShouldAdvanceSS true (W Register.ShouldAdvanceIT false s) := rfl

theorem cfgAt_fetchAddr (s : State) (va : BitVec 64) :
    cfgAt { s with regs := fetchAddrSet s.regs } va = cfgAt s va := by
  have hA : IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts := inferInstance
  have hdisj : ∀ l ∈ ArchFacts.translationControlLocs,
      ∀ w ∈ IsaWitness.ModelIface.Step.TwoRun.fetchAddrFp, w.overlaps l = false := by
    decide
  exact IsaWitness.Export.C2.cfgAtControlLocal s { s with regs := fetchAddrSet s.regs } va
    (fun l hl => hA.agree_of_frames IsaWitness.ModelIface.Step.TwoRun.fetchAddr_frames
      (fun w hw => hdisj l hl w hw) s.regs l (List.mem_singleton_self l))

private theorem rv {α : Type} {f : SailM α} (hi : ItKeep f) (hs : SsKeep f) (s : State) :
    runVal f { s with regs := fetchAddrSet s.regs } = runVal f s := by
  rw [fetchAddr_W, IsaWitness.Std.UserView.CycleAddress.runVal_write ((SsKeep.iff _).1 hs),
    IsaWitness.Std.UserView.CycleAddress.runVal_write ((ItKeep.iff _).1 hi)]

theorem ifetchAcc_fetchAddr (s : State) :
    ifetchAcc { s with regs := fetchAddrSet s.regs } = ifetchAcc s :=
  rv (CertiFFI.Card.Rules.Release.TwoRun.FetchPre.ItAuto.ArmFull.Functions.CreateAccDescIFetch ())
    (CertiFFI.Card.Rules.Release.TwoRun.FetchPre.SsAuto.ArmFull.Functions.CreateAccDescIFetch ()) s

theorem inScope_fetchAddr {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (hs : InScope s va acc c) : InScope { s with regs := fetchAddrSet s.regs } va acc c := by
  refine {
    cfg := (cfgAt_fetchAddr s va).trans hs.cfg
    el0 := hs.el0
    nonsecure := hs.nonsecure
    kind := hs.kind
    plain := hs.plain
    s1on := by
      rw [rv (CertiFFI.Card.Rules.Release.TwoRun.FetchPre.ItAuto.ArmFull.Functions.AArch64_S1Enabled _ _)
        (CertiFFI.Card.Rules.Release.TwoRun.FetchPre.SsAuto.ArmFull.Functions.AArch64_S1Enabled _ _)]
      exact hs.s1on
    execEL0 := hs.execEL0
    aarch64 := hs.aarch64
    aa64el0 := hs.aa64el0
    noA32 := hs.noA32
    curSS := by
      rw [rv (CertiFFI.Card.Rules.Release.TwoRun.FetchPre.ItAuto.ArmFull.Functions.CurrentSecurityState _)
        (CertiFFI.Card.Rules.Release.TwoRun.FetchPre.SsAuto.ArmFull.Functions.CurrentSecurityState _)]
      exact hs.curSS
    noSPE := hs.noSPE
    debugQuiet := by
      rw [rv (CertiFFI.Card.Rules.Release.TwoRun.FetchPre.ItAuto.ArmFull.Functions.AArch64_GenerateDebugExceptions _)
        (CertiFFI.Card.Rules.Release.TwoRun.FetchPre.SsAuto.ArmFull.Functions.AArch64_GenerateDebugExceptions _),
        rv (CertiFFI.Card.Rules.Release.TwoRun.FetchPre.ItAuto.ArmFull.Functions.HaltOnBreakpointOrWatchpoint _)
        (CertiFFI.Card.Rules.Release.TwoRun.FetchPre.SsAuto.ArmFull.Functions.HaltOnBreakpointOrWatchpoint _)]
      exact hs.debugQuiet
    descMem := hs.descMem }

theorem fetchReady_fetchAddrSet {pubMem : Nat → Prop} {s : State}
    (hF : IsaWitness.Release.TwoRun.FetchReady pubMem s) :
    IsaWitness.Release.TwoRun.FetchReady pubMem { s with regs := fetchAddrSet s.regs } := by
  have e : ({ { s with regs := fetchAddrSet s.regs } with
      regs := fetchInstrRegs (fetchAddrSet s.regs) none } : State) =
      { ({ s with regs := fetchInstrRegs s.regs none } : State) with
        regs := fetchAddrSet (fetchInstrRegs s.regs none) } := rfl
  refine {
    aligned := hF.aligned
    a64 := hF.a64
    legal := hF.legal
    el0 := hF.el0
    no32 := hF.no32
    secValid := hF.secValid
    nonSecure := hF.nonSecure
    ssOff := hF.ssOff
    mdeOff := hF.mdeOff
    hdeOff := hF.hdeOff
    tlbOff := hF.tlbOff
    rmeOff := hF.rmeOff
    lse2On := hF.lse2On
    tables := fun va c acc hc => hF.tables va c acc (by
      rw [← cfgAt_fetchAddr { s with regs := fetchInstrRegs s.regs none } va, ← e]; exact hc)
    inScope := by
      obtain ⟨acc, c, pa, upd, hacc, hty, hreg, hI, htr, hbytes⟩ := hF.inScope
      refine ⟨acc, c, pa, upd, (ifetchAcc_fetchAddr s).trans hacc, hty, hreg, ?_, htr, hbytes⟩
      rw [e]; exact inScope_fetchAddr hI }

end CertiFFI.Card.Rules.Release.TwoRun.FetchPre
end
