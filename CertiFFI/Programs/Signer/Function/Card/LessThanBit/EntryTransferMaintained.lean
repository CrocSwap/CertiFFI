/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferFetch
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferPhases
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformControl

public import CertiFFI.Programs.Signer.Function.Card.ContractC5

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open IsaWitness.Chip IsaWitness.Chip.GB10 ArmFull.Functions
open OSWitness.Contract OSWitness.Linux OSWitness.Deploy EntryPlatform
open CertiFFI.Programs.Signer.Function.Deploy
set_option autoImplicit false

/-- L41 at a Linux resume endpoint. Use the very same PE for the placement,
on-core and processor match checks. Its abstract OS id view cannot replace
the match. Recover the OS facts and the fresh fetch from the endpoint.
No reachability or instruction-latch initialization follows from resumeInv. -/
theorem sys_at_resume {vvar vdso : OSWitness.Machine.VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
    (D : DeploymentConstraints (linuxOS vvar vdso fa))
    {s : State} {k : LinuxK} {tid : Nat} (inv : linuxResumeInv s k tid)
    (quiet : D.observers.Quiet s) (pe : Fin gb10.peCount)
    (placed : pe.val ∈ D.placement.cpus) (here : D.chip.onCore pe.val s)
    (cpu : CoreMatches (gb10.core pe) s.regs)
    (sve : Register.__max_implemented_sveveclen.get s.regs = 128)
    (fw : EntryFirmware s.regs) (counts : CensusReady s.regs)
    (e2h : _get_HCR_EL2_Type_E2H (Register.HCR_EL2.get s.regs) = 1#1)
    (tge : _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) = 1#1)
    (irq : _get_SCR_EL3_Type_IRQ (Register.SCR_EL3.get s.regs) = 0#1)
    (hb : Register.NUM_BREAKPOINTS.get s.regs = (debugResources.breakpoints : Int))
    (hw : Register.NUM_WATCHPOINTS.get s.regs = (debugResources.watchpoints : Int))
    (hc : Register.__num_ctx_breakpoints.get s.regs =
      (debugResources.contextAwareBreakpoints : Int))
    (controls : IsaWitness.Release.EntryScopeFields s)
    (opcode : Register.__emulator_termination_opcode.get s.regs = none)
    (tlb : Register.__tlb_enabled.get s.regs = false)
    (last : ThisInstrA64 s.regs) (pending : Register.BTypeNext.get s.regs = 0#2)
    (branch : BttNotReset s.regs) (legal : (userSide s).regs.il = 0#1)
    (rdd : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)) :
    SysCfgR s ∧ SysCfgM s := by
  obtain ⟨el, width, _⟩ := inv.1
  have matched := selectedMatch (s := s) pe cpu sve
  have host := hostAt (s := s) matched el fw.ns e2h tge irq
  have user := userAt (s := s) matched hb hw hc
  have cfg := IsaWitness.Release.entryScope s matched controls
  have chip := chipAt (s := s) pe cpu sve fw counts
  obtain ⟨run, next, enc⟩ := initial matched last pending el width user branch legal
  have emu := (IsaWitness.Cycle.Export.ModelEmulator.atEntry s).mpr opcode
  have ctx : Debug.UserCtx s := ⟨el, width, chip.chip.noAArch32Above,
    chip.chip.securityEncoding, chip.chip.aa64el0, chip.chip.census.pmuCounters⟩
  have os := ContractC5.osMaintained_of_resume D (k := k) (tid := tid) inv quiet
    ⟨pe.val, placed, here⟩ opcode ⟨el, width, ctx.noAArch32Above, ctx.aa64el0⟩ ctx
    chip.chip.nonSecure
  exact ContractC5.sysCfg_of_resume D (k := k) (tid := tid) inv quiet
    ⟨pe.val, placed, here⟩ opcode ⟨el, width, ctx.noAArch32Above, ctx.aa64el0⟩ ctx
    chip.chip.nonSecure host chip.chip run cfg emu user (cfg_of_entry chip.chip os run)
    next chip.feat chip.featOff tlb enc rdd

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
