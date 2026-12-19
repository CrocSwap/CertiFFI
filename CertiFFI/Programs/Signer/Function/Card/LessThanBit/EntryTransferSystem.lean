/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferWalk
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferPhases
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformReady
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformControl
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.ImageParams

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open IsaWitness.Chip IsaWitness.Chip.GB10 ArmFull.Functions
open OSWitness.Contract EntryPlatform
set_option autoImplicit false

/-- B2 system assembly at an initialized boundary. Use the same PE match for
host, chip, user, scope and encoding, and the same fetch for EL0 and width
of the translation. The signed image and the deployment still have to supply
the inputs at the selected state. No predecessor or residency is inferred. -/
theorem at_initial {base pa pb : BitVec 64} {s : State}
    (pe : Fin gb10.peCount) (cpu : CoreMatches (gb10.core pe) s.regs)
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
    {c : Translate.Cfg} {acc : AccessDescriptor}
    (fetch : ifetchAcc s = some acc) (scope : Translate.InScope s s.regs._PC acc c)
    (opcode : Register.__emulator_termination_opcode.get s.regs = none)
    (tlb : Register.__tlb_enabled.get s.regs = false)
    (last : ThisInstrA64 s.regs) (pending : Register.BTypeNext.get s.regs = 0#2)
    (width : s.regs.PSTATE.nRW = 0#1) (branch : BttNotReset s.regs)
    (legal : (userSide s).regs.il = 0#1)
    (os : IsaWitness.Std.Release.OsMaintainedPremises (seeReset s))
    (rdd : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s))
    (leafA : ∀ i < 32, (Translate.el0ReadByte? (seeReset s) (pa + 8 + BitVec.ofNat 64 i)).isSome →
      IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) (pa + 8 + BitVec.ofNat 64 i))
    (leafB : ∀ i < 32, (Translate.el0ReadByte? (seeReset s) (pb + 8 + BitVec.ofNat 64 i)).isSome →
      IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) (pb + 8 + BitVec.ofNat 64 i)) :
    CardEntryS base pa pb s := by
  have matched := selectedMatch (s := s) pe cpu sve
  have host := hostAt (s := s) matched scope.execEL0 fw.ns e2h tge irq
  have user := userAt (s := s) matched hb hw hc
  obtain ⟨cfg, cfg0⟩ := scopeAt matched controls fetch scope
  obtain ⟨run, next, enc⟩ := initial matched last pending scope.execEL0 width user branch legal
  have emu := (IsaWitness.Cycle.Export.ModelEmulator.atEntry s).mpr opcode
  exact (cardEntryS_iff base pa pb s).mpr ⟨chipAt (s := s) pe cpu sve fw counts,
    rdd, leafA, leafB, walks_of_ram os.dataBacked base, host, os, run, cfg, emu, user, cfg0, next, tlb, enc⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransfer
