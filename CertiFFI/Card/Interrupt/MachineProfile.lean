/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.EarlyFetch
public import CertiFFI.Card.Interrupt.ActualPrefix

@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle
open IsaWitness.ModelIface.Model IsaWitness.Std.SveV1
open IsaWitness.Release.Export.TwoRunReachExec
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open ArmFull ArmFull.Functions
attribute [local instance] SveV1Closed.modelFacts_ForArch SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 40000

structure MachineProfile (entry s : State) : Prop where
  replay : ReplayProfile entry s
  early : EarlyControls (resetSeeV42 s)
  backing : DataMemoryBacked (resetSeeV42 s)
  memory : Mem.Store.MemPremises (resetSeeV42 s)

variable {entry s : State} {P : VA → Prop} {l : LinuxK} {w : BitVec 32}

theorem Start.btype {P : VA → Prop} {k l : OSWitness.Linux.LinuxK} {p : RunStep} {s : State}
    (start : Start P k p l s) (el : s.regs.PSTATE.EL = 0#2)
    (ref : p.pre.regs.PSTATE.EL = 0#2) : s.regs.PSTATE.BTYPE = p.pre.regs.PSTATE.BTYPE := by
  have h := congrArg (fun x : OSWitness.Machine.UserRegs => x.btype) start.regs.symm
  simpa only [OSWitness.Machine.userRegs,el,ref,beq_self_eq_true,↓reduceIte] using h

theorem MachineProfile.host (h : MachineProfile entry s) (v : VA) (c : Cfg)
    (cfg : cfgAt (resetSeeV42 s) v = some c) : c.regime = .Regime_EL20 :=
  h.replay.2.2.2.1 v c (((WalkFrame.reset s).cfg v).symm.trans cfg)

theorem MachineProfile.interrupt (h : MachineProfile entry s)
    (bt : s.regs.PSTATE.BTYPE = 0#2) : InterruptReady (resetSeeV42 s) := by
  obtain ⟨c,cfg⟩ := Option.isSome_iff_exists.mp (h.backing.cfg 0)
  exact h.early.interrupt bt cfg (h.host _ _ cfg)

theorem MachineProfile.stage (h : MachineProfile entry s)
    (onAtEntry : _get_SCTLR_EL2_Type_M (Register.SCTLR_EL2.get entry.regs) = 1#1) :
    _get_SCTLR_EL2_Type_M (Register.SCTLR_EL2.get s.regs) = 1#1 := by
  have e := congrArg Register.SCTLR_EL2.get
    (h.replay.1.fields (.bBitVec_64 .SCTLR_EL2) (by decide +kernel))
  have eq : Register.SCTLR_EL2.get (resetSeeV42 s).regs =
      Register.SCTLR_EL2.get entry.regs := by simpa [Loc.copy] using e
  change _get_SCTLR_EL2_Type_M (Register.SCTLR_EL2.get (resetSeeV42 s).regs) = _
  rw [eq,onAtEntry]

theorem MachineProfile.fetch (h : MachineProfile entry s)
    (access : EntryY.AccessOK (TagClosed P) l s)
    (aligned : s.regs._PC.toNat % 4 = 0)
    (code : ∀ i < 4, P (s.regs._PC + BitVec.ofNat 64 i))
    (clean : ∀ c, cfgAt (resetSeeV42 s) (resetSeeV42 s).regs._PC = some c →
      (translate c (memOf (resetSeeV42 s)) IsaWitness.Std.UserView.fetchAccess
        (resetSeeV42 s).regs._PC).residuals = []) : FetchReadyAt (resetSeeV42 s) := by
  have f := WalkFrame.reset s
  have m : Mapping P s (resetSeeV42 s) :=
    ⟨f.read,f.fetch,f.write,fun _ _ _ tr => h.replay.2.2.1.low tr,
      fun _ _ _ mp dev => f.mapped mp dev,fun _ q _ _ => f.present q,
      fun _ _ _ _ diff => (diff rfl).elim,f.tables access.tables⟩
  exact h.early.fetchAt h.backing h.memory h.host
    clean aligned (m.preserve access) code

end CertiFFI.Card.Interrupt
end
