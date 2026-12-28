/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.CtSign.Inside.Again
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.CtSign.Inside.Tables

/-! The registers at the interrupted instruction, in the form that the return was computed for. -/

open IsaWitness.Release.Export.S3RebuildCfg (pstate_IL_of_agree rebuildLocs)
open IsaWitness.Release.Export.CycleKeepsUser (agree_comp agree_seeReset)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Inside
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts (agree_symm agree_of_frames)
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Entry.Interrupted
open CertiFFI.Card.Interrupt.Entry.Interrupted.AfterReturn
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open CertiFFI.Programs.Signer.Runtime.Seal CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Inside.HandlerRun (userR landed spsr)
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers SveV1.stepSupplier
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

variable (i : Fin 2) {f : BitVec 4} {pc : BitVec 64} {x t : State}

theorem flip {ls : List Loc} {a b : Regs} (h : Agree ls a b) : Agree ls b a := fun l hl =>
  agree_symm (l := l) (fun k hk => by rw [List.mem_singleton] at hk; subst hk; exact h k hl) l (.head _)

def withSp (v : BitVec 64) (r : Regs) : Regs := { r with SP_EL0 := v }
def withFs (v : BitVec 64) (r : Regs) : Regs := { r with FPSR := v }
def withFlags (f : BitVec 4) (r : Regs) : Regs := { r with PSTATE := { r.PSTATE with
  N := Sail.BitVec.extractLsb f 3 3
  Z := Sail.BitVec.extractLsb f 2 2
  C := Sail.BitVec.extractLsb f 1 1
  V := Sail.BitVec.extractLsb f 0 0 } }
def withSsbs (v : BitVec 1) (r : Regs) : Regs := { r with PSTATE := { r.PSTATE with SSBS := v } }

/-- The form differs from the registers at the entry only in what a program can see. -/
theorem edited (f : BitVec 4) (g : Vector (BitVec 64) 31) (sp fs pc : BitVec 64) :
    Agree AfterReturn.kept (start i).regs (userR f g sp fs pc) := by
  have e : userR f g sp fs pc =
      withFlags f (withSsbs 0#1 (withFs fs (withSp sp (Callees.editRegs (start i).regs pc g)))) := by
    rw [regs0]; rfl
  rw [e]
  refine agree_comp (Callees.agree_edit (ls := AfterReturn.kept) _ pc g (by decide +kernel) (by decide +kernel)) ?_
  refine agree_comp (one (l := .field .SP_EL0) (g := withSp sp) (by intro r; rfl) (by decide +kernel) _) ?_
  refine agree_comp (one (l := .field .FPSR) (g := withFs fs) (by intro r; rfl) (by decide +kernel) _) ?_
  refine agree_comp (one (l := .pstate .SSBS) (g := withSsbs 0#1) (by intro r; rfl) (by decide +kernel) _) ?_
  exact one (l := .nzcv) (g := withFlags f) (by intro r; rfl) (by decide +kernel) _

/-- What is known of a state that the program reached from its entry without an interrupt. -/
structure Reached (f : BitVec 4) (pc : BitVec 64) (x : State) : Prop where
  agree : Agree rebuildLocs (start i).regs x.regs
  profile : MachineProfile (start i) x
  extra : ExtraKeptNoDitSsbs (start i).regs x.regs
  vec : ∀ r : Fin 32, (x.regs._Z[r]).extractLsb' 0 128 = ((start i).regs._Z[r]).extractLsb' 0 128
  at_ : x.regs._PC = pc
  dit : x.regs.PSTATE.DIT = 1#1
  ssbs : x.regs.PSTATE.SSBS = 0#1
  btype : x.regs.PSTATE.BTYPE = 0#2
  n : x.regs.PSTATE.N = Sail.BitVec.extractLsb f 3 3
  z : x.regs.PSTATE.Z = Sail.BitVec.extractLsb f 2 2
  c : x.regs.PSTATE.C = Sail.BitVec.extractLsb f 1 1
  v : x.regs.PSTATE.V = Sail.BitVec.extractLsb f 0 0

/-- The registers the return goes to. -/
abbrev form (f : BitVec 4) (pc : BitVec 64) (x : State) : Regs :=
  userR f x.regs.gpr x.regs.SP_EL0 x.regs.FPSR pc

theorem Reached.el (h : Reached i f pc x) : x.regs.PSTATE.EL = 0#2 := h.profile.early.ready.el0

theorem Reached.kept (h : Reached i f pc x) : Agree AfterReturn.kept (start i).regs x.regs := by
  have tp : Agree templateFields x.regs (start i).regs :=
    agree_comp (agree_seeReset (by decide +kernel) x) h.profile.replay.1.fields
  intro l hl
  rcases List.mem_append.mp hl with m | m
  · exact h.agree l m
  · exact flip tp l m

theorem Reached.base (h : Reached i f pc x) : Base x (form f pc x) := by
  have r0 := regs0 i
  have pipe : debugPipe x.regs = debugPipe (start i).regs := h.profile.replay.1.debug
  have il : (start i).regs.PSTATE.IL = x.regs.PSTATE.IL := pstate_IL_of_agree h.agree
  refine ⟨agree_comp (flip (h.kept i)) (edited i _ _ _ _ _), ?_, ?_, rfl, ?_⟩
  · have vec : ∀ r : Fin 32, ((form f pc x)._Z[r]).extractLsb' 0 128 = (x.regs._Z[r]).extractLsb' 0 128 := by
      intro r; rw [h.vec r, r0]; rfl
    have fc : (form f pc x).FPCR = x.regs.FPCR := by rw [h.extra.1, r0]; rfl
    have rw' : (form f pc x).bank_BitVec_64 .TPIDR_EL0 = x.regs.bank_BitVec_64 .TPIDR_EL0 := by
      rw [h.extra.2.1, r0]; rfl
    have ro : (form f pc x).bank_BitVec_64 .TPIDRRO_EL0 = x.regs.bank_BitVec_64 .TPIDRRO_EL0 := by
      rw [h.extra.2.2, r0]; rfl
    have pn : (form f pc x).PSTATE.N = x.regs.PSTATE.N := by rw [h.n]; rfl
    have pz : (form f pc x).PSTATE.Z = x.regs.PSTATE.Z := by rw [h.z]; rfl
    have pC : (form f pc x).PSTATE.C = x.regs.PSTATE.C := by rw [h.c]; rfl
    have pv : (form f pc x).PSTATE.V = x.regs.PSTATE.V := by rw [h.v]; rfl
    have pil : (form f pc x).PSTATE.IL = x.regs.PSTATE.IL := by rw [← il, r0]; rfl
    have pd : (form f pc x).PSTATE.DIT = x.regs.PSTATE.DIT := by rw [h.dit]; rfl
    have ps : (form f pc x).PSTATE.SSBS = x.regs.PSTATE.SSBS := by rw [h.ssbs]; rfl
    have pb : (form f pc x).PSTATE.BTYPE = x.regs.PSTATE.BTYPE := by rw [h.btype]; rfl
    have pe : (form f pc x).PSTATE.EL = 0#2 := rfl
    have at' : (form f pc x)._PC = x.regs._PC := by rw [h.at_]; rfl
    have gp : (form f pc x).gpr = x.regs.gpr := rfl
    have sp : (form f pc x).SP_EL0 = x.regs.SP_EL0 := rfl
    have fs : (form f pc x).FPSR = x.regs.FPSR := rfl
    simp only [OSWitness.Machine.userRegs, IsaWitness.Std.UserView.projRegs, pe, h.el i,
      beq_self_eq_true, ite_true, vec, fc, rw', ro, pn, pz, pC, pv, pil, pd, ps, pb, at', gp, sp, fs]
  · rw [pipe, r0]; rfl
  · have z : _get_PMBLIMITR_EL1_Type_E ((initial .ctKernel ∅).regs.bank_BitVec_64 .PMBLIMITR_EL1) = 0#1 := by
      decide +kernel
    unfold MemModel.Bridge.EL0.SpeOff MemModel.Bridge.EL0.speKey
    exact z

/-- The return to the interrupted instruction leaves what a program can see, and is ready for the
next interrupt. -/
theorem Reached.landing (h : Reached i f pc x) (regs : t.regs = landed f x.regs.gpr x.regs.SP_EL0 x.regs.FPSR pc)
    (mem : t.mem = x.mem) :
    Returned x t ∧ Sees (form f pc x) t.regs ∧ Register.__GIC_Pending.get t.regs = none ∧
      Register.__tlb_enabled.get t.regs = false := by
  have w : t.regs = written (form f pc x) pc (spsr f) (form f pc x).SP_EL2 (debugPipe (form f pc x)) := by
    rw [regs, landed]
  obtain ⟨r, see⟩ := Returned.ofList mem (Subsingleton.elim _ _) (h.base i) w
  have p : Register.__GIC_Pending.get (initial .ctKernel ∅).regs = none := by decide +kernel
  have l : Register.__tlb_enabled.get (initial .ctKernel ∅).regs = false := by decide +kernel
  obtain ⟨a, b, _⟩ := Comparator.Landed.written_quiet
    (form f pc x) pc (spsr f) (form f pc x).SP_EL2 (debugPipe (form f pc x))
  exact ⟨r, see, by rw [w, a]; exact p, by rw [w, b]; exact l⟩

/-- The state after the return has again the registers of the form. -/
theorem Reached.again (h : Reached i f pc x) (regs : t.regs = landed f x.regs.gpr x.regs.SP_EL0 x.regs.FPSR pc)
    (mem : t.mem = x.mem) : Reached i f pc t := by
  obtain ⟨r, see, _, _⟩ := h.landing i regs mem
  have r0 := regs0 i
  have ps := see.ps
  refine ⟨agree_comp h.agree r.rebuild, r.profile h.profile, ⟨?_, ?_, ?_⟩, ?_, see.pc, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [see.fc, r0]; rfl
  · rw [see.rw, r0]; rfl
  · rw [see.ro, r0]; rfl
  · intro n; rw [see.z, r0]; rfl
  all_goals rw [ps]
  all_goals rfl

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Inside
end
