/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.ReadAlias
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Actual
public import OSWitness.Standard.V1EntryY
public import IsaWitness.Std.MemModel.Bridge.EL0.Export

/-! The Y work set covers aliases of P. Keep the observed-cycle controls
separate from the restoration guarantee for kernel transitions. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard OSWitness.Standard.SealStep OSWitness.Deploy.MemLink
open OSWitness.Standard.V1ProcessFrame (Source)
open OSWitness.Standard.SealHardware IsaWitness.Std.MemModel
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open IsaWitness.Std (State)
open IsaWitness.Std.MemModel.Bridge
set_option autoImplicit false

def entryControls (profile : State → Prop) (s : State) : Prop :=
  EL0.EL0 s ∧ profile s

def entryConfig (r : LaunchRecord) (P : VA → Prop) (profile : State → Prop) :=
  EntryY.Config (TagClosed P) (r.tidOf r.main) (entryControls profile)

variable {r : LaunchRecord} {D : DeploymentConstraints r.os} {P : VA → Prop}
  {profile : State → Prop} {k l : LinuxK} {st : RunStep} {src : Source}

theorem restoreOfY (y : EntryY.Atomic r.vvar r.vdso r.fa Rat D r.tidOf r.main
    (TagClosed P) (entryControls profile) k st src l) :
    Restores P (entryConfig r P profile) k st src l :=
  ⟨⟨y.restores.kept.regs, y.restores.kept.bytes⟩, y.restores.wake, y.restores.config⟩

theorem controlsAtReturn (y : EntryY.Atomic r.vvar r.vdso r.fa Rat D r.tidOf r.main
    (TagClosed P) (entryControls profile) k st src l) (el : st.post.regs.PSTATE.EL = 0#2) :
    EL0.EL0 st.post ∧ profile st.post := by
  have c := y.restores.config
  unfold EntryY.Config at c
  rw [ite_eq_left el] at c
  exact c.1


/-- The same pre-state supplies the EL0 control projections and the
descriptor separation proof. The origins are for this edge's event log. -/
theorem inputsOfY {M : RealSys} {C : ChipMemConfig}
    (shape : AdequateShape r.main M) (isa : AdequateIsa Rat M)
    (kernel : AdequateKernel r.vvar r.vdso r.fa Rat D r.tidOf r.main M)
    (source : AdequateObs r.vvar r.vdso r.fa Rat D r.tidOf M)
    (c2 : RealC2 M C)
    (single : ∀ k st c src l, M.step k st (some c,src) l → c.trace.singleThreaded)
    (hTop : EL0.ZP EL0.EL0 EL0.TT
      (ArmFull.Functions.__TopLevel (real := Rat) () : IsaWitness.Std.Kit.Closure.M Unit))
    (upper : ∀ s, profile s → CertiFFI.Card.Interrupt.UpperBlocked s)
    (origins : ∀ c, PointwiseHwISAC Rat c → entryControls profile c.start →
      WalkDisj.ReadDescDisj c.start → TraceOrigins c.start c)
    (y : ∀ k st src l, M.step k st (none,src) l →
      EntryY.Atomic r.vvar r.vdso r.fa Rat D r.tidOf r.main
        (TagClosed P) (entryControls profile) k st src l) :
    Inputs r D M C P (entryConfig r P profile) := by
  refine ⟨shape,isa,kernel,source,c2,single,hTop,?_,fun _ _ _ _ step => restoreOfY (y _ _ _ _ step)⟩
  intro k st c src l step cfg
  obtain ⟨_,kind,_,label,el,_,_⟩ := shape _ _ _ _ _ step
  unfold entryConfig EntryY.Config at cfg
  rw [ite_eq_left el] at cfg
  obtain ⟨ctl,access⟩ := cfg
  have disj : WalkDisj.ReadDescDisj st.pre := by
    intro x y d pa tr read
    have lo := (upper _ ctl.2).low (v := x) (p := pa) (.inl read)
    exact access.tables x pa lo (.inl read) y d tr ⟨false,true,false,true⟩
  refine ⟨⟨ctl.1.2.1,ctl.1.2.2.1,ctl.1.2.2.2⟩,disj,?_⟩
  unfold OSWitness.Standard.V1ProcessFrame.Label at label
  rw [kind] at label
  obtain ⟨b,eq,start,_⟩ := label
  cases eq
  rw [start] at ctl disj ⊢
  exact origins _ (isa _ _ _ _ _ step) ctl disj

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
