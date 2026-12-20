/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Cards

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard OSWitness.Standard.SealStep OSWitness.Deploy.MemLink
open OSWitness.Standard.SealHardware IsaWitness.Std.MemModel
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open CertiFFI.Card.Interrupt IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std (State)
set_option autoImplicit false
set_option maxRecDepth 40000

/-- Physical observations and the OS restoration instance. The kernel
action and atomic source come directly from Y on that same step. -/
structure Physical (r : LaunchRecord) (D : DeploymentConstraints r.os) (M : RealSys)
    (C : ChipMemConfig) (s : State) : Prop where
  shape : AdequateShape r.main M
  isa : AdequateIsa Rat M
  labels : ∀ k st c src l, M.step k st (some c,src) l → src = .user
  c2 : RealC2 M C
  single : ∀ k st c src l, M.step k st (some c,src) l → c.trace.singleThreaded
  y : ∀ k st src l, M.step k st (none,src) l →
    EntryY.Atomic r.vvar r.vdso r.fa Rat D r.tidOf r.main
      (TagClosed (SignerFootprint r)) (entryControls (MachineProfile s)) k st src l

variable {r : LaunchRecord} {D : DeploymentConstraints r.os} {M : RealSys}
  {C : ChipMemConfig} {s : State}

theorem Physical.observations (h : Physical r D M C s) :
    AdequateObs r.vvar r.vdso r.fa Rat D r.tidOf M := by
  intro k st o src l step
  cases o with
  | none =>
    have y := h.y _ _ _ _ step
    refine ⟨⟨fun e => (Bool.false_ne_true e).elim,fun e => ?_⟩,y.source⟩
    subst src
    exact False.elim y.interrupt
  | some c =>
    obtain ⟨_,kind,_,_,pre,post,eq⟩ := h.shape _ _ _ _ _ step
    rw [h.labels _ _ _ _ _ step]
    exact ⟨⟨fun _ => rfl,fun _ => rfl⟩,kind,eq,pre,post⟩

theorem Physical.live (h : Physical r D M C s)
    (hTop : EL0.ZP EL0.EL0 EL0.TT
      (ArmFull.Functions.__TopLevel (real := Rat) () : IsaWitness.Std.Kit.Closure.M Unit))
    (origins : ∀ c, PointwiseHwISAC Rat c → entryControls (MachineProfile s) c.start →
      WalkDisj.ReadDescDisj c.start → TraceOrigins c.start c) :
    Live r D M C s :=
  inputsOfY h.shape h.isa (fun _ _ _ _ step => (h.y _ _ _ _ step).action)
    h.observations h.c2 h.single hTop (fun _ p => p.replay.2.2.1) origins h.y

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
