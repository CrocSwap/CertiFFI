/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.T3Joint
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.T3Join

public section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Runtime.T3
open CertiFFI.Generic.Card.LessThanBit
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy
open OSWitness.Deploy.MemLink OSWitness.Linux IsaWitness.Std.UserView
open IsaWitness.Std (State)

namespace Pair
variable {p : Pair}

theorem Joint.hit (w : p.Joint) : sealPos p.P p.marker p.h.x = some p.h.pos :=
  sealPos_eq_some_iff.mpr w.2.1.1.2.2.1

theorem Joint.miss (w : p.Joint) : sealPos p.P p.marker (p.n.run p.a) = none :=
  w.1.2.2.1.none p.h.proj (p.n.run p.a)

theorem Joint.distinct (w : p.Joint) : p.h.x ≠ p.n.run p.a := by
  intro he
  have hh := w.hit
  rw [he, w.miss] at hh
  contradiction

theorem Joint.conditions (w : p.Joint) :
    RunConditions Rat p.D p.a.r.main p.a.image p.a.r.base p.a.chip p.P :=
  by
    obtain ⟨single, trace, first, _⟩ := w.2.1.1
    exact w.1.conditions w.distinct trace single w.2.2 ⟨_, first⟩

theorem Joint.link (w : p.Joint)
    {Start : RealRun → State → LinuxK → List RunStep → List LinuxK → Prop}
    (h : Start p.h.x p.h.atSeal.start p.h.kS p.h.seq p.h.ks) :
    TrustLinkFrom p.a.r.os Rat p.D p.a.r.tidOf p.P p.a.r.main (sealPos p.P p.marker) Start := by
  intro x hx j c hj hc _
  change p.E x at hx
  rcases hx with hx | hx <;> subst x
  · have eq := Option.some.inj (hj.symm.trans w.hit)
    subst j
    obtain ⟨_, _, _, obs, _⟩ := w.2.1.1
    have ce := Option.some.inj (hc.symm.trans obs)
    subst c
    obtain ⟨run, suffix, ⟨kf, last, out⟩, _⟩ := w.2.1.2.2.2
    exact ⟨_, _, _, kf, h, run, suffix, last, out⟩
  · rw [w.miss] at hj
    contradiction

theorem Reached.start (g : p.Reached) :
    StartSealL p.a.r.vvar p.a.r.vdso p.a.r.fa Rat p.D p.a.r.tidOf p.a.r.main
      (p.a.image.F p.a.r.base) (p.a.image.base p.a.r.base) p.a.r.base p.a.image.img
      p.a.image.sealOff (sealedK p.a.r) (layout p.a.r p.h.bits) p.entry (ImageAtLaunch p.a.r)
      p.h.x p.h.atSeal.start p.h.kS p.h.seq p.h.ks :=
  by
    obtain ⟨_, ⟨pin, pre, _, last, len, guard⟩, ⟨kernel, _, alloc, _, body⟩, _⟩ := g
    exact ⟨kernel, alloc, ⟨_, _, _, pre, last, len, guard, pin.pin _⟩, body⟩

theorem Joint.launched (w : p.Joint) :
    RunTrustL Rat p.D p.a.r.tidOf p.a.r.main p.a.image p.a.r.base p.a.chip p.P
      (sealedK p.a.r) (layout p.a.r p.h.bits) p.entry (ImageAtLaunch p.a.r) := by
  refine ⟨w.conditions, w.link w.2.1.start, ?_⟩
  intro x hx none
  change p.E x at hx
  rcases hx with hx | hx <;> subst x
  · exact absurd w.hit (by unfold marker; rw [none]; simp)
  · exact ⟨_, _, _, w.1.pre p.E⟩

theorem Joint.component (w : p.Joint) :
    RunTrust Rat p.D p.a.r.tidOf p.a.r.main p.a.image p.a.r.base p.a.chip p.P
      (sealedK p.a.r) (layout p.a.r p.h.bits) := by
  refine ⟨w.conditions, w.link (startSeal_of_L w.2.1.start), ?_⟩
  intro x hx none
  obtain ⟨k, ys, ks, view, _⟩ := w.launched.preNone x hx none
  exact ⟨k, ys, ks, view⟩

end Pair

end CertiFFI.Programs.Signer.Runtime.T3
