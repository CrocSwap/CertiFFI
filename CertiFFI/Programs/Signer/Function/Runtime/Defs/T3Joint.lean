/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.OS.MemLink.Interface
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.T3Seal

@[expose] public noncomputable section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Runtime.T3
open CertiFFI.Card.OS.MemLink
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy
open OSWitness.Deploy.MemLink OSWitness.Linux IsaWitness.Std.UserView
open IsaWitness.Std (State)

/-- Concrete data for the branch reaching the first return from v1_seal. -/
structure Hit where
  x : RealRun
  proj : CycleProj
  pos : Nat
  atSeal : CycleObs
  bits : Nat
  launch : State
  k0 : LinuxK
  ys : List State
  kp : List LinuxK
  kS : LinuxK
  seq : List RunStep
  ks : List LinuxK

/-- One actual EL0 cycle at an entry on this suffix, including the environment
segment and the view index used by the card's body. -/
def Exercise (a : Setup) (h : Hit) : Prop :=
  let s := h.atSeal.start
  let m := a.r.main
  ∃ i e t k k' a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret,
    sufPrev m s h.seq i = some e ∧ e.regs.PSTATE.EL = 0#2 ∧
    CardEntryU a0 a1 a2 a3 b0 b1 b2 b3 (a.image.base a.r.base) pa pb ret
      a.r.base a.image.img (userSide e) ∧ pa ≠ pb ∧
    (∀ va, InFc (a.image.base a.r.base) pa pb va → SignerFootprint a.r va) ∧
    Sealed a.r.base a.image.sealOff (userSide e) ∧
    InWindowS m s h.seq i ret (i + 1) ∧ SegStart m h.seq h.ks i k ∧
    SegEnds m s h.seq h.ks i k e k' e ∧
    (threadStates h.seq m)[i]? = some t ∧ SailCycleV42 Rat e t ∧
    t.regs.PSTATE.EL = 0#2 ∧ Replay e ∧ Replay t ∧
    ∃ j st, h.seq[j]? = some st ∧ st.kind = .cycle ∧ st.n = m ∧
      ownIdx m h.seq j = i ∧ st.pre = e ∧ st.post = t

/-- The same setup, deployment and projection for BOTH executions. -/
structure Pair where
  a : Setup
  n : Never
  h : Hit

namespace Pair
variable (p : Pair)

def E (x : RealRun) : Prop := x = p.h.x ∨ x = p.n.run p.a
abbrev D := p.a.deploy p.E
def P := insertN p.h.proj (p.n.run p.a) p.n.obs
def marker := p.a.image.sealRet p.a.r.base
def entry := p.a.r.base + BitVec.ofNat 64 Facts.entryOff

/-- Non-launched component. V1 names the card deployment family. The pinned
signer image is v2. Both targets keep the deployment configuration and control
bits. Only the launched target binds the file image on this arm. -/
def ComponentLaunch (ys : List State) : Prop :=
  prevState p.h.x p.a.r.main ys 0 = some p.h.launch ∧
  LaunchCfgK (V1.v1LaunchCfg p.a.path p.a.fp) p.h.k0 (p.a.r.tidOf p.a.r.main) ∧
  Replay p.h.launch

/-- Evidence at the sealed arm with a nonempty prefix.
The suffix start and all the view fields are data, shared with the recorded run. -/
def Reached : Prop :=
  -- Recording and first hit
  ((SingleThread p.a.r.main p.h.x) ∧
   (TraceOK p.a p.h.x p.h.proj) ∧
   (FirstAt p.P p.marker p.h.x p.h.pos) ∧
   (p.P.obs p.h.x p.h.pos = some p.h.atSeal) ∧
   (0 < p.h.pos) ∧
   (∃ c, p.P.obs p.h.x 0 = some c ∧ c.start = p.h.launch)) ∧
  -- Launch prefix ending at the selected return
  (p.ComponentLaunch p.h.ys ∧
   (PrefixView p.a.r.os Rat p.D p.a.r.tidOf p.a.r.main p.h.x
    p.h.atSeal.start p.h.k0 p.h.ys p.h.kp) ∧
   (p.h.ys ≠ []) ∧
   (p.h.kp.getLast? = some p.h.kS) ∧
   (p.h.ys.length + (threadStates p.h.seq p.a.r.main).length =
    (p.h.x.states p.a.r.main).length) ∧
   (∀ i s, i < p.h.ys.length → prevState p.h.x p.a.r.main p.h.ys i = some s →
    ¬ Sealed p.a.r.base p.a.image.sealOff (userSide s))) ∧
  -- Seal-time facts and trusted body
  ((sealedK p.a.r p.h.kS) ∧
   (dimensions p.a.r p.h.bits p.h.atSeal.start) ∧
   (SealAlloc (layout p.a.r p.h.bits) (userSide p.h.atSeal.start)) ∧
     (Replay p.h.atSeal.start) ∧
   (TrustBodyRun p.a.r.vvar p.a.r.vdso p.a.r.fa p.a.r.tidOf p.a.r.main
    (p.a.image.F p.a.r.base) (p.a.image.base p.a.r.base) p.a.r.base p.a.image.img
    p.a.image.sealOff p.h.atSeal.start p.h.seq p.h.ks)) ∧
  -- Recorded suffix, output and cycle exercise
  ((SeqRunKFromWith p.a.r.os Rat p.D p.a.r.tidOf
    (RecordedFrom p.P p.h.x p.h.pos) p.a.r.main p.h.atSeal.start p.h.kS p.h.seq p.h.ks) ∧
   ((threadStates p.h.seq p.a.r.main).map userSide <:+
    (p.h.x.states p.a.r.main).map userSide) ∧
   (∃ kf, p.h.ks.getLast? = some kf ∧ p.a.r.os.Output kf = p.h.x.output) ∧
   (Exercise p.a p.h))

/-- The component target only. The never-sealed run retains its real image pin. -/
def Component : Prop :=
  (p.n.OK p.a) ∧
  (p.Reached) ∧
  (C2At p.a.r.os p.D p.a.chip p.P)

/-- The launched target always requires the file image at the sealed run's
own launch state. The other arm's pin is part of Never.OK. -/
def Joint : Prop := p.Component ∧ ImageAtLaunch p.a.r p.h.k0 p.h.launch

end Pair

/-- D2470 non-launched component witness target only. -/
def ComponentWitness : Prop := ∃ p : Pair, p.Component

/-- D2469 T3 target. The implications out of Joint alone do not inhabit this type. -/
def Witness : Prop := ∃ p : Pair, p.Joint

end CertiFFI.Programs.Signer.Runtime.T3
