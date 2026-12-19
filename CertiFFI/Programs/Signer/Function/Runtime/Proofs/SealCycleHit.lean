/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.HistoryBody
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.SealCut
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.SealCycleLaunch
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycleJunction
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycleConditions
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.CardImageSigner
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycleStrict
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.HistoryRestore

public section
namespace CertiFFI.Programs.Signer.Runtime.SealCycle
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.SealCycle
open CertiFFI.Programs.Signer.Function.Deploy
open CertiFFI.Card.OS.MemLink
open CertiFFI.Abi (imageStored)
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy OSWitness.Deploy.MemLink
open OSWitness.Linux (LinuxK)
open IsaWitness.Std (State)
open IsaWitness.Std.MemModel (ChipMemConfig)
open IsaWitness.Std.UserView.Abi (View read64)
set_option autoImplicit false

variable {r : LaunchRecord} {D : DeploymentConstraints r.os} {P : CycleProj} {C : ChipMemConfig}
  {k0 kf : LinuxK} {s : State} {x : RealRun} {seq : List RunStep} {ks : List LinuxK}
  {img : CertiFFI.Card.Rules.Std.UserView.Abi.Image}

/-- At a first hit the projected endpoint can be separated from the
raw cycle by environment actions. Test net restoration of the kernel
and memory separately. The strict guard stops before the last own post.
The body follows from checks on that same suffix and its derived view. -/
theorem restoredHit {j n bits : Nat} {t : RunStep} {c : CycleObs} {kS : LinuxK} {v : View}
    (c2 : C2At r.os D C P) (isa : HwISAC r.os Rat D P) (range : CovRange r.os D P)
    (hx : D.Executes x) (launch : LaunchK r.os r.tidOf r.main x k0)
    (run : SeqRunKWith r.os Rat D r.tidOf (Recorded P x) r.main x k0 seq ks)
    (states : (threadStates seq r.main).map userSide = (x.states r.main).map userSide)
    (last : ks.getLast? = some kf) (out : r.os.Output kf = x.output)
    (start : x.start r.main = some s)
    (entry : s.regs._PC = r.base + BitVec.ofNat 64 SignerImage.entryOff)
    (image : ∀ seg ∈ SignerImage.segments, ∀ j, j < seg.2.2.1 →
      let va := r.base + BitVec.ofNat 64 (seg.1 + j)
      let mem := (userSide {s with mem := x.init}).mem va
      ∃ b, imageStored hexByteAt r.base SignerImage.segments va = some b ∧
        (mem = some b ∨ (mem = none ∧ k0.stored va = some b)))
    (hit : sealPos P ((signerImage r img).sealRet r.base) x = some n)
    (obs : P.obs x n = some c)
    (hj : seq[j]? = some t) (kind : t.kind = .cycle) (idx : cycleIdx seq j = n)
    (hk : ks[j]? = some kS)
    (kernel : ∀ m, EnvSeg seq m j →
      (m = 0 ∨ ∃ i u, m = i+1 ∧ seq[i]? = some u ∧ u.env = false) →
      m < j → ks[m]? = ks[j]?)
    (memory : ∀ (m : Nat) (u : RunStep), m < j → seq[m]? = some u →
      u.post.mem ≠ u.pre.mem →
      (∀ (i : Nat) (v : RunStep), m ≤ i → i < j → seq[i]? = some v → v.env = true) →
      ∀ a, endpoint x r.main seq j = some a → a.mem = c.trace.mem)
    (other : ∀ a, endpoint x r.main seq j = some a →
      a.choiceState = c.pre.choiceState ∧ a.choiceOcc = c.pre.choiceOcc ∧
      a.cycleCount = c.pre.cycleCount ∧ a.sailOutput = c.pre.sailOutput ∧ a.events = c.pre.events)
    (before : ∀ (m : Nat) (u : RunStep), m < j → seq[m]? = some u → u.env = false →
      FrameSafe r.base Facts.sealOff (userSide {s with mem := x.init}) ∧
      ∀ (i : Nat) (v : RunStep), i < m → seq[i]? = some v → v.env = false →
        FrameSafe r.base Facts.sealOff (userSide v.post))
    (lower : SealFacts.minBits ≤ bits) (upper : bits ≤ SealFacts.maxBits)
    (width : read64 v (r.base + BitVec.ofNat 64 SealFacts.maxAddressOff) =
      some (BitVec.ofNat 64 (2 ^ bits)))
    (bytes : ∀ a b, v.mem a = some b → (userSide c.start).mem a = some b)
    (scan : T3.Scan.check (T3.layout r bits) v (userSide c.start).regs.tlsRW = true)
    (hseal : SealedK T3.sealLauncher (r.tidOf r.main) kS)
    (checks : T3.SuffixChecks Rat r (signerImage r img) c.start (seq.drop j) (ks.drop j)) :
    c.pc = (signerImage r img).sealRet r.base ∧ T3.dimensions r bits c.start ∧
    StartSealL r.vvar r.vdso r.fa Rat D r.tidOf r.main (SignerFootprint r)
      ((signerImage r img).base r.base) r.base img Facts.sealOff
      (SealedK T3.sealLauncher (r.tidOf r.main)) (T3.layout r bits)
      (r.base + BitVec.ofNat 64 SignerImage.entryOff) (ImageAtLaunch r)
      x c.start kS (seq.drop j) (ks.drop j) ∧
    SeqRunKFromWith r.os Rat D r.tidOf (RecordedFrom P x n) r.main c.start kS
      (seq.drop j) (ks.drop j) ∧
    (threadStates (seq.drop j) r.main).map userSide <:+ (x.states r.main).map userSide ∧
    (ks.drop j).getLast? = some kf ∧ r.os.Output kf = x.output ∧
    ∃ vs, SuffixViewAt r.os Rat D r.tidOf r.main x c.start kS (seq.drop j) (ks.drop j) vs := by
  obtain ⟨b,hb,pre,_⟩ := recorded run hj kind
  rw [idx,obs] at hb
  cases hb
  have stop := prefixEnd (c := c) run launch hj pre memory other
  have cut := History.before_cycle_restored run.1 run.2.2.2.2.1 hj hk kernel
  obtain ⟨_,_,_,_,_,suffix,view,_,_⟩ := History.views_at_cycle launch run
    (fun _ _ recAt => recordedSail c2 isa range hx recAt) states last out hj kind idx obs hk cut stop
  have body := T3.body_of_suffix (r := r) (I := signerImage r img) suffix view
    (by
      rintro _ _ ⟨b, obs, pre, post⟩
      rw [pre, post]
      exact sailCycle_of_memmodel r.os Rat D C P c2 isa range x hx _ b obs)
    (fun _ h => h) checks
  refine T3.start_at_hit (r := r) (I := signerImage r img) launch run
    (fun _ _ recAt => recordedSail c2 isa range hx recAt) states last out hj kind idx hit obs hk
    cut stop lower upper width bytes scan hseal ?_
    (fun kp => (signerPin launch start entry image _ kp).2) body
  apply (strict_iff x j).mpr
  intro m u lt hu _ he
  obtain ⟨initial,posts⟩ := before m u lt hu he
  refine ⟨?_,fun i v lo hv _ env => posts i v lo hv env⟩
  intro w hw
  cases Option.some.inj (start.symm.trans hw)
  exact initial

end CertiFFI.Programs.Signer.Runtime.SealCycle
end
