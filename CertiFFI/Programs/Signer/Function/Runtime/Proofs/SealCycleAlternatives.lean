/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.SealCycleHit
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.SealCycleWhole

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
open IsaWitness.Std.UserView.Abi (read64)
set_option autoImplicit false

/-- Either the launched component holds or there is an executing run
with at least one linked history for which *every* compatible history
fails the joint sufficient tests below. This is a one-way reduction.
A failed test alone does not refute trust. In particular the file checks
require present bytes even where the optional image comparison is silent.
No universal deployment invariant is assumed. -/
theorem alternatives (r : LaunchRecord) (path : List UInt8) (fp : State → List Buffer)
    (F : ArmFull.Feature → Bool) (E : RealRun → Prop)
    (img : CertiFFI.Card.Rules.Std.UserView.Abi.Image)
    (C : ChipMemConfig) (P : CycleProj) (bits : Nat)
    (single : ExecSingleThread r.os (signerD r path fp F E) r.main)
    (c2 : C2At r.os (signerD r path fp F E) C P)
    (isa : HwISAC r.os Rat (signerD r path fp F E) P)
    (range : CovRange r.os (signerD r path fp F E) P)
    (link : TrustLink r.os Rat (signerD r path fp F E) r.tidOf P r.main) :
    let D := signerD r path fp F E
    let I := signerImage r img
    let marker := I.sealRet r.base
    let pc := r.base + BitVec.ofNat 64 SignerImage.entryOff
    let history := fun x k0 seq ks kf =>
      LaunchK r.os r.tidOf r.main x k0 ∧ LaunchGround r.os D r.tidOf r.main x k0 ∧
      SeqRunKWith r.os Rat D r.tidOf (Recorded P x) r.main x k0 seq ks ∧
      (threadStates seq r.main).map userSide = (x.states r.main).map userSide ∧
      ks.getLast? = some kf ∧ r.os.Output kf = x.output
    let checks := fun (x : RealRun) (k0 : LinuxK) (seq : List RunStep) (ks : List LinuxK) =>
      ∃ s : State, x.start r.main = some s ∧ s.regs._PC = pc ∧
      (∀ seg ∈ SignerImage.segments, ∀ j, j < seg.2.2.1 →
        let va := r.base + BitVec.ofNat 64 (seg.1 + j)
        let mem := (userSide {s with mem := x.init}).mem va
        ∃ b, imageStored hexByteAt r.base SignerImage.segments va = some b ∧
          (mem = some b ∨ (mem = none ∧ k0.stored va = some b))) ∧
      (sealPos P marker x = none →
        FrameSafe r.base Facts.sealOff (userSide {s with mem := x.init}) ∧
        ∀ (i : Nat) (u : RunStep), seq[i]? = some u → u.n = r.main → u.env = false →
          FrameSafe r.base Facts.sealOff (userSide u.post)) ∧
      ∀ n c, sealPos P marker x = some n → P.obs x n = some c →
        ∃ (j : Nat) (t : RunStep) (kS : LinuxK),
          seq[j]? = some t ∧ t.kind = .cycle ∧ cycleIdx seq j = n ∧ ks[j]? = some kS ∧
          (∀ m, EnvSeg seq m j →
            (m = 0 ∨ ∃ i u, m = i+1 ∧ seq[i]? = some u ∧ u.env = false) →
            m < j → ks[m]? = ks[j]?) ∧
          (∀ (m : Nat) (u : RunStep), m < j → seq[m]? = some u →
            u.post.mem ≠ u.pre.mem →
            (∀ (i : Nat) (v : RunStep), m ≤ i → i < j → seq[i]? = some v → v.env = true) →
            ∀ a, endpoint x r.main seq j = some a → a.mem = c.trace.mem) ∧
          (∀ a, endpoint x r.main seq j = some a →
            a.choiceState = c.pre.choiceState ∧ a.choiceOcc = c.pre.choiceOcc ∧
            a.cycleCount = c.pre.cycleCount ∧ a.sailOutput = c.pre.sailOutput ∧ a.events = c.pre.events) ∧
          (∀ (m : Nat) (u : RunStep), m < j → seq[m]? = some u → u.env = false →
            FrameSafe r.base Facts.sealOff (userSide {s with mem := x.init}) ∧
            ∀ (i : Nat) (v : RunStep), i < m → seq[i]? = some v → v.env = false →
              FrameSafe r.base Facts.sealOff (userSide v.post)) ∧
          SealFacts.minBits ≤ bits ∧ bits ≤ SealFacts.maxBits ∧
          let v := CertiFFI.Card.OS.Standard.abiView (userSide c.start)
          read64 v (r.base + BitVec.ofNat 64 SealFacts.maxAddressOff) =
            some (BitVec.ofNat 64 (2 ^ bits)) ∧
          T3.Scan.check (T3.layout r bits) v (userSide c.start).regs.tlsRW = true ∧
          SealedK T3.sealLauncher (r.tidOf r.main) kS ∧
          TrustBodyRun r.vvar r.vdso r.fa r.tidOf r.main (SignerFootprint r)
            (I.base r.base) r.base img Facts.sealOff c.start (seq.drop j) (ks.drop j)
    RunTrustL Rat D r.tidOf r.main I r.base C P (SealedK T3.sealLauncher (r.tidOf r.main))
      (T3.layout r bits) pc (ImageAtLaunch r) ∨
    ∃ x, D.Executes x ∧ (∃ k0 seq ks kf, history x k0 seq ks kf) ∧
      ∀ k0 seq ks kf, history x k0 seq ks kf → ¬ checks x k0 seq ks := by
  intro D I marker pc history checks
  apply Classical.byContradiction
  intro badBoth
  have noFailure := fun h => badBoth (.inr h)
  apply badBoth
  left
  have each (x : RealRun) (hx : D.Executes x) :
      ∃ k0 seq ks kf, history x k0 seq ks kf ∧ checks x k0 seq ks := by
    apply Classical.byContradiction
    intro bad
    exact noFailure ⟨x,hx,link x hx (single x hx),
      fun k0 seq ks kf hist ok => bad ⟨k0,seq,ks,kf,hist,ok⟩⟩
  have absent (x : RealRun) (hx : D.Executes x) (miss : sealPos P marker x = none) :
      (∀ i t, prevState x r.main (x.states r.main) i = some t →
        ¬ Sealed r.base Facts.sealOff (userSide t)) ∧
      ∃ k ys ks, CertiFFI.Programs.Signer.Function.Card.LessThanBit.SeqViewV1Data
        r.os Rat D r.tidOf r.main x k ys ks ∧
        LaunchPin r.vvar r.vdso r.fa r.main pc (ImageAtLaunch r) x k ys ks := by
    obtain ⟨k,seq,ks,kf,⟨l,_,run,states,last,out⟩,s,start,entry,image,guard,_⟩ := each x hx
    obtain ⟨init,posts⟩ := guard miss
    obtain ⟨safe,vs,view,pin⟩ := whole c2 isa range hx l run states last out start entry image init posts
    exact ⟨safe,k,_,vs,view,pin⟩
  refine ⟨⟨c2,isa,range,single,fun x hx miss => (absent x hx miss).1⟩,?_,
    fun x hx miss => (absent x hx miss).2⟩
  intro x hx n c hit obs _
  obtain ⟨k,seq,ks,kf,⟨l,_,run,states,last,out⟩,s,start,entry,image,_,present⟩ := each x hx
  obtain ⟨j,t,kS,hj,kind,idx,hk,kernel,memory,other,before,lo,hi,width,scan,sealAt,body⟩ :=
    present n c hit obs
  obtain ⟨_,_,startAt,suffix,proj,final,output,_⟩ := restoredHit (bits := bits) (img := img)
    (v := CertiFFI.Card.OS.Standard.abiView (userSide c.start))
    c2 isa range hx l run states last out start entry image hit obs hj kind idx hk
    kernel memory other before lo hi width (fun _ _ h => h) scan sealAt body
  exact ⟨kS,_,_,kf,startAt,suffix,proj,final,output⟩

end CertiFFI.Programs.Signer.Runtime.SealCycle
end
