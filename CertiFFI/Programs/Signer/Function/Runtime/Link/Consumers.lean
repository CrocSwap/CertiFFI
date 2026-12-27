/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1SealLink
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.SealX
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferHistory
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.HistoryWindow
public import CertiFFI.Programs.Signer.Function.Card.LessThanBitCiteBody
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.Words
public import CertiFFI.Card.CardFrame
public import CertiFFI.Card.Bridge.Sail.AbstractRealRat
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed

open IsaWitness.Std.UserView.Abi (Image)
public section
namespace CertiFFI.Programs.Signer.Runtime.Seal.LinkConsumers
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux OSWitness.Standard
open OSWitness.Standard.SealLink OSWitness.Standard.SealHardware OSWitness.Standard.V1ProcessFrame
open OSWitness.Deploy.MemLink IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std (State)
set_option autoImplicit false
open IsaWitness.Std.UserView.Abi
open IsaWitness.Std.UserView
open IsaWitness.Std.Cycle

/-- The source remains fixed while the link adds observed repark marks. -/
@[expose] def obsOf (S : Seal.Source) (rp : Receipt → Nat → Prop) : Obs :=
  ⟨S.actual, S.atomicOK, S.termFP, rp⟩

variable {g : Setup} {a : Input} {r : LaunchRecord} {real : Type} [SailReal real]
  {D : DeploymentConstraints r.os} {S : Seal.Source} {rp : Receipt → Nat → Prop}
  {ttw : List ConcurrencyInterfaceV1.Event → Prop}
  (link : StructLink r.vvar r.vdso r.fa real D r.tidOf r.main [SignerV1Filter.v2Prog]
    (obsOf S rp) (X g a r))
  (inp : StructInputs r.vvar r.vdso r.fa real D r.tidOf r.main [SignerV1Filter.v2Prog]
    (obsOf S rp) (X g a r))

include link inp

theorem single :
    ExecSingleThread r.os D r.main := by
  intro x hx
  obtain ⟨b,hb,rfl⟩ := (inp.covers x).mp hx
  exact (link inp b hb).single

theorem structural :
    TotalProjection r real D S ∧ Corresponds S.actual r.main ∧ SealSCRun S.actual real S.atomicOK := by
  refine ⟨fun b hb => (link inp b hb).view, ?_, fun b hb => (inp.exec b hb).1.sc⟩
  intro b hb
  have h := link inp b hb
  have o := (inp.exec b hb).1
  exact ⟨o.init, o.start, o.first, o.length, h.aligned, h.cut.observed⟩

/-- Each event still needs its local range and ordinary-write argument. -/
theorem range
    (walk : TTWCovered (obsOf S rp) ttw)
    (step : ∀ b, S.actual b → ∀ i st c, b.history.seq[i]? = some st → st.kind = .cycle →
      b.labels i = some c → ttw c.trace.log →
      ∀ e ∈ c.trace.log, SealCovered e ∧ Thread.InRange e) :
    SealCovRange S.actual := by
  intro b hb j c hit
  obtain ⟨i,st,hi,hc,_,ho⟩ := (link inp b hb).aligned.source hit
  exact step b hb i st c hi hc ho (walk b hb j c hit)

omit link inp in
private theorem segment {b : Receipt} {i : Nat} {k l : LinuxK} {s p : State}
    (h : Segment r.os r.main b.start b.history.seq b.history.ks i k s l p) :
    SegEnds r.main b.start b.history.seq b.history.ks i k s l p := by
  obtain ⟨lo,j,t,first,env,bd,hk,ht,he,idx,hl,hp⟩ := h
  rcases first with rfl | ⟨n,u,rfl,hu,hn⟩
  · exact .inl ⟨idx.symm.trans (ownIdx_of_envSeg _ _ _ env), hk,
      (Option.some.inj bd).symm, j,t,env,ht,he,hl,hp.symm⟩
  · simp only [cutBoundary, hu, Option.map_some, Option.some.injEq] at bd
    exact .inr ⟨n,j,u,t,env,hu,hn,ht,he,idx,hk,bd.symm,hl,hp.symm⟩

/-- The entry-transfer consumer only needs structural own steps. A terminal
append belongs to EndpointF and need not be the pre-stop kernel output. -/
theorem own {b : Receipt} (hb : S.actual b) :
    ∃ v kf sf, IndexedView r.os real D (r.tidOf r.main) r.main b.start b.kernel
      b.history.seq b.history.ks v kf sf ∧
      EndpointF r.os real S.termFP (r.tidOf r.main) kf sf b.run b.ending ∧
      ∀ i s t k l, (b.start :: threadStates b.history.seq r.main)[i]? = some s →
        (threadStates b.history.seq r.main)[i]? = some t → v[i]? = some k → v[i+1]? = some l →
        OwnStepP r.os real D (SegEnds r.main b.start b.history.seq b.history.ks i)
          (r.tidOf r.main) k s l t := by
  obtain ⟨v,kf,sf,h,_,endp⟩ := (link inp b hb).view
  refine ⟨v,kf,sf,h,endp,?_⟩
  intro i s t k l hs ht hk hl
  obtain ⟨kp,p,chain,atSeg,step⟩ := h.own i s t k l hs ht hk hl
  exact ⟨kp,p,chain,segment (r := r) (b := b) atSeg,step⟩

/-- The raw kernel indices of the window are supplied by the same history.
This consumes the independent CF invariant obligation; it does not establish it. -/
theorem atEntry {b : Receipt} (hb : S.actual b) (img : Image)
    (body : TrustBodyRun r.vvar r.vdso r.fa r.tidOf r.main (SignerFootprint r)
      (addr r Facts.lessThanBitOff) r.base img Facts.sealOff b.start b.history.seq b.history.ks)
    (i : Nat) (e : State) (a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret : _root_.OSWitness.Machine.VA)
    (atE : sufPrev r.main b.start b.history.seq i = some e) (level : e.regs.PSTATE.EL = 0#2)
    (entry : CardEntryU a0 a1 a2 a3 b0 b1 b2 b3 (addr r Facts.lessThanBitOff)
      pa pb ret r.base img (userSide e))
    (mark : Sealed r.base Facts.sealOff (userSide e)) :
    ∃ v kf sf, IndexedView r.os real D (r.tidOf r.main) r.main b.start b.kernel
      b.history.seq b.history.ks v kf sf ∧
      EndpointF r.os real S.termFP (r.tidOf r.main) kf sf b.run b.ending ∧
      (∀ k, SegStart r.main b.history.seq b.history.ks i k →
        LinuxQuiet (r.tidOf r.main) (SignerFootprint r) k (userSide e) ∧ RseqCsIsolated (r.tidOf r.main) k) ∧
      (∀ j s, InWindowS r.main b.start b.history.seq i ret j →
        sufPrev r.main b.start b.history.seq j = some s → s.regs.PSTATE.EL = 0#2 →
        CardEntryS (addr r Facts.lessThanBitOff) pa pb s ∧ ResidentX (addr r Facts.lessThanBitOff) pa pb s) ∧
      (∀ j k s l p, i ≤ j → InWindowS r.main b.start b.history.seq i ret (j+1) →
        SegEnds r.main b.start b.history.seq b.history.ks j k s l p → p.regs.PSTATE.EL = 0#2 →
        CardEntryS (addr r Facts.lessThanBitOff) pa pb p ∧ ResidentX (addr r Facts.lessThanBitOff) pa pb p ∧
        ViewKept r.os (SignerFootprint r) k (userSide s) l (userSide p)) := by
  obtain ⟨v,kf,sf,h,_,ep⟩ := (link inp b hb).view
  exact ⟨v,kf,sf,h,ep,body i e a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret atE level entry mark⟩

end CertiFFI.Programs.Signer.Runtime.Seal.LinkConsumers
end
