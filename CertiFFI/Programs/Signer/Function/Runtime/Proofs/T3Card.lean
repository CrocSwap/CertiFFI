/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.T3Joint
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.CardClosed

@[expose] public noncomputable section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Runtime.T3
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy
open OSWitness.Deploy.MemLink OSWitness.Linux IsaWitness.Std.UserView
open IsaWitness.Std (State)

namespace Pair
variable {p : Pair}

private def selected (p : Pair) (x : RealRun) (k : LinuxK) (ys : List State)
    (ks : List LinuxK) : Prop :=
  (x = p.h.x → k = p.h.k0 ∧ ys = p.h.ys ++ threadStates p.h.seq p.a.r.main) ∧
  (x = p.n.run p.a → k = p.n.k ∧ ys = p.n.post ∧ ks = p.n.ks) ∧
  TrustVBody p.a.r.vvar p.a.r.vdso p.a.r.fa Rat p.D p.a.r.tidOf p.a.r.main
    (SignerFootprint p.a.r) (p.a.image.base p.a.r.base) p.a.r.base ltbImg Facts.sealOff x ys ks

private theorem Component.view (w : p.Component) :
    TrustVP p.a.r.vvar p.a.r.vdso p.a.r.fa Rat p.D p.a.r.tidOf p.a.r.main
      (SignerFootprint p.a.r) (p.a.image.base p.a.r.base) p.a.r.base ltbImg Facts.sealOff
      (selected p) := by
  intro x hx
  change p.E x at hx
  rcases hx with hx | hx <;> subst x
  · have link := w.link (Start := fun _ s k seq ks =>
        s = p.h.atSeal.start ∧ k = p.h.kS ∧ seq = p.h.seq ∧ ks = p.h.ks)
        ⟨rfl, rfl, rfl, rfl⟩
    have c := w.conditions
    obtain ⟨s, k, seq, ks, vs, ⟨rfl, rfl, rfl, rfl⟩, hv⟩ :=
      trustVS_of_link c.c2 c.isa c.range link c.single p.h.x (.inl rfl) _ w.hit
    obtain ⟨_, ⟨_, pre, _, last, len, guard⟩, ⟨_, _, _, _, hb⟩, _⟩ := w.2.1
    obtain ⟨ws, v, b⟩ := trustVBody_of_splice pre last len guard hb hv
    exact ⟨_, _, ws, v, ⟨fun _ => ⟨rfl, rfl⟩, fun he => absurd he w.distinct,
      b⟩, b⟩
  · obtain ⟨v, _⟩ := w.1.pre p.E
    have b : TrustVBody p.a.r.vvar p.a.r.vdso p.a.r.fa Rat p.D p.a.r.tidOf p.a.r.main
        (SignerFootprint p.a.r) (p.a.image.base p.a.r.base) p.a.r.base ltbImg Facts.sealOff
        (p.n.run p.a) p.n.post p.n.ks := by
      intro i s _ _ _ _ _ _ _ _ _ _ _ hs _ _ se
      have eq : (p.n.run p.a).states p.a.r.main = p.n.post := by simp [Never.run, runN]
      rw [← eq] at hs
      exact absurd se (w.1.2.2.1.guard i s hs)
    exact ⟨_, _, _, v, ⟨fun he => absurd he.symm w.distinct,
      fun _ => ⟨rfl, rfl, rfl⟩, b⟩, b⟩

open IsaWitness.Release.Export
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Programs.Signer.Function.Card
open CertiFFI.Card
attribute [local instance] SveV1Closed.missingSysValid
attribute [local instance] SveV1Closed.modelFacts_ForArch
attribute [local instance] SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] SveV1Closed.step_S3ExecSet
attribute [local instance] SveV1Closed.step_S3ExecChain
attribute [local instance] SveV1Closed.step_S3MemHelpers
attribute [local instance] SveV1Closed.arch_S3Fetch
attribute [local instance] SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] SveV1Closed.s3V2Top_Facts
attribute [local instance] SveV1Closed.s3V2Top_Leaves
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] SveV1Closed.modelFacts_Model_EndOfDecode
attribute [local instance] SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] SveV1Closed.step_UserEndFrame
attribute [local instance] SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] SveV1Closed.step_S3Undef
attribute [local instance] SveV1Closed.arch_S3ProfileOff
attribute [local instance] SveV1Closed.arch_S3Interrupt
attribute [local instance] SveV1Closed.step_S3SyncEnd
attribute [local instance] SveV1Closed.step_StepFacts
attribute [local instance] SveV1Closed.arch_ArchFacts_Debug_Config
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_AbortHandoff_Part1
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_EntryCatchRuns
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_EntryIesbObserved
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_EntryInterruptRoutes
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_IntHookEl0
attribute [local instance] SveV1Closed.arch_Fetch_Receipt_Lo32_Open
attribute [local instance high] SveV1Closed.modelFacts_Model_Regime
attribute [local instance high] SveV1Closed.modelFacts_Model_SimdAccess
attribute [local instance high] SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr


private theorem prevAt {x : RealRun} {m : Nat} {s : State} {ys : List State}
    (h : prevState x m ys ys.length = some s) (seq : List RunStep) (i : Nat) :
    prevState x m (ys ++ threadStates seq m) (ys.length + i) = sufPrev m s seq i := by
  cases i with
  | zero =>
    rw [Nat.add_zero, sufPrev, ← h]
    generalize hn : ys.length = n
    cases n with
    | zero => rfl
    | succ n => exact List.getElem?_append_left (by omega)
  | succ i =>
    rw [← Nat.add_assoc, prevState, sufPrev, List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left]

set_option maxHeartbeats 4000000 in
/-- Non-launched component exercise at the selected card entry. The
launch configuration and the executed instruction refer to this one view. -/
theorem Component.cycle (w : p.Component) :
    ∃ ys ks i e t,
      CertiFFI.Programs.Signer.Function.Card.LessThanBit.SeqViewV1Data p.a.r.os Rat p.D p.a.r.tidOf
        p.a.r.main p.h.x p.h.k0 ys ks ∧
      p.ComponentLaunch ys ∧
      prevState p.h.x p.a.r.main ys i = some e ∧ ys[i]? = some t ∧
      e.regs.PSTATE.EL = 0#2 ∧ Sealed p.a.r.base Facts.sealOff (userSide e) ∧
      SailCycleV42 Rat e t ∧ t.regs.PSTATE.EL = 0#2 ∧
      CardOwnWrites (fun _ => False) (CertiFFI.Card.OS.Standard.abiView (userSide e)).sp 0 (userSide e) (userSide t) := by
  obtain ⟨k0, ys, ks, hv, ⟨sel, _, body⟩, card⟩ :=
    card_v1C'P (I := SveV1Closed.I0) (hI := SveV1Closed.hI0) (inv := Words.invNoLs64)
      (real := Rat) (hCL := IsaWitness.Export.C2.cfgAtControlLocal)
      (hS4 := IsaWitness.Export.S4.s4_fetchInstr)
      (hP := ⟨IsaWitness.Export.CallNoSee.primNoSee_call
        IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩)
      (hClean := CanonDraws.canon_seeClean (I := SveV1Closed.I0) (hI := SveV1Closed.hI0))
      (hDraws := CanonDraws.canon_drawsSafe (I := SveV1Closed.I0) (hI := SveV1Closed.hI0) Rat)
      _ _ _ rfl _ (signerFootprint_lowHalf p.a.r) w.view p.h.x (.inl rfl)
  obtain ⟨rfl, rfl⟩ := sel rfl
  obtain ⟨_, ⟨pin, prefixView, _⟩, _, _, _, _, exercise⟩ := w.2.1
  obtain ⟨j, e, t, _, _, a0,a1,a2,a3,b0,b1,b2,b3,pa,pb,ret,
    he, hel, hu, _, hf, hs, hw, _, _, ht, step, tel, _⟩ := exercise
  let i := p.h.ys.length + j
  let zs := p.h.ys ++ threadStates p.h.seq p.a.r.main
  have pre : prevState p.h.x p.a.r.main zs i = some e :=
    (prevAt prefixView.2.2.2.2.2 _ j).trans he
  have post : zs[i]? = some t := by
    unfold zs i
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, ht]
  have lt := List.getElem?_eq_some_iff.mp post
  obtain ⟨hl, _⟩ := lt
  have len : ks.length = zs.length + 1 := hv.2.2.1
  have hi : i < ks.length := by omega
  have hi' : i+1 < ks.length := by omega
  let k := ks[i]
  have hk : ks[i]? = some k := List.getElem?_eq_getElem hi
  have win : InWindow p.h.x p.a.r.main zs i ret (i+1) := by
    refine ⟨by omega, ?_⟩
    intro u q l r hq
    have : u = i := by omega
    subst u
    cases Option.some.inj (hq.symm.trans pre)
    exact hw.2 j _ (Nat.le_refl _) (by omega) he
  have c := card i e k a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret pre hk hel hu hs hf
    (i+1) win hl
  have res := (body i e _ _ _ _ _ _ _ _ _ _ _ pre hel hu hs).2.1 i e
    ⟨Nat.le_refl _, fun _ _ l r => absurd l (Nat.not_le.mpr r)⟩ pre hel
  refine ⟨zs, ks, i, e, t, hv, pin, pre, post, hel, hs, step, tel, ?_⟩
  have nb : ∀ u, i ≤ u → u < i+1 →
      CertiFFI.Card.OS.Standard.V1Join.NoBlockAt p.a.r.os Rat p.D (p.a.r.tidOf p.a.r.main)
        p.h.x p.a.r.main zs ks u := by
    intro u l r s s' _ _ _ ht' _ _ bl
    have : u = i := by omega
    subst u
    obtain ⟨_, _, t', _, ent, _, rfl⟩ := bl
    exact ent.2.2 ((Option.some.inj (ht'.symm.trans post)).symm ▸ tel)
  have own := c nb
  apply (own ?_).2 i e t k ks[i+1] k e (Nat.le_refl _) (by omega) pre post hk
    (List.getElem?_eq_getElem (by omega)) (.done ⟨rfl, rfl⟩)
    (fun _ => ⟨res.1, res.2, viewKept_refl _ _ _ _⟩) step hel tel
  intro u l r s _ hp _ stop
  rcases stop with ⟨pc, _⟩ | ne
  · have : u = i := by omega
    subst u
    cases Option.some.inj (hp.symm.trans pre)
    exact win.2 i _ l r pre ⟨hel, pc⟩
  · have : u = i := by omega
    subst u
    exact ne ((Option.some.inj (hp.symm.trans pre)).symm ▸ hel)

/-- The launched case additionally binds that view to the signer file at entry. -/
theorem Joint.cycle (w : p.Joint) :
    ∃ ys ks i e t,
      CertiFFI.Programs.Signer.Function.Card.LessThanBit.SeqViewV1Data p.a.r.os Rat p.D p.a.r.tidOf
        p.a.r.main p.h.x p.h.k0 ys ks ∧
      Launch p.a.r p.a.path p.a.fp p.h.x p.h.k0 ys p.h.launch ∧
      prevState p.h.x p.a.r.main ys i = some e ∧ ys[i]? = some t ∧
      e.regs.PSTATE.EL = 0#2 ∧ Sealed p.a.r.base Facts.sealOff (userSide e) ∧
      SailCycleV42 Rat e t ∧ t.regs.PSTATE.EL = 0#2 ∧
      CardOwnWrites (fun _ => False) (CertiFFI.Card.OS.Standard.abiView (userSide e)).sp 0 (userSide e) (userSide t) := by
  obtain ⟨ys, ks, i, e, t, v, ⟨initial, cfg, replay⟩, rest⟩ := w.1.cycle
  exact ⟨ys, ks, i, e, t, v, ⟨initial, cfg, w.2, replay⟩, rest⟩

end Pair

end CertiFFI.Programs.Signer.Runtime.T3
