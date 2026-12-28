/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.TpidrRead
public import CertiFFI.Card.Interrupt.SysSite
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.MrsCycle

/-! Follow the read of the thread pointer on two runs. Each run is
computed from its own registers. The two thread pointers are equal by
hypothesis. No memory or draw is compared. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt.Replay
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Regime
open IsaWitness.Forms.System.Missing11
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open CertiFFI.Card.Rules.Release.Export
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

variable {Rel : State → State → Prop}
  {Stop : State → State → State → exception → State → Prop}
  {R : List Loc} {okCall : {α : Type} → State → Call α → Prop}

/-- What one run of the read needs of its registers. -/
structure TpidrProfile (r : Regs) : Prop where
  tme : featureAt r .FEAT_TME = false
  el : r.PSTATE.EL = EL0
  no32 : noAArch32Above r
  aa64 : featureAt r .FEAT_AA64EL0 = true
  fgt : FgtTpidrOff r

theorem relBumps (kit : Kit Rel Stop R replayWrites @okCall) :
    ∀ (ks : List Nat) (s a : State), Rel s a →
      Rel (BtiStep.bumpsState ks s) (BtiStep.bumpsState ks a) := by
  intro ks
  induction ks with
  | nil => intro s a rel; exact rel
  | cons k ks ih =>
    intro s a rel
    obtain ⟨l,a1,eq,rel1⟩ := kit.occ k s a _ (bumpState k s) rel rfl
    have same : a1 = bumpState k a := by
      have h : (EStateM.Result.ok l a1 : EStateM.Result _ State ChoiceLabel) =
        .ok (.occ k (a.choiceOcc.getD k 0)) (bumpState k a) := eq.symm.trans rfl
      cases h; rfl
    rw [same] at rel1
    exact ih _ _ rel1

theorem ReadyAt.tpidr {S : List Loc} (kit : Kit Rel Stop S replayWrites @okCall)
    {r ar : Regs} {mem am : Memory} (rt : BitVec 5) (dst : rt.toNat < 31)
    (pr : TpidrProfile r) (pa : TpidrProfile ar)
    (sites : SimdAccess.el2Sites r = SimdAccess.el2Sites ar)
    (tls : Register.TPIDR_EL0.get r = Register.TPIDR_EL0.get ar) :
    ReadyAt Rel Stop R am ar mem r (Mrs.body false (tpidrFields rt)) := by
  have runAt : ∀ u : State, TpidrProfile u.regs →
      (Mrs.body false (tpidrFields rt)).run u = .ok () (Tpidr.put rt (Tpidr.counted u)) := by
    intro u p
    rw [mrsTpidr_body_run, IsaWitness.Release.Export.SvebM1b.run_call _ _ u () _
      (Tpidr.run rt u p.tme p.el p.no32 p.aa64 p.fgt)]
    rfl
  constructor
  · intro _ _ _ s a t g inp rel run
    rw [runAt s (g ▸ pr)] at run
    cases run
    refine .inl ⟨_, runAt a (inp.regs ▸ pa), ?_⟩
    have rs : (skipState [2895, 2896] s).regs = r := (CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.skipState_regs _ s).1.trans g
    have ra : (skipState [2895, 2896] a).regs = ar := (CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.skipState_regs _ a).1.trans inp.regs
    have rel1 : Rel (Tpidr.counted s) (Tpidr.counted a) := by
      unfold Tpidr.counted
      rw [rs, ra, ← sites]
      exact relBumps kit _ _ _ (relBumps kit [2895, 2896] s a rel)
    have cs : (Tpidr.counted s).regs = r := by
      unfold Tpidr.counted; rw [(CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.bumpsState_regs _ _).1]; exact rs
    have ca : (Tpidr.counted a).regs = ar := by
      unfold Tpidr.counted; rw [(CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.bumpsState_regs _ _).1]; exact ra
    have ne : rt.toNat ≠ 31 := by omega
    let i : Fin 31 := ⟨rt.toNat, dst⟩
    have rel2 := kit.setRegs
      (fun _ x => { x with gpr := x.gpr.setIfInBounds rt.toNat (Register.TPIDR_EL0.get x) })
      [.gpr i] (Tpidr.counted s) (Tpidr.counted a)
      (by
        intro _ x; cases x
        simp only [Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy]
        congr 1; apply Vector.ext; intro j hj
        by_cases h : j = rt.toNat
        · subst h; simp [i]
        · simp [i, Vector.getElem_set_ne, Ne.symm h])
      (by
        intro l hl
        rw [List.mem_singleton] at hl
        subst hl
        exact (show ∀ i : Fin 31, Loc.gpr i ∈ replayWrites by decide +kernel) i)
      (by
        intro l hl
        rw [List.mem_singleton] at hl
        subst hl
        rw [cs, ca]
        simp only [Loc.copy]
        congr 1; apply Vector.ext; intro j hj
        by_cases h : j = rt.toNat
        · subst h; simp [i]; exact tls
        · simp [i, Vector.getElem_set_ne, Ne.symm h])
      rel1
    simpa [Tpidr.put, ne] using rel2
  · intro _ s t g _ err
    rw [runAt s (g ▸ pr)] at err
    cases err

/-- What the decoder of the read may consult. -/
def tpidrLimits (reads : List Loc) : Limits := ⟨reads,[.branchTargetException,.sys],[]⟩

/-- The site of `mrs Xt, tpidr_el0` at two decoder inputs. -/
theorem tpidrSite {real : Type} [Sail.SailReal real] {reads : List Loc}
    (kit : Kit Rel Stop R replayWrites @okCall) (sub : openReads reads ⊆ R)
    (st : Static (tpidrLimits reads) Mrs.data)
    {m a : State} (rt : BitVec 5) (dst : rt.toNat < 31)
    (ref : CertiFFI.Card.Walk.Unfaulted m.regs) (act : CertiFFI.Card.Walk.Unfaulted a.regs)
    (pr : TpidrProfile m.regs) (pa : TpidrProfile a.regs)
    (sites : SimdAccess.el2Sites m.regs = SimdAccess.el2Sites a.regs)
    (tls : Register.TPIDR_EL0.get m.regs = Register.TPIDR_EL0.get a.regs) :
    SysSiteAt real Rel Stop R @okCall m a (Mrs.encode (tpidrFields rt)) := by
  refine ⟨Mrs.form,Mrs.data,tpidrLimits reads,tpidrFields rt,rfl,st,rfl,
    by decide +kernel,by decide +kernel,?_⟩
  intro c hc
  have small := kit.restrict (S := openReads Mrs.data.reads)
    fun _ hl => sub (openReads_mono st.reads hl)
  refine ReadyAt.single small ref act (see := Mrs.form.seeIndex) (ks := [])
    (q := Mrs.body false (tpidrFields rt)) ?_ ?_
  · cases hc with
    | head => exact ⟨false,rfl⟩
    | tail _ hc =>
      cases hc with
      | head => exact ⟨true,rfl⟩
      | tail _ hc => cases hc
  · exact ReadyAt.tpidr small rt dst ⟨pr.tme,pr.el,pr.no32,pr.aa64,pr.fgt⟩
      ⟨pa.tme,pa.el,pa.no32,pa.aa64,pa.fgt⟩ sites tls

end CertiFFI.Card.Interrupt.Replay
end
