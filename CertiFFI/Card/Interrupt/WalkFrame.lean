/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Translate.Internal.PropsWalk
public import IsaWitness.ModelIface.Arch.Export.UpdateResidual
public import CertiFFI.Card.Interrupt.ReadFrame
public import IsaWitness.ModelIface.Arch.Export.UserAttrs
public import IsaWitness.ModelIface.Arch.Export.ArchFacts

/-! Preserve each walk's descriptor addresses and successful PA and attributes,
including across a sequence of separate hardware updates and data stores. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Contract OSWitness.Machine
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem.Store
open CertiFFI.Card.Rules.Release.Export
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
set_option autoImplicit false

structure WalkFrame (s t : State) : Prop where
  cfg : ∀ v, cfgAt t v = cfgAt s v
  reads : ∀ v c, cfgAt s v = some c → ∀ a,
    (translate c (memOf t) a v).reads = (translate c (memOf s) a v).reads
  attrs : ∀ v c, cfgAt s v = some c → ∀ a,
    okAttrs (translate c (memOf t) a v) = okAttrs (translate c (memOf s) a v)
  gp : ∀ v c, cfgAt s v = some c → ∀ a,
    UserView.okGuarded (translate c (memOf t) a v) = UserView.okGuarded (translate c (memOf s) a v)
  present : ∀ q, (s.mem.get? q).isSome → (t.mem.get? q).isSome
  clean : ∀ v c, cfgAt s v = some c → ∀ a,
    (translate c (memOf s) a v).residuals = [] → (translate c (memOf t) a v).residuals = []

variable {s t u : State}

theorem WalkFrame.trans (f : WalkFrame s t) (g : WalkFrame t u) : WalkFrame s u :=
  ⟨fun v => (g.cfg v).trans (f.cfg v),
   fun v c h a => (g.reads v c ((f.cfg v).trans h) a).trans (f.reads v c h a),
   fun v c h a => (g.attrs v c ((f.cfg v).trans h) a).trans (f.attrs v c h a),
   fun v c h a => (g.gp v c ((f.cfg v).trans h) a).trans (f.gp v c h a),
   fun q h => g.present q (f.present q h),
   fun v c h a e => g.clean v c ((f.cfg v).trans h) a (f.clean v c h a e)⟩

theorem WalkFrame.guarded (f : WalkFrame s t) (v : VA) :
    UserView.el0FetchGuarded? t v = UserView.el0FetchGuarded? s v := by
  unfold UserView.el0FetchGuarded?
  rw [f.cfg]
  cases h : cfgAt s v with
  | none => simp only [Option.bind_eq_bind,Option.bind_none]
  | some c =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    exact f.gp v c h UserView.fetchAccess

theorem WalkFrame.ofUpdates (cfg : ∀ v, cfgAt t v = cfgAt s v)
    (present : ∀ q, (s.mem.get? q).isSome → (t.mem.get? q).isSome)
    (plan : ∀ v c, cfgAt s v = some c → ∃ us, ValidUpdates (memOf s) c us ∧
      ∀ a d, d ∈ (translate c (memOf s) a v).reads → ∀ i < 8,
      memOf t (d + i) = applyUs c.ee (memOf s) us (d + i)) : WalkFrame s t := by
  have eq : ∀ v c, cfgAt s v = some c → ∀ a,
      (translate c (memOf t) a v).reads = (translate c (memOf s) a v).reads ∧
      okAttrs (translate c (memOf t) a v) = okAttrs (translate c (memOf s) a v) ∧
      UserView.okGuarded (translate c (memOf t) a v) = UserView.okGuarded (translate c (memOf s) a v) ∧
      ((translate c (memOf s) a v).residuals = [] → (translate c (memOf t) a v).residuals = []) := by
    intro v c hc a
    obtain ⟨us,valid,frame⟩ := plan v c hc
    have e := attrs_guarded_after_updates c (memOf s) us valid a v
    have same : translate c (memOf t) a v = translate c (applyUs c.ee (memOf s) us) a v := by
      apply IsaWitness.Std.Translate.readSetLocal (hMF := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch)
      intro d hd i hi
      rw [e.1] at hd
      exact (frame a d hd i hi).symm
    rw [same]
    exact ⟨e.1,e.2.1,e.2.2,noResidual_after_updates c (memOf s) us valid a v⟩
  exact ⟨cfg,fun v c h a => (eq v c h a).1,fun v c h a => (eq v c h a).2.1,
    fun v c h a => (eq v c h a).2.2.1,present,fun v c h a => (eq v c h a).2.2.2⟩

private theorem project (r : Result) :
    (okResult r).map Prod.fst = (okAttrs r).map Prod.fst := by
  unfold okResult okAttrs UserTranslation.okAttrs
  generalize r.alts = l
  rcases l with _ | ⟨⟨o, u⟩, _ | ⟨b, rest⟩⟩
  · rfl
  · cases o <;> rfl
  · cases o <;> rfl

theorem WalkFrame.pa (f : WalkFrame s t) (v : VA) (c : Cfg) (h : cfgAt s v = some c)
    (a : IsaWitness.Std.Translate.Access) :
    (okResult (translate c (memOf t) a v)).map Prod.fst =
    (okResult (translate c (memOf s) a v)).map Prod.fst := by
  rw [project,project,f.attrs v c h a]

theorem WalkFrame.write (f : WalkFrame s t) (v : VA) :
    Leak.el0WritePA? t v = Leak.el0WritePA? s v := by
  unfold Leak.el0WritePA? el0Write?
  rw [f.cfg]
  cases h : cfgAt s v with
  | none => simp only [Option.bind_eq_bind,Option.bind_none]
  | some c =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    have same := f.pa v c h ⟨false,false,true,true⟩
    revert same
    cases okResult (translate c (memOf t) ⟨false,false,true,true⟩ v) <;>
      cases okResult (translate c (memOf s) ⟨false,false,true,true⟩ v) <;> simp

theorem WalkFrame.read (f : WalkFrame s t) (v : VA) : el0ReadPA? t v = el0ReadPA? s v := by
  unfold el0ReadPA?
  rw [f.cfg]
  cases h : cfgAt s v with
  | none => simp only [Option.bind_eq_bind,Option.bind_none]
  | some c =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    have same := f.pa v c h ⟨false,true,false,true⟩
    revert same
    cases okResult (translate c (memOf t) ⟨false,true,false,true⟩ v) <;>
      cases okResult (translate c (memOf s) ⟨false,true,false,true⟩ v) <;> simp

theorem WalkFrame.fetch (f : WalkFrame s t) (v : VA) : el0FetchPA? t v = el0FetchPA? s v := by
  unfold el0FetchPA?
  rw [f.cfg]
  cases h : cfgAt s v with
  | none => simp only [Option.bind_eq_bind,Option.bind_none]
  | some c =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    have same := f.pa v c h ⟨true,false,false,true⟩
    revert same
    cases okResult (translate c (memOf t) ⟨true,false,false,true⟩ v) <;>
      cases okResult (translate c (memOf s) ⟨true,false,false,true⟩ v) <;> simp

private theorem selected (s : State) (v : VA) :
    (userMap s v).map (fun m => (m.pa,m.attrs)) =
      ((readTranslation s v).bind okAttrs <|> (fetchTranslation s v).bind okAttrs) := by
  unfold userMap
  cases readTranslation s v with
  | none =>
    cases fetchTranslation s v with
    | none => rfl
    | some r =>
      cases hr : okAttrs r <;> simp [Option.filter,hr]
  | some r =>
    cases hr : okAttrs r with
    | some a =>
      simp [Option.filter,hr]
    | none =>
      cases fetchTranslation s v with
      | none => simp [Option.filter,hr]
      | some q => cases hq : okAttrs q <;> simp [Option.filter,hr,hq]

theorem WalkFrame.mapView (f : WalkFrame s t) (v : VA) :
    (userMap t v).map (fun m => (m.pa,m.attrs)) =
      (userMap s v).map (fun m => (m.pa,m.attrs)) := by
  rw [selected,selected]
  unfold readTranslation fetchTranslation UserTranslation.readTranslation UserTranslation.fetchTranslation
  rw [f.cfg]
  cases h : cfgAt s v with
  | none => simp only [Option.map_none,Option.bind_none]
  | some c =>
    simp only [Option.map_some,Option.bind_some,f.attrs v c h]

theorem WalkFrame.mapped (f : WalkFrame s t) {v : VA} {m : MapEntry}
    (mp : userMap s v = some m) (dev : m.attrs.device = false) :
    ∃ n, userMap t v = some n ∧ n.pa = m.pa ∧ n.attrs.device = false := by
  have e := f.mapView v
  rw [mp] at e
  cases ht : userMap t v with
  | none => rw [ht] at e; cases e
  | some n =>
    rw [ht] at e
    simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at e
    exact ⟨n,rfl,e.1,by rw [e.2]; exact dev⟩

end CertiFFI.Card.Interrupt
end
