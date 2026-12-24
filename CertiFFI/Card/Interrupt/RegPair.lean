/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Agreement
public import CertiFFI.Card.Interrupt.Replay

/-! Record a register frame relative to each run's own decoder input.
Only designated register locations must agree between runs. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg (Facts)
set_option autoImplicit false

def Keeps (W : List Loc) (before after : Regs) : Prop :=
  ∀ l, (∀ w ∈ W, w.overlaps l = false) → Agree [l] before after

def ClosedWrites (obs W : List Loc) : Prop :=
  ∀ l ∈ obs, ∀ w ∈ W, w.overlaps l = true → w = l

structure RegPair (obs W : List Loc) (r₀ a₀ : Regs) (r a : State) : Prop where
  agree : Agree obs r.regs a.regs
  left : Keeps W r₀ r.regs
  right : Keeps W a₀ a.regs
  written : ∀ l : Loc, (∀ w ∈ W, w.overlaps l = true → w = l) →
    Agree [l] a₀ a.regs ∨ Agree [l] r.regs a.regs

variable {obs R W : List Loc} {r₀ a₀ : Regs} {r a : State}

/-- Two updates that frame the same footprint keep agreement at a location
outside it. -/
theorem agreeFramesPair {fp : Footprint} {g g' : Regs → Regs} (fr : fp.Frames g)
    (fr' : fp.Frames g') {l : Loc} (hl : ∀ w ∈ fp, w.overlaps l = false) {r r' : Regs}
    (h : Agree [l] r r') : Agree [l] (g r) (g' r') :=
  Facts.agree_trans (Facts.agree_symm (Facts.agree_of_frames fr hl r))
    (Facts.agree_trans h (Facts.agree_of_frames fr' hl r'))

theorem Keeps.start (W : List Loc) (r : Regs) : Keeps W r r :=
  fun _ _ => IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_refl

theorem Keeps.update {r t : Regs} (h : Keeps W r t) {fp : Footprint} {g : Regs → Regs}
    (fr : fp.Frames g) (sub : ∀ l ∈ fp, l ∈ W) : Keeps W r (g t) :=
  fun l hl => Facts.agree_trans (h l hl)
    (Facts.agree_of_frames fr (fun w hw => hl w (sub w hw)) t)

theorem RegPair.start (W : List Loc) (e : Agree obs r.regs a.regs) :
    RegPair obs W r.regs a.regs r a := ⟨e,Keeps.start _ _,Keeps.start _ _,
    fun _ _ => .inl IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_refl⟩

theorem RegPair.update (h : RegPair obs W r₀ a₀ r a) (closed : ClosedWrites obs W)
    {g : State → Regs → Regs} {fp : Footprint}
    (fr : ∀ s, fp.Frames (g s)) (sub : ∀ l ∈ fp, l ∈ W)
    (same : Agree fp (g r r.regs) (g a a.regs)) :
    RegPair obs W r₀ a₀ {r with regs := g r r.regs} {a with regs := g a a.regs} := by
  refine ⟨?_,h.left.update (fr r) sub,h.right.update (fr a) sub,?_⟩
  · intro l hl
    by_cases e : l ∈ fp
    · exact same l e
    have dis : ∀ w ∈ fp, w.overlaps l = false := by
      intro w hw
      exact Bool.eq_false_iff.mpr fun ov => e (closed l hl w (sub w hw) ov ▸ hw)
    have old : Agree [l] r.regs a.regs := by simpa [Agree] using h.agree l hl
    exact agreeFramesPair (fr r) (fr a) dis old l
      (List.mem_singleton_self l)
  · intro l unique
    by_cases mem : l ∈ fp
    · right
      simpa [Agree] using same l mem
    have away : ∀ w ∈ fp, w.overlaps l = false := by
      intro w hw
      exact Bool.eq_false_iff.mpr fun ov => mem (unique w (sub w hw) ov ▸ hw)
    rcases h.written l unique with kept | paired
    · exact .inl (Facts.agree_trans kept (Facts.agree_of_frames (fr a) away a.regs))
    · exact .inr (agreeFramesPair (fr r) (fr a) away paired)

/-- The writes of a program leave EL2 in control. -/
theorem Keeps.host {W : List Loc} {r t : Regs} (h : Keeps W r t)
    (away : ∀ l ∈ [Loc.field .FeatureImpl,.bBitVec_64 .SCR_EL3,.bBitVec_64 .HCR_EL2],
      ∀ w ∈ W, w.overlaps l = false) (on : hostOn r = true) : hostOn t = true := by
  have one (l : Loc) (hl : l ∈ [Loc.field .FeatureImpl,.bBitVec_64 .SCR_EL3,.bBitVec_64 .HCR_EL2]) :=
    h l (away l hl) l (.head _)
  have a := congrArg Regs.FeatureImpl (one _ (.head _))
  have b := congrArg (fun q : Regs => q.bank_BitVec_64 .SCR_EL3) (one _ (.tail _ (.head _)))
  have c := congrArg (fun q : Regs => q.bank_BitVec_64 .HCR_EL2) (one _ (.tail _ (.tail _ (.head _))))
  rw [← hostOn_congr (by simpa [Loc.copy] using a) (by simpa [Loc.copy,RegMap.set] using b)
    (by simpa [Loc.copy,RegMap.set] using c)]
  exact on

abbrev Memory := Std.ExtHashMap Nat (BitVec 8)

def Related (obs W : List Loc) (r₀ a₀ : Regs) (M : Memory → Memory → Prop)
    (r a : State) : Prop := RegPair obs W r₀ a₀ r a ∧ M r.mem a.mem

theorem replayKit {M : Memory → Memory → Prop}
    {Stop : State → State → State → exception → State → Prop}
    {okCall : {α : Type} → State → Call α → Prop}
    (sub : ∀ l ∈ R, l ∈ obs) (closed : ClosedWrites obs W)
    (left : ∀ r, Keeps W r₀ r → hostOn r = true) (right : ∀ a, Keeps W a₀ a → hostOn a = true)
    (call : ∀ {α : Type} (c : Call α) (r a : State) v r', okCall r c →
      Related obs W r₀ a₀ M r a → c.run r = .ok v r' →
      (∃ a', c.run a = .ok v a' ∧ Related obs W r₀ a₀ M r' a' ∧ a'.mem = a.mem) ∨
        ∃ e a', c.run a = .error (.User e) a' ∧ ∀ final, Stop r final a e a') :
    Replay.Kit (Related obs W r₀ a₀ M) Stop R W okCall := by
  refine ⟨fun _ _ h => ⟨fun l hl => h.1.agree l (sub l hl),left _ h.1.left,right _ h.1.right⟩,?_,?_,?_,call⟩
  · intro g fp r a fr bound same h
    exact ⟨h.1.update closed fr bound same,h.2⟩
  · intro site r a label r' h eq
    unfold PreSail.occLabel at eq
    cases eq
    exact ⟨_,_,rfl,⟨h.1.agree,h.1.left,h.1.right,h.1.written⟩,h.2⟩
  · intro r a r' a' h rr rm ar am
    refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
    · rw [rr,ar]; exact h.1.agree
    · rw [rr]; exact h.1.left
    · rw [ar]; exact h.1.right
    · rw [rr,ar]; exact h.1.written
    · rw [rm,am]; exact h.2

end CertiFFI.Card.Interrupt
end
