/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1ClosedFacts
public import IsaWitness.Forms.Export.CardEncode
public import CertiFFI.Card.Rules.Release.Export.TwoRunBranch

/-! Check the actual decoder metadata of an instruction. The summary
bounds the possible draw labels, not the draws taken on a particular
path. In particular a descriptor draw does not imply equal descriptors. -/
open IsaWitness.Release.Export.SveV1Closed (hI0)
open IsaWitness.Release.Export.SveV1Closed (I0)
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Forms
open IsaWitness.Forms.TwoRun (isVlow closed_of_noVlow)
set_option autoImplicit false

structure Limits where
  reads : List Loc
  calls : List CallKind
  choices : List Nat

def featureOnly : Atom → Bool
  | .feature _ _ => true
  | _ => false

def Limits.test (lim : Limits) {f : Form} (d : FormData f) : Bool :=
  !d.lawful && (d.reads.all fun l => decide (l ∈ lim.reads)) &&
  (d.writes.all fun l => !isVlow l) && (d.calls.all fun k => decide (k ∈ lim.calls)) &&
  (d.choices.all fun n => decide (n ∈ lim.choices)) && (d.cases.all fun c => c.ctx.all featureOnly)

def Limits.check (lim : Limits) (w : BitVec 32) : Bool :=
  match allForms.find? (matchesForm · w) with
  | none => false
  | some f =>
    match Export.data f with
    | none => false
    | some d => lim.test d

structure Static (lim : Limits) {f : Form} (d : FormData f) : Prop where
  plain : d.lawful = false
  reads : ∀ l ∈ d.reads, l ∈ lim.reads
  writes : ∀ l ∈ d.writes, isVlow l = false
  calls : ∀ k ∈ d.calls, k ∈ lim.calls
  choices : ∀ n ∈ d.choices, n ∈ lim.choices
  context : ∀ c ∈ d.cases, ∀ r r' : Regs, r.FeatureImpl = r'.FeatureImpl →
    c.ctx.Holds r → c.ctx.Holds r'

variable {lim : Limits} {w : BitVec 32} {f : Form} {d : FormData f}

theorem Static.closed (h : Static lim d) {pub : List Loc}
    (ok : ∀ l ∈ pub, isVlow l = false) :
    ∀ l ∈ pub, ∀ z ∈ d.writes, z.overlaps l = true → z = l :=
  closed_of_noVlow ok h.writes

theorem Limits.ofTest (ok : lim.test d = true) : Static lim d := by
  simp only [test,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨plain,reads⟩,writes⟩,calls⟩,choices⟩,ctx⟩ := ok
  refine ⟨plain,reads,writes,calls,choices,?_⟩
  intro c hc r r' eq h a ha
  have ok := ctx c hc a ha
  have hold := h a ha
  cases a <;> try contradiction
  simpa only [Atom.holds,featureAt,eq] using hold

theorem Limits.sound (ok : lim.check w = true) :
    ∃ (f : Form) (d : FormData f), Export.data f = some d ∧ Static lim d ∧
      ∃ x : d.Fields, d.encode x = w := by
  unfold check at ok
  split at ok
  · contradiction
  rename_i f hit
  split at ok
  · contradiction
  rename_i d data
  have yes := List.find?_some hit
  simp only [matchesForm,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,bne_iff_ne] at yes
  exact ⟨f,d,data,ofTest ok,IsaWitness.Forms.Export.CardEncode.encode_onto f d data w yes.1 yes.2⟩

open IsaWitness.Release.Export.SveV1Closed

/-- Use the same branch of the real decoder on both sides. Only the
feature bits of the two states are compared to transport its context. -/
theorem Static.select {real : Type} [Sail.SailReal real] (h : Static lim d) (hd : Export.data f = some d)
    (x : d.Fields) {s t : State} (ready : UserReady f s)
    (features : s.regs.FeatureImpl = t.regs.FeatureImpl) :
    d.Step ∧ ∃ c ∈ d.cases, c.ctx.Holds s.regs ∧ c.ctx.Holds t.regs ∧
      let p := c.prog real x
      p.Reads d.reads ∧ p.FramesOK ∧ p.Writes d.writes ∧ p.Calls d.calls ∧
        p.ChoiceSites d.choices ∧ p.DrawsSafe := by
  have v := I0.valid f d (by rw [hI0]; exact hd)
  obtain ⟨c,hc,ctx⟩ := v.covers s ready
  exact ⟨v.step,c,hc,ctx,h.context c hc _ _ features ctx,
    v.reads_ok c hc real x,v.framesOk c hc real x,v.writes_ok c hc real x,
    v.calls_ok c hc real x,v.choices_ok c hc real x,v.drawsSafe_ok c hc real x⟩

theorem Static.noChoice (h : Static lim d) (empty : lim.choices = []) : d.choices = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro i hi
  have bad := h.choices i hi
  simp [empty] at bad

end CertiFFI.Card.Interrupt
end
