/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.WorksCleared
public import CertiFFI.Card.Entry.CallSafety.OwnPlan
public import CertiFFI.Card.Entry.CallSafety.InterruptedClaim
public import CertiFFI.Card.Entry.CallSafety.StepLimit

/-! What follows from `Works` when the number of instructions is not named: every run without interruption ends with this result, and what holds when Linux
interrupts the call. Both for every combination of blocks, arrays, stack and called functions. Read whole by one AI agent that did not write it,
26 December 2026: no fault found. That reader was not asked whether a file written to deceive could misuse these statements. For an interrupted call,
nothing here promises that it returns. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Entry.CallSafety.Claim
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Entry.CallSafety.RetryPlan
open CertiFFI.Card.Entry.Interrupted (cleared)
open IsaWitness.Std
set_option autoImplicit false

/-! ## The access plan of several functions -/
/-- The instructions of the two functions lie at different addresses. -/
def codeApart (f g : Code) : Bool :=
  decide ((f.pc + f.text.entry).toNat + 4 * f.text.count ≤ (g.pc + g.text.entry).toNat ∨
    (g.pc + g.text.entry).toNat + 4 * g.text.count ≤ (f.pc + f.text.entry).toNat)

/-- `ownFits` for any number of functions: each lies aligned below 2^55, and no two overlap. -/
def allFit : List Code → Bool
  | [] => true
  | f :: fs => Layout.fits (fun _ => f.pc) [f.text] && fs.all (codeApart f) && allFit fs

theorem allFit_mem : ∀ {fs : List Code}, allFit fs = true → ∀ g ∈ fs, Layout.fits (fun _ => g.pc) [g.text] = true
  | f :: fs, ok, g, mem => by
    simp only [allFit, Bool.and_eq_true] at ok
    rcases List.mem_cons.mp mem with same | rest
    · subst same; exact ok.1.1
    · exact allFit_mem ok.2 g rest

/-- The plan of `f` says nothing about an instruction of `g`. -/
theorem plan_free {f g : Code} (hf : Layout.fits (fun _ => f.pc) [f.text] = true) (hg : Layout.fits (fun _ => g.pc) [g.text] = true)
    (apart : codeApart f g = true) (i : Nat) (hi : i < g.text.count) :
    (Layout.plan (fun _ => f.pc) (fun _ => f.width) [f.text] (Layout.pc g.pc g.text i)).isNone = true := by
  have at_g := Layout.pcNat (base := fun _ => g.pc) hi (Layout.extent hg List.mem_cons_self).2.2
  have top := (Layout.extent hf List.mem_cons_self).2.2
  simp only [codeApart, decide_eq_true_eq] at apart
  simp only [Layout.plan]
  split
  · rename_i hit
    obtain ⟨lt, eq⟩ := hit
    generalize ((Layout.pc g.pc g.text i).toNat - Layout.startVA (fun _ => f.pc) f.text) / 4 = k at lt eq
    have at_f := Layout.pcNat (base := fun _ => f.pc) lt top
    have same := (congrArg BitVec.toNat eq).symm.trans at_g
    simp only [Layout.startVA] at at_f same
    omega
  · rfl

theorem loaded_iff {plan : AccessPlan} {E : Env} : ∀ {fs : List Code}, Loaded plan E fs ↔ ∀ g ∈ fs, Layout.Placed plan E g.pc g.text g.width
  | [] => by simp [Loaded]
  | [f] => by simp [Loaded]
  | f :: g :: fs => by
    rw [Loaded, loaded_iff (fs := g :: fs)]
    · simp
    · simp

theorem placed_own : ∀ (fs : List Code), allFit fs = true → ∀ (plan : AccessPlan) (E : Env),
    (∀ g ∈ fs, Layout.Placed plan E g.pc g.text g.width) → ∀ g ∈ fs, Layout.Placed (planOf fs) E g.pc g.text g.width
  | [], _, _, _, _, _, mem => nomatch mem
  | [f], ok, _, _, h, g, mem => by
    have fit := allFit_mem ok g mem
    cases List.mem_singleton.mp mem
    have p := h f mem
    exact ⟨p.code, Layout.selected (base := fun _ => f.pc) (width := fun _ => f.width) fit List.mem_cons_self, p.positive, p.valid⟩
  | f :: f' :: fs, ok, plan, E, h, g, mem => by
    have fits := allFit_mem ok
    simp only [allFit, Bool.and_eq_true] at ok
    rcases List.mem_cons.mp mem with same | rest
    · subst same
      have p := h g List.mem_cons_self
      exact KnownCall.first ⟨p.code, Layout.selected (base := fun _ => g.pc) (width := fun _ => g.width) (fits g List.mem_cons_self) List.mem_cons_self, p.positive, p.valid⟩
    · refine KnownCall.later (placed_own (f' :: fs) ?_ plan E (fun x hx => h x (List.mem_cons_of_mem _ hx)) g rest) ?_
      · simp only [allFit, Bool.and_eq_true]; exact ok.2
      · exact plan_free (fits f List.mem_cons_self) (fits g mem) (List.all_eq_true.mp ok.1.2 g rest)

/-- Functions that are loaded with any plan at all are loaded with the plan of their own instructions. -/
theorem loaded_own_all (fs : List Code) (ok : allFit fs = true) (plan : AccessPlan) (E : Env) (h : Loaded plan E fs) : Loaded (planOf fs) E fs :=
  loaded_iff.mpr (placed_own fs ok plan E (loaded_iff.mp h))

/-! ## The end of a call -/
variable {f : Code} {reaches : List Code} {blocks : List Block} {arrays : List ArrayArg} {inputs : List RegBits} {meet : List (Nat × Nat × Meet)}
  {free18 : Bool} {kept : Nat} {answer : Answer} {results : List RegBits} {allowed : State → Ins blocks → Rows arrays → Prop}
  {stack : State → Ins blocks → Rows arrays → Nat} {value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays}

/-- All areas of a call: the lent stack first, then the blocks and the arrays. -/
abbrev callAreas (stack : State → Ins blocks → Rows arrays → Nat) (s : State) (xs : Ins blocks) (ys : Rows arrays) : List Area :=
  ⟨true, below s (stack s xs ys), stack s xs ys⟩ :: (areas s blocks xs ++ arrayAreas s arrays ys)

/-- What `Works` promises at the return. -/
def EndsWith (free18 : Bool) (kept : Nat) (answer : Answer) (results : List RegBits) (stack : State → Ins blocks → Rows arrays → Nat)
    (value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays) (s : State) (xs : Ins blocks) (ys : Rows arrays) (t : State) : Prop :=
  ∃ g V, atState s g s.regs.SP_EL0 none V t ∧ KeptAbi free18 kept s g ∧
    answer.Holds s g (value s xs ys).1 (lengths arrays ys) ∧ (∀ w ∈ results, w.ok g) ∧ OthersUnchanged s (callAreas stack s xs ys) V ∧
    BlocksAfter s V blocks xs (value s xs ys).2.1 ∧ ArraysAfter s V arrays ys (value s xs ys).2.2

/-- Every run without interruption from a start that meets the premises ends, and with the result of the model. -/
theorem Works.always (h : Works f reaches blocks arrays inputs meet free18 kept answer results allowed stack none value) :
    ∀ (plan : AccessPlan) (E : Env) (s : State), Called f reaches plan E s <| (∀ w ∈ inputs, w.ok s.regs.gpr) → ∀ xs, All E s blocks xs →
      ∀ ys, Supply E s arrays ys → allowed s xs ys → (stack s xs ys ≠ 0 → StackGiven (stack s xs ys) E s) → ApartAll meet (callAreas stack s xs ys) →
      Always plan E s (InAreas (callAreas stack s xs ys)) (fun _ => True) (EndsWith free18 kept answer results stack value s xs ys) :=
  fun plan E s loaded good det start ok xs given ys supply may lent apart =>
    Stops.always (h plan E s loaded good det start ok xs given ys supply may lent apart)

/-- The result when Linux interrupts the call. The premises about the caller's data are those of `Works`. What is asked of the processor, of the kernel and
of the memory stands in `Interruptible`, and that is more than `Works` asks. `fits` and `ok` are tests that the kernel runs. -/
theorem Works.interruptible (h : Works f reaches blocks arrays inputs meet free18 kept answer results allowed stack none value)
    (fits : allFit (f :: reaches) = true) (ok : retryable (f :: reaches) = true) :
    ∀ (plan : AccessPlan) (E : Env) (s : State), Called f reaches plan E s <| (∀ w ∈ inputs, w.ok s.regs.gpr) → ∀ xs, All E s blocks xs →
      ∀ ys, Supply E s arrays ys → allowed s xs ys → (stack s xs ys ≠ 0 → StackGiven (stack s xs ys) E s) → ApartAll meet (callAreas stack s xs ys) →
      Interruptible E s (InAreas (callAreas stack s xs ys)) (fun _ => True) (EndsWith free18 kept answer results stack value s xs ys) :=
  fun plan E s loaded good det start named xs given ys supply may lent apart =>
    Stops.interruptible (h _ (cleared E) s (loaded_cleared (loaded_own_all _ fits plan E loaded)) (safe_cleared good) det start named xs (all_cleared given) ys
      (supply_cleared supply) may (stack_cleared lent) apart) ok good start

/-! ## The two statements that acceptance adds to a certificate -/
/-- Every run without interruption ends, with the result of the model. -/
def EveryRun (f : Code) (reaches : List Code) (blocks : List Block) (arrays : List ArrayArg) (inputs : List RegBits) (meet : List (Nat × Nat × Meet))
    (free18 : Bool) (kept : Nat) (answer : Answer) (results : List RegBits) (allowed : State → Ins blocks → Rows arrays → Prop)
    (stack : State → Ins blocks → Rows arrays → Nat) (value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State), Called f reaches plan E s <| (∀ w ∈ inputs, w.ok s.regs.gpr) → ∀ xs, All E s blocks xs →
    ∀ ys, Supply E s arrays ys → allowed s xs ys → (stack s xs ys ≠ 0 → StackGiven (stack s xs ys) E s) → ApartAll meet (callAreas stack s xs ys) →
    Always plan E s (InAreas (callAreas stack s xs ys)) (fun _ => True) (EndsWith free18 kept answer results stack value s xs ys)

/-- What holds when Linux interrupts the call. -/
def WhenInterrupted (f : Code) (reaches : List Code) (blocks : List Block) (arrays : List ArrayArg) (inputs : List RegBits) (meet : List (Nat × Nat × Meet))
    (free18 : Bool) (kept : Nat) (answer : Answer) (results : List RegBits) (allowed : State → Ins blocks → Rows arrays → Prop)
    (stack : State → Ins blocks → Rows arrays → Nat) (value : State → Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State), Called f reaches plan E s <| (∀ w ∈ inputs, w.ok s.regs.gpr) → ∀ xs, All E s blocks xs →
    ∀ ys, Supply E s arrays ys → allowed s xs ys → (stack s xs ys ≠ 0 → StackGiven (stack s xs ys) E s) → ApartAll meet (callAreas stack s xs ys) →
    Interruptible E s (InAreas (callAreas stack s xs ys)) (fun _ => True) (EndsWith free18 kept answer results stack value s xs ys)

variable {anyOf : List (Slice × Ranges)} {shifts : List (Root × Nat × Nat)} {maxStack : Nat}

theorem Certified.everyRun (h : Certified f reaches blocks arrays inputs meet free18 kept answer results anyOf shifts allowed stack maxStack none value) :
    EveryRun f reaches blocks arrays inputs meet free18 kept answer results allowed stack value := h.works.always

theorem Certified.whenInterrupted (h : Certified f reaches blocks arrays inputs meet free18 kept answer results anyOf shifts allowed stack maxStack none value)
    (fits : allFit (f :: reaches) = true) (ok : retryable (f :: reaches) = true) :
    WhenInterrupted f reaches blocks arrays inputs meet free18 kept answer results allowed stack value := h.works.interruptible fits ok

end CertiFFI.Card.Entry.CallSafety.Claim.Memory
end
