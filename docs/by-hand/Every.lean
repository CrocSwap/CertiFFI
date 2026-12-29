module
public import CertiFFI.Card.Entry.CallSafety.Anywhere
public import CertiFFI.Card.Entry.CallSafety.StepLimit
public import CertiFFI.Card.Entry.CallSafety.InterruptedClaim
public import CertiFFI.Card.Entry.CallSafety.RetryPlan
public import CertiFFI.Card.Entry.CallSafety.WorksCleared

/-! From a finished proof to two stronger statements, for five claim texts. For `FrameSigned` and `WorksSigned`
there is only the first one. Nothing about the instructions is proved again.
`always`: every run without interruption. `interrupted`: the calls that Linux interrupts. See every-run.md. -/
@[expose] public noncomputable section
namespace Every
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Entry.CallSafety.RetryPlan
open CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export IsaWitness.Std
set_option autoImplicit false

variable {bits : Nat} {f : Code} {reaches : List Code} {kept result frame : Nat}

/-! ## Numbers only -/
section Scalar
variable {steps : State → Nat} {value : State → BitVec bits}
abbrev ScalarDone (kept result : Nat) (value : State → BitVec bits) (s t : State) : Prop :=
  ∃ g, atState s g s.regs.SP_EL0 none (memory s) t ∧ Kept kept s g ∧ reg bits g result = value s

theorem Scalar.always (h : Scalar bits f reaches kept result steps value) :
    ∀ (plan : AccessPlan) (E : Env) (s : State), Called f reaches plan E s <|
      Always plan E s (fun _ => False) (fun n => n = steps s) (ScalarDone kept result value s) :=
  fun plan E s l good det start => (h plan E s l good det start).always rfl

theorem Scalar.interrupted (h : Scalar bits f reaches kept result steps value) (ok : retryable (f :: reaches) = true) :
    ∀ (E : Env) (s : State), Called f reaches (planOf (f :: reaches)) E s <|
      Interruptible E s (fun _ => False) (fun n => n = steps s) (ScalarDone kept result value s) :=
  fun E s l good det start =>
    (h _ (Interrupted.cleared E) s (loaded_cleared l) (safe_cleared good) det start).interruptible rfl ok good start
end Scalar

/-! ## Structs that are only read -/
section ReadsBlocks
variable {blocks : List Block} {steps : State → Ins blocks → Nat} {value : State → Ins blocks → BitVec bits}
abbrev BlocksDone (kept result : Nat) (value : State → Ins blocks → BitVec bits) (s : State) (xs : Ins blocks) (t : State) : Prop :=
  ∃ g, atState s g s.regs.SP_EL0 none (memory s) t ∧ Kept kept s g ∧ reg bits g result = value s xs

theorem ReadsBlocks.always (h : ReadsBlocks bits f blocks kept result steps value) :
    ∀ (plan : AccessPlan) (E : Env) (s : State), Called f [] plan E s <| ∀ xs, All s blocks xs →
      Always plan E s (InAreas (areas s blocks xs)) (fun n => n = steps s xs) (BlocksDone kept result value s xs) :=
  fun plan E s l good det start xs given => (h plan E s l good det start xs given).always rfl

theorem ReadsBlocks.interrupted (h : ReadsBlocks bits f blocks kept result steps value) (ok : retryable [f] = true) :
    ∀ (E : Env) (s : State), Called f [] (planOf [f]) E s <| ∀ xs, All s blocks xs →
      Interruptible E s (InAreas (areas s blocks xs)) (fun n => n = steps s xs) (BlocksDone kept result value s xs) :=
  fun E s l good det start xs given =>
    (h _ (Interrupted.cleared E) s (loaded_cleared l) (safe_cleared good) det start xs given).interruptible rfl ok good start
end ReadsBlocks

/-! ## The function's own stack, and calls of other functions -/
section Frame
variable {steps : State → Nat} {value : State → BitVec bits}
abbrev bottom (s : State) (frame : Nat) : BitVec 64 := s.regs.SP_EL0 - BitVec.ofNat 64 frame
abbrev Room (s : State) (frame : Nat) : Prop :=
  frame ≤ s.regs.SP_EL0.toNat ∧ s.regs.SP_EL0.toNat ≤ 2^55 ∧ s.regs.SP_EL0.toNat % 16 = 0
abbrev FrameDone (kept result frame : Nat) (value : State → BitVec bits) (s t : State) : Prop :=
  ∃ g V, atState s g s.regs.SP_EL0 none V t ∧ Kept kept s g ∧
    Versions.Effect (memory s) V (bottom s frame) frame ∧ reg bits g result = value s

theorem Frame.always (h : Frame bits f kept result frame steps value) :
    ∀ (plan : AccessPlan) (E : Env) (s : State), Called f [] plan E s <| ByteBudget E s (bottom s frame) frame → Room s frame →
      Always plan E s (KitMem.InFootX (bottom s frame) frame) (fun n => n = steps s) (FrameDone kept result frame value s) :=
  fun plan E s l good det start grant room => (h plan E s l good det start grant room).always rfl

/-- For a function that signs its return address. There is no `interrupted` for it. -/
theorem FrameSigned.always (h : FrameSigned bits f kept result frame steps value) :
    ∀ (plan : AccessPlan) (E : Env) (s : State), Called f [] plan E s <| CanSign s → ByteBudget E s (bottom s frame) frame → Room s frame →
      Always plan E s (KitMem.InFootX (bottom s frame) frame) (fun n => n = steps s) (FrameDone kept result frame value s) :=
  fun plan E s l good det start sign grant room => (h plan E s l good det start sign grant room).always rfl

theorem Frame.interrupted (h : Frame bits f kept result frame steps value) (ok : retryable [f] = true) :
    ∀ (E : Env) (s : State), Called f [] (planOf [f]) E s <| ByteBudget E s (bottom s frame) frame → Room s frame →
      Interruptible E s (KitMem.InFootX (bottom s frame) frame) (fun n => n = steps s) (FrameDone kept result frame value s) :=
  fun E s l good det start grant room =>
    (h _ (Interrupted.cleared E) s (loaded_cleared l) (safe_cleared good) det start (budget_cleared grant) room).interruptible
      rfl ok good start

theorem Calls.always (h : Calls bits f reaches kept result frame steps value) :
    ∀ (plan : AccessPlan) (E : Env) (s : State), Called f reaches plan E s <| ByteBudget E s (bottom s frame) frame → Room s frame →
      Always plan E s (KitMem.InFootX (bottom s frame) frame) (fun n => n = steps s) (FrameDone kept result frame value s) :=
  fun plan E s l good det start grant room => (h plan E s l good det start grant room).always rfl

/-- `ok` is about the instructions of the called functions, too. -/
theorem Calls.interrupted (h : Calls bits f reaches kept result frame steps value) (ok : retryable (f :: reaches) = true) :
    ∀ (E : Env) (s : State), Called f reaches (planOf (f :: reaches)) E s <| ByteBudget E s (bottom s frame) frame → Room s frame →
      Interruptible E s (KitMem.InFootX (bottom s frame) frame) (fun n => n = steps s) (FrameDone kept result frame value s) :=
  fun E s l good det start grant room =>
    (h _ (Interrupted.cleared E) s (loaded_cleared l) (safe_cleared good) det start (budget_cleared grant) room).interruptible
      rfl ok good start
end Frame

/-! ## `Works`: structs that are written or followed, arrays, stack, calls -/
section Works
open CertiFFI.Card.Entry.CallSafety.Claim.Memory
variable {blocks : List Memory.Block} {arrays : List ArrayArg} {inputs results : List RegBits} {meet : List (Nat × Nat × Meet)}
  {free18 : Bool} {answer : Answer} {allowed : State → Memory.Ins blocks → Rows arrays → Prop}
  {stack : State → Memory.Ins blocks → Rows arrays → Nat} {steps : Option (State → Memory.Ins blocks → Rows arrays → Nat)}
  {value : State → Memory.Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays}

/-- The number of instructions, if the claim names it. -/
abbrev Counted (steps : Option Nat) (n : Nat) : Prop := ∀ k, steps = some k → n = k
/-- All memory that the call may touch: the stack bytes, then the structs, then the arrays. -/
abbrev touched (s : State) (n : Nat) (xs : Memory.Ins blocks) (ys : Rows arrays) : List Memory.Area :=
  ⟨true, below s n, n⟩ :: (Memory.areas s blocks xs ++ arrayAreas s arrays ys)
abbrev WorksDone (free18 : Bool) (kept : Nat) (answer : Answer) (results : List RegBits)
    (value : State → Memory.Ins blocks → Rows arrays → answer.Value × Outs blocks × Results arrays) (n : Nat)
    (s : State) (xs : Memory.Ins blocks) (ys : Rows arrays) (t : State) : Prop :=
  ∃ g V, atState s g s.regs.SP_EL0 none V t ∧ KeptAbi free18 kept s g ∧
    answer.Holds s g (value s xs ys).1 (lengths arrays ys) ∧ (∀ w ∈ results, w.ok g) ∧ OthersUnchanged s (touched s n xs ys) V ∧
    BlocksAfter s V blocks xs (value s xs ys).2.1 ∧ ArraysAfter s V arrays ys (value s xs ys).2.2

theorem Works.always (h : Works f reaches blocks arrays inputs meet free18 kept answer results allowed stack steps value) :
    ∀ (plan : AccessPlan) (E : Env) (s : State), Called f reaches plan E s <|
      (∀ w ∈ inputs, w.ok s.regs.gpr) → ∀ xs, Memory.All E s blocks xs → ∀ ys, Supply E s arrays ys → allowed s xs ys →
      (stack s xs ys ≠ 0 → StackGiven (stack s xs ys) E s) → ApartAll meet (touched s (stack s xs ys) xs ys) →
      Always plan E s (Memory.InAreas (touched s (stack s xs ys) xs ys)) (Counted (steps.map fun k => k s xs ys))
        (WorksDone free18 kept answer results value (stack s xs ys) s xs ys) := by
  intro plan E s l good det start ranges xs all ys supply ok grant apart
  have done := h plan E s l good det start ranges xs all ys supply ok grant apart
  revert done
  generalize steps.map (fun k => k s xs ys) = count
  intro done low lr
  cases count with
  | none =>
    obtain ⟨n, t, _, rest⟩ := Stops.always done low lr
    exact ⟨n, t, (fun _ e => nomatch e), rest⟩
  | some k => exact Returns.always (fits := Counted (some k)) done (fun _ e => Option.some.inj e) low lr

/-- For a function that signs its return address. There is no `interrupted` for it. -/
theorem WorksSigned.always (h : WorksSigned f reaches blocks arrays inputs meet free18 kept answer results allowed stack steps value) :
    ∀ (plan : AccessPlan) (E : Env) (s : State), Called f reaches plan E s <| CanSign s →
      (∀ w ∈ inputs, w.ok s.regs.gpr) → ∀ xs, Memory.All E s blocks xs → ∀ ys, Supply E s arrays ys → allowed s xs ys →
      (stack s xs ys ≠ 0 → StackGiven (stack s xs ys) E s) → ApartAll meet (touched s (stack s xs ys) xs ys) →
      Always plan E s (Memory.InAreas (touched s (stack s xs ys) xs ys)) (Counted (steps.map fun k => k s xs ys))
        (WorksDone free18 kept answer results value (stack s xs ys) s xs ys) := by
  intro plan E s l good det start sign ranges xs all ys supply ok grant apart
  have done := h plan E s l good det start sign ranges xs all ys supply ok grant apart
  revert done
  generalize steps.map (fun k => k s xs ys) = count
  intro done low lr
  cases count with
  | none =>
    obtain ⟨n, t, _, rest⟩ := Stops.always done low lr
    exact ⟨n, t, (fun _ e => nomatch e), rest⟩
  | some k => exact Returns.always (fits := Counted (some k)) done (fun _ e => Option.some.inj e) low lr

theorem Works.interrupted (h : Works f reaches blocks arrays inputs meet free18 kept answer results allowed stack steps value)
    (ok : retryable (f :: reaches) = true) :
    ∀ (E : Env) (s : State), Called f reaches (planOf (f :: reaches)) E s <|
      (∀ w ∈ inputs, w.ok s.regs.gpr) → ∀ xs, Memory.All E s blocks xs → ∀ ys, Supply E s arrays ys → allowed s xs ys →
      (stack s xs ys ≠ 0 → StackGiven (stack s xs ys) E s) → ApartAll meet (touched s (stack s xs ys) xs ys) →
      Interruptible E s (Memory.InAreas (touched s (stack s xs ys) xs ys)) (Counted (steps.map fun k => k s xs ys))
        (WorksDone free18 kept answer results value (stack s xs ys) s xs ys) := by
  intro E s l good det start ranges xs all ys supply fine grant apart
  have done := h _ (Interrupted.cleared E) s (loaded_cleared l) (safe_cleared good) det start ranges xs (all_cleared all) ys
    (supply_cleared supply) fine (stack_cleared grant) apart
  revert done
  generalize steps.map (fun k => k s xs ys) = count
  intro done
  cases count with
  | none =>
    intro low lr _ _ _ code data entry
    obtain ⟨n, rest⟩ := done low lr
    exact Interrupted.cover good start code data (retries ok) entry (show Counted none n from fun _ e => nomatch e) rest
  | some k => exact Returns.interruptible (fits := Counted (some k)) done (fun _ e => Option.some.inj e) ok good start
end Works
end Every
end
