/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.Export.Core
public noncomputable section
/-! Closure rules for a property of Sail programs that a user-exception handler
keeps. Copied from IsaWitness `Std/MemModel/Bridge/Closure.lean`. The one change
is the catch rule: the original asks for every handler of every error, which a
property about failed reads does not survive. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure (M St)

set_option Elab.async false

namespace CertiFFI.Card.Replayed.Present
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-- Events that neither read nor write memory. -/
@[expose] def quietEvent : Event → Bool
  | .memRead .. => false
  | .memWrite .. => false
  | _ => true

/-- Closure under the primitives and under handlers of user exceptions. -/
structure ClosedUser (P : ∀ {α : Type}, M α → Prop) : Prop where
  pure : ∀ {α : Type} (a : α), P (pure a : M α)
  bind : ∀ {α β : Type} (p : M α) (f : α → M β), P p → (∀ a, P (f a)) → P (p >>= f)
  throw : ∀ {α : Type} (e : Sail.Error ArmFull.exception), P (EStateM.throw e : M α)
  readReg : ∀ {α : Type} (r : RegisterRef ArmFull.Regs α), P (readReg r : M α)
  writeReg : ∀ {α : Type} (r : RegisterRef ArmFull.Regs α) (v : α), P (writeReg r v : M PUnit)
  logEvent : ∀ (e : Sail.ConcurrencyInterfaceV1.Event), quietEvent e = true →
    P (Sail.ConcurrencyInterfaceV1.PreSail.logEvent e : M Unit)
  occLabel : ∀ (n : Nat), P (occLabel n : M ChoiceLabel)
  chooseAt : ∀ (q : Sail.Primitive) (l : ChoiceLabel),
    P (Sail.ConcurrencyInterfaceV1.PreSail.chooseAt q l : M q.reflect)
  choose : ∀ (q : Sail.Primitive), P (Sail.ConcurrencyInterfaceV1.PreSail.choose q : M q.reflect)
  memRead : ∀ {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak),
    P (Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_read req : M _)
  memWrite : ∀ {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_write_request n vasize (BitVec pa_size) ts Arch.arch_ak),
    P (Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_write req : M _)
  tryUser : ∀ {α : Type} (p : M α) (h : ArmFull.exception → M α), P p → (∀ u, P (h u)) →
    P (Sail.ConcurrencyInterfaceV1.PreSail.sailTryCatch p h : M α)

section Generic
variable {P : ∀ {α : Type}, M α → Prop} (C : ClosedUser P)
include C

theorem sailTryCatchG {α : Type} (p : M α) (h : ArmFull.exception → M α) (hp : P p)
    (hh : ∀ u, P (h u)) :
    P (Sail.ConcurrencyInterfaceV1.PreSail.sailTryCatch p h : M α) := C.tryUser p h hp hh

/-- Well-founded recursion on a `Nat` measure (`f._unary` of a Sail function with `termination_by`):
the
property holds for the fixpoint if each unfolding step keeps it given it for every recursive call.
-/
theorem natFixG {α : Sort _} {β : Type} (h : α → Nat)
    (F : (x : α) → ((y : α) → InvImage (· < ·) h y x → M β) → M β)
    (hF : ∀ x (rec : (y : α) → InvImage (· < ·) h y x → M β), (∀ y hy, P (rec y hy)) → P (F x rec))
        (x : α) :
    P (WellFounded.Nat.fix (motive := fun _ => M β) h F x) := by
  suffices H : ∀ n x, h x < n → P (WellFounded.Nat.fix (motive := fun _ => M β) h F x) from
    H _ x (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro x hx; exact absurd hx (Nat.not_lt_zero _)
  | succ n ih =>
    intro x hx
    rw [WellFounded.Nat.fix_eq]
    exact hF x _ (fun y hy => ih y (Nat.lt_of_lt_of_le hy (Nat.le_of_lt_succ hx)))

/-- `ArmFull.sailTryCatch` (the ArmFull specialisation the generated code calls). -/
theorem armTryCatchG {α : Type} (p : M α) (h : ArmFull.exception → M α) (hp : P p) (hh : ∀ u, P (h
    u)) :
    P (ArmFull.sailTryCatch p h : M α) := by
  unfold ArmFull.sailTryCatch
  exact sailTryCatchG C p h hp hh

theorem iteG {α : Type} (c : Prop) {inst : Decidable c} (p q : M α) (hp : P p) (hq : P q) :
    P (@ite _ c inst p q) := by
  by_cases hc : c
  · rw [if_pos hc]; exact hp
  · rw [if_neg hc]; exact hq

theorem diteG {α : Type} (c : Prop) {inst : Decidable c} (p : c → M α) (q : ¬ c → M α)
    (hp : ∀ h, P (p h)) (hq : ∀ h, P (q h)) : P (@dite _ c inst p q) := by
  by_cases hc : c
  · rw [dif_pos hc]; exact hp hc
  · rw [dif_neg hc]; exact hq hc

theorem mapG {α β : Type} (f : α → β) (p : M α) (hp : P p) : P (f <$> p) := by
  have : (f <$> p) = (p >>= fun a => pure (f a)) := rfl
  rw [this]
  exact C.bind _ _ hp (fun _ => C.pure _)

theorem ndrecG {γ β : Type} {a b : γ} (m : M β) (h : b = a) (hm : P m) :
    P (@Eq.ndrec_symm γ a (fun _ => M β) m b h) := by
  subst h; exact hm

/-! ### ExceptT (Sail's early-return blocks), stated on `ExceptT.run` -/

theorem bindE {ε α β : Type} (x : ExceptT ε M α) (f : α → ExceptT ε M β) (hx : P x.run)
    (hf : ∀ a, P (f a).run) : P (x >>= f).run := by
  show P (x.run >>= ExceptT.bindCont f)
  refine C.bind _ _ hx (fun r => ?_)
  cases r with
  | error e => exact C.pure _
  | ok a => exact hf a

theorem pureE {ε α : Type} (a : α) : P (pure a : ExceptT ε M α).run := C.pure _

theorem throwE {ε α : Type} (e : ε) : P (throw e : ExceptT ε M α).run := C.pure _

theorem liftE {ε α : Type} (m : M α) (hm : P m) : P (ExceptT.lift m : ExceptT ε M α).run :=
  mapG C _ _ hm

theorem monadLiftE {ε α : Type} (m : M α) (hm : P m) : P (monadLift m : ExceptT ε M α).run :=
  mapG C _ _ hm

theorem iteE {ε α : Type} (c : Prop) {inst : Decidable c} (p q : ExceptT ε M α) (hp : P p.run) (hq :
    P q.run) :
    P (@ite _ c inst p q).run := by
  by_cases hc : c
  · rw [if_pos hc]; exact hp
  · rw [if_neg hc]; exact hq

theorem diteE {ε α : Type} (c : Prop) {inst : Decidable c} (p : c → ExceptT ε M α) (q : ¬ c →
    ExceptT ε M α)
    (hp : ∀ h, P (p h).run) (hq : ∀ h, P (q h).run) : P (@dite _ c inst p q).run := by
  by_cases hc : c
  · rw [dif_pos hc]; exact hp hc
  · rw [dif_neg hc]; exact hq hc

theorem mapE {ε α β : Type} (f : α → β) (x : ExceptT ε M α) (hx : P x.run) : P (f <$> x).run := by
  show P (ExceptT.map f x).run
  simp only [ExceptT.map, ExceptT.run_mk]
  refine C.bind _ _ hx (fun r => ?_)
  cases r <;> exact C.pure _

theorem runME {α : Type} (m : PreSailME ArmFull.Regs oracleChoiceSource ArmFull.exception α α) (hm :
    P m.run) :
    P (Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run m) := by
  unfold Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run
  refine C.bind _ _ hm (fun r => ?_)
  rcases r with (e | e) | e
  · exact C.throw _
  · exact C.pure _
  · exact C.pure _

theorem runSME {α : Type} (m : ArmFull.SailME α α) (hm : P (ExceptT.run m)) : P (ArmFull.SailME.run
    m) := by
  unfold ArmFull.SailME.run
  exact runME C m hm

theorem throwSME {ε α : Type} (e : ε) : P (ExceptT.run (ArmFull.SailME.throw e : ArmFull.SailME ε
    α)) := by
  unfold ArmFull.SailME.throw Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.throw
  exact C.pure _

/-! ### Library functions built from the primitives -/

theorem assertG (b : Bool) (msg : String) : P (Sail.ConcurrencyInterfaceV1.PreSail.assert b msg : M
    Unit) := by
  unfold Sail.ConcurrencyInterfaceV1.PreSail.assert
  cases b
  · exact C.throw _
  · exact C.pure _

theorem pickG {α : Type} (l : ChoiceLabel) (xs : List α) :
    P (Sail.ConcurrencyInterfaceV1.PreSail.internal_pick_at l xs : M α) := by
  cases xs with
  | nil => exact C.throw _
  | cons a rest =>
    show P (Sail.ConcurrencyInterfaceV1.PreSail.chooseAt (.fin rest.length) l >>= fun idx =>
        pure ((a :: rest).get idx))
    exact C.bind _ _ (C.chooseAt _ _) (fun _ => C.pure _)

theorem rangeG (l : ChoiceLabel) (lo hi : Int) :
    P (Sail.ConcurrencyInterfaceV1.PreSail.undefined_range_at l lo hi : M Int) := by
  unfold Sail.ConcurrencyInterfaceV1.PreSail.undefined_range_at
  refine iteG C _ _ _ ?_ (C.throw _)
  exact C.bind _ _ (C.chooseAt _ _) (fun _ => C.pure _)

theorem forMG {β : Type} (l : List β) (f : β → M PUnit) (hf : ∀ b, P (f b)) : P (List.forM l f) :=
    by
  induction l with
  | nil => exact C.pure _
  | cons b bs ih => exact C.bind _ _ (hf b) (fun _ => ih)

theorem memWriteG {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_write_request n vasize (BitVec pa_size) ts Arch.arch_ak) :
    P (Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_write req : M _) := C.memWrite req

/-! ### Loops -/

theorem forInListG {σ β : Type} (l : List σ) (b : β) (f : σ → β → M (ForInStep β))
    (hf : ∀ a b, P (f a b)) : P (forIn l b f) := by
  induction l generalizing b with
  | nil => simp only [List.forIn_nil]; exact C.pure _
  | cons a rest ih =>
    rw [List.forIn_cons]
    refine C.bind _ _ (hf a b) (fun r => ?_)
    cases r with
    | done b' => exact C.pure _
    | yield b' => exact ih b'

theorem forInListE {ε σ β : Type} (l : List σ) (b : β) (f : σ → β → ExceptT ε M (ForInStep β))
    (hf : ∀ a b, P (f a b).run) : P (forIn l b f).run := by
  induction l generalizing b with
  | nil => simp only [List.forIn_nil]; exact pureE C _
  | cons a rest ih =>
    rw [List.forIn_cons]
    refine bindE C _ _ (hf a b) (fun r => ?_)
    cases r with
    | done b' => exact pureE C _
    | yield b' => exact ih b'

theorem intLoopG {β : Type} (range : IntRange) (f : (i : Int) → i ∈ range → β → M (ForInStep β))
    (hf : ∀ i h b, P (f i h b)) (b : β) (i : Int) (hs : (i - range.start) % range.step = 0) :
    P (IntRange.forIn'.loop range f b i hs) := by
  -- Strong induction on the loop's termination measure, not `loop.induct`: realising
  -- `IntRange.forIn'.loop.induct` here as well as in `ModelIface.Core.P.Model.Closure.Core`
  -- made the two modules impossible to import together (D2311 M1).
  have key : ∀ (n : Nat) (b : β) (i : Int) (hs : (i - range.start) % range.step = 0),
      (if range.step > 0 then (range.stop - i + 1).toNat else (i - range.stop + 1).toNat) ≤ n →
      P (IntRange.forIn'.loop range f b i hs) := by
    intro n
    induction n with
    | zero =>
      intro b i hs hn
      rw [IntRange.forIn'.loop.eq_1]
      split
      · rename_i hmem
        exfalso
        simp only [Membership.mem] at hmem
        split at hn <;> simp_all <;> omega
      · exact C.pure _
    | succ n ih =>
      intro b i hs hn
      rw [IntRange.forIn'.loop.eq_1]
      split
      · rename_i hmem
        refine C.bind _ _ (hf _ _ _) (fun r => ?_)
        cases r with
        | done b' => exact C.pure _
        | yield b' =>
          apply ih
          have := range.step_pos
          simp only [Membership.mem] at hmem
          split at hn <;> split <;> simp_all <;> omega
      · exact C.pure _
  exact key _ b i hs (Nat.le_refl _)

theorem intLoopE {ε β : Type} (range : IntRange) (f : (i : Int) → i ∈ range → β → ExceptT ε M
    (ForInStep β))
    (hf : ∀ i h b, P (f i h b).run) (b : β) (i : Int) (hs : (i - range.start) % range.step = 0) :
    P (IntRange.forIn'.loop range f b i hs).run := by
  -- As `intLoopG`: strong induction on the measure, not `loop.induct`.
  have key : ∀ (n : Nat) (b : β) (i : Int) (hs : (i - range.start) % range.step = 0),
      (if range.step > 0 then (range.stop - i + 1).toNat else (i - range.stop + 1).toNat) ≤ n →
      P (IntRange.forIn'.loop range f b i hs).run := by
    intro n
    induction n with
    | zero =>
      intro b i hs hn
      rw [IntRange.forIn'.loop.eq_1]
      split
      · rename_i hmem
        exfalso
        simp only [Membership.mem] at hmem
        split at hn <;> simp_all <;> omega
      · exact pureE C _
    | succ n ih =>
      intro b i hs hn
      rw [IntRange.forIn'.loop.eq_1]
      split
      · rename_i hmem
        refine bindE C _ _ (hf _ _ _) (fun r => ?_)
        cases r with
        | done b' => exact pureE C _
        | yield b' =>
          apply ih
          have := range.step_pos
          simp only [Membership.mem] at hmem
          split at hn <;> split <;> simp_all <;> omega
      · exact pureE C _
  exact key _ b i hs (Nat.le_refl _)

theorem forInIntG {β : Type} (r : IntRange) (b : β) (f : Int → β → M (ForInStep β))
    (hf : ∀ a b, P (f a b)) : P (forIn r b f) := by
  show P (IntRange.forIn' r b (fun a _ c => f a c))
  unfold IntRange.forIn'
  exact intLoopG C _ _ (fun i _ c => hf i c) _ _ _

theorem forInIntE {ε β : Type} (r : IntRange) (b : β) (f : Int → β → ExceptT ε M (ForInStep β))
    (hf : ∀ a b, P (f a b).run) : P (forIn r b f).run := by
  show P (IntRange.forIn' r b (fun a _ c => f a c)).run
  unfold IntRange.forIn'
  exact intLoopE C _ _ (fun i _ c => hf i c) _ _ _

theorem realG {R : Type} [SailReal R] (l : ChoiceLabel) : P (ArmFull.undefined_real_at (R := R) l ()
    : M R) := by
  unfold ArmFull.undefined_real_at Sail.ConcurrencyInterfaceV1.PreSail.undefined_int_at
    Sail.ConcurrencyInterfaceV1.PreSail.undefined_nat_at
  exact C.bind _ _ (C.chooseAt _ _) (fun _ => C.bind _ _ (C.chooseAt _ _) (fun _ => C.pure _))

theorem sqrtG {R : Type} [SailReal R] (x : R) : P (ArmFull.sqrt_real x : M R) := by
  unfold ArmFull.sqrt_real
  split
  · exact C.pure _
  · exact C.throw _

theorem fuelOutG {α : Type} : P (ArmFull.loopFuelExhausted () : M α) := by
  unfold ArmFull.loopFuelExhausted; exact C.throw _

theorem untilG {α : Type} (fuel : Nat) (cond : α → M Bool) (init : α) (f : α → M α)
    (hc : ∀ a, P (cond a)) (hf : ∀ a, P (f a)) : P (ArmFull.sailUntilFuelM fuel cond init f) := by
  induction fuel generalizing init with
  | zero => rw [ArmFull.sailUntilFuelM]; exact fuelOutG C
  | succ n ih =>
    rw [ArmFull.sailUntilFuelM]
    exact C.bind _ _ (hf _) (fun x => C.bind _ _ (hc x) (fun _ => iteG C _ _ _ (C.pure _) (ih _)))

theorem untilE {ε α : Type} (fuel : Nat) (cond : α → ExceptT ε M Bool) (init : α) (f : α → ExceptT ε
    M α)
    (hc : ∀ a, P (cond a).run) (hf : ∀ a, P (f a).run) :
    P (ArmFull.sailUntilFuelM fuel cond init f).run := by
  induction fuel generalizing init with
  | zero => rw [ArmFull.sailUntilFuelM]; exact monadLiftE C _ (fuelOutG C)
  | succ n ih =>
    rw [ArmFull.sailUntilFuelM]
    exact bindE C _ _ (hf _) (fun x =>
        bindE C _ _ (hc x) (fun _ => iteE C _ _ _ (pureE C _) (ih _)))

theorem whileG {α : Type} (fuel : Nat) (cond : α → M Bool) (init : α) (f : α → M α)
    (hc : ∀ a, P (cond a)) (hf : ∀ a, P (f a)) : P (ArmFull.sailWhileFuelM fuel cond init f) := by
  induction fuel generalizing init with
  | zero => rw [ArmFull.sailWhileFuelM]; exact fuelOutG C
  | succ n ih =>
    rw [ArmFull.sailWhileFuelM]
    exact C.bind _ _ (hc _) (fun _ => iteG C _ _ _ (C.bind _ _ (hf _) (fun y => ih y)) (C.pure _))

theorem whileE {ε α : Type} (fuel : Nat) (cond : α → ExceptT ε M Bool) (init : α) (f : α → ExceptT ε
    M α)
    (hc : ∀ a, P (cond a).run) (hf : ∀ a, P (f a).run) :
    P (ArmFull.sailWhileFuelM fuel cond init f).run := by
  induction fuel generalizing init with
  | zero => rw [ArmFull.sailWhileFuelM]; exact monadLiftE C _ (fuelOutG C)
  | succ n ih =>
    rw [ArmFull.sailWhileFuelM]
    exact bindE C _ _ (hc _) (fun _ =>
        iteE C _ _ _ (bindE C _ _ (hf _) (fun y => ih y)) (pureE C _))

end Generic

end CertiFFI.Card.Replayed.Present
