/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.Retry

/-! # User L2 (M9) Fault ordering for the SIMD control wrappers and BTI decode. -/

@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Model
open IsaWitness.Forms IsaWitness.Forms.Impl IsaWitness.Forms.Impl.SimdControlFacts
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry

namespace CertiFFI.Card.Execution.Release.Export.Faults
set_option autoImplicit false

/-- The explicit return argument matters even under a valid entry context. -/
def FaultArg : ∀ {α : Type}, State → Call α → Prop
  | _, u, .exc (.takeException _ _ ret off) => ret = u.regs._PC ∧ off = 0
  | _, _, _ => True

def nonDirect (ks : List CallKind) : List CallKind :=
  ks.filter (fun k => k != .takeException)

def simpleKinds : List CallKind :=
  [.branchTargetException, .barrier, .barrierExt, .query, .spAlignmentFault, .alignmentAbort,
   .fpAccessTrap, .systemAccessTrap]

def FaultOrder (p : Prog) : Prop :=
  ErrorOrder p ∧ ∀ G, p.CallArgs @FaultArg G

namespace FaultOrder
theorem done : FaultOrder .done := ⟨trivial, fun _ => trivial⟩
theorem fail {e : State → exception} : FaultOrder (.raise e) := ⟨trivial, fun _ => trivial⟩
theorem choice {α : Type} {site : Nat} {u : Undef α} {k : α → Prog}
    (h : ∀ v, FaultOrder (k v)) : FaultOrder (.choose site u k) :=
  ⟨fun v => (h v).1, fun _ v => (h v).2 _⟩
theorem call {α : Type} {c : State → Call α} {k : α → Prog}
    (nt : ∀ s, ¬ PartTakenTerm (c s)) (fa : ∀ s, FaultArg s (c s))
    (h : ∀ v, FaultOrder (k v)) : FaultOrder (.call c k) :=
  ⟨Or.inl ⟨nt, fun v => (h v).1⟩, fun _ => And.intro (fun s _ => fa s) (fun v => (h v).2 _)⟩
theorem write {g fp} : FaultOrder (.setRegs g fp .done) :=
  ⟨Or.inr ⟨Prog.Calls.done, Prog.Raises.done⟩, fun _ => trivial⟩
theorem closed : ControlClosed FaultOrder where
  test h g := ⟨And.intro h.1 g.1, fun _ => And.intro (h.2 _) (g.2 _)⟩
  bump h := ⟨h.1, fun _ => h.2 _⟩

-- CORE: the direct streaming trap always passes the current PC and offset zero,
-- even after the three draws constructing its exception record.
theorem streaming : FaultOrder Impl.SimdAccess.streamingTrap :=
  IsaWitness.Forms.Kit.Raises.Facts.streamingTrap closed
    (fun _ => choice fun _ => choice fun _ => choice fun _ =>
    call (fun _ h => h) (fun _ => And.intro rfl rfl) (fun _ => done))

theorem fpen {p : Prog} (h : FaultOrder p) : FaultOrder (Impl.SimdAccess.checkFpen p) :=
  IsaWitness.Forms.Kit.Raises.Facts.checkFpen closed h
    (fun _ => call (fun _ h => h) (fun _ => trivial) (fun _ => done)) fail

theorem adv {p : Prog} (h : FaultOrder p) : FaultOrder (Impl.SimdAccess.checkAdvSimd p) :=
  fpen (IsaWitness.Forms.Kit.Raises.Facts.checkStreaming closed h streaming)

theorem writeV {n : Nat} (i : Fin 32) (value : Regs → BitVec n) :
    FaultOrder (Impl.SimdReg.writeV i value) :=
  closed.test (lengthSetup closed true (askEnabled closed fun _ => choice fun _ => write))
    (lengthSetup closed false (askEnabled closed fun _ => choice fun _ => write))

theorem vector {n : Nat} (sites : List Nat) (i : Fin 32) (value : Regs → BitVec n) :
    FaultOrder (Impl.VectorResult.prog sites i value) := adv (closed.bumps sites (writeV i value))

theorem decode {p : Prog} (see : Int) (ks : List Nat) (h : FaultOrder p) :
    FaultOrder (Impl.BtiStep.decodePrefix see ks p) :=
  ⟨Or.inl ⟨rfl, (closed.bumps ks h).1⟩, fun _ => (closed.bumps ks h).2 _⟩

-- CORE: the BTI-enabled case runs the same body after its optional fault call.
theorem cases {F : Type} (E : Impl.BtiStep.ExecSpec F) (see : Int) (ks : List Nat)
    (h : ∀ x, FaultOrder (E.prog x)) :
    ∀ cs ∈ Impl.BtiStep.cases E see ks,
      ∀ (real : Type) [SailReal real] x, FaultOrder (cs.prog real x) := by
  intro cs hc real _ x
  simp only [Impl.BtiStep.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact decode see ks (h x)
  · exact decode see ks (closed.test (call (fun _ h => h) (fun _ => trivial) (fun _ => h x)) (h x))

-- CORE: the case tags are identical even though the draw list depends on the fields.
theorem fieldCases {F : Type} (E : Impl.BtiStep.ExecSpec F) (see : Int) (ks : F → List Nat)
    (h : ∀ x, FaultOrder (E.prog x)) :
    ∀ cs ∈ Impl.FieldReadyBtiStep.cases E see ks,
      ∀ (real : Type) [SailReal real] x, FaultOrder (cs.prog real x) := by
  intro cs hc real _ x
  simp only [Impl.FieldReadyBtiStep.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact FaultOrder.cases E see (ks x) h (Impl.BtiStep.caseOff E see (ks x))
      (by simp [Impl.BtiStep.cases]) real x
  · exact FaultOrder.cases E see (ks x) h (Impl.BtiStep.caseOn E see (ks x))
      (by simp [Impl.BtiStep.cases]) real x

theorem guarded {c : Prop} [Decidable c] {t e : Prog} (ht : FaultOrder t) (he : FaultOrder e) :
    FaultOrder (if c then t else e) := by split <;> assumption

end FaultOrder

def StaticFaultForm {f : Form} (w : FormWitness f) : Prop :=
  (∀ k ∈ nonDirect w.effects.calls, k ∈ simpleKinds) ∧
  ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, FaultOrder (cs.prog real x)

/-- Indexed by forms so the list can be used to prune the remaining case split. -/
def CheckedFaults (fs : List Form) : Prop :=
  ∀ f ∈ fs, ∀ w : FormWitness f, fullInventory f = some w → StaticFaultForm w

theorem CheckedFaults.nil : CheckedFaults [] := fun _ h => nomatch h

-- CORE: the inventory selects one witness, including its dependent field type.
theorem CheckedFaults.cons {f : Form} (w : FormWitness f) {fs : List Form}
    (eq : fullInventory f = some w) (h : StaticFaultForm w) (rest : CheckedFaults fs) :
    CheckedFaults (f :: fs) := by
  intro g hg v hv
  rcases List.mem_cons.mp hg with rfl | tail
  · obtain rfl := Option.some.inj (eq.symm.trans hv)
    exact h
  · exact rest _ tail _ hv

theorem CheckedFaults.append {fs gs : List Form} (a : CheckedFaults fs) (b : CheckedFaults gs) :
    CheckedFaults (fs ++ gs) :=
  fun f h => (List.mem_append.mp h).elim (a f) (b f)

/-- Check the data before attaching the inventory's correctness proofs. -/
def StaticFaultData {f : Form} (d : FormData f) : Prop :=
  (∀ k ∈ nonDirect d.calls, k ∈ simpleKinds) ∧
  ∀ cs ∈ d.cases, ∀ (real : Type) [SailReal real] x, FaultOrder (cs.prog real x)

theorem CheckedFaults.of_data {f : Form} (d : FormData f) {fs : List Form}
    (eq : fullInstance.data f = some d) (h : StaticFaultData d) (rest : CheckedFaults fs) :
    CheckedFaults (f :: fs) := by
  refine CheckedFaults.cons (fullInstance.valid f d eq).toWitness ?_ h rest
  unfold fullInventory IsaWitness.Forms.Api.Instance.inventory
  split
  · rename_i d' hd
    cases Option.some.inj (hd.symm.trans eq)
    rfl
  · rename_i hd
    rw [eq] at hd
    cases hd

end CertiFFI.Card.Execution.Release.Export.Faults
