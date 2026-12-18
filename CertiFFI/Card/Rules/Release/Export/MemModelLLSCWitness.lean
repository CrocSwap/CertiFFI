/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.MemModelConcurrency
@[expose] public section
/-!
# Non-vacuity witness for run-level LL/SC atomicity (Lane CO stage C2; burn-5 r2 W)

A concrete 2-thread run in Sail log format (one-byte accesses, `c = 0x400`):

| step | agent | Sail accesses |
|---|---|---|
| 0 | thread 0 | `LDXR` `c`, observes 0 (first attempt) |
| 1 | thread 1 | `STR` 5 to `c` (clears thread 0's monitor) |
| 2 | thread 0 | `STXR` FAILS: no memory event (the shape of the OPEN obligation O-StxrFail) |
| 3 | thread 0 | `LDXR` `c`, observes 5 (retry) |
| 4 | thread 0 | `STXR` 6 to `c` succeeds |

Candidate execution `ex`: `rf` init→0, 1→3; `co` = writes of `c` in step order; `rmw` = `lxsx` =
`runLxsxMT` (no per-cycle pairs: every cycle has at most one access).

* `realizesX`, `consistent`: `RealizesRunMTX` and `Cat.Consistent` for every variant (the
  `atomic` axiom holds for the run-level pair).
* `pair`: the retry `LDXR`/`STXR` (steps 3, 4) is a `runLxsxMT` pair; `hnone`: no same-location
  write between them in `po`.
* `failed_attempt_unpaired`: the first `LDXR` (step 0) pairs with no store (the retry `LDXR` is an
  exclusive between), and `failed_stxr_no_event`: step 2 contributes no event.
* `llsc_atomic`: `MemModelConcurrency.lxsx_run_atomic` applied: the successful `STXR`'s write is the
  immediate `co`-successor of thread 1's write that the retry read.
-/

open CertiFFI.Card.Rules.Std.MemModel
open CertiFFI.Card.Rules.Release.Export.MemModelConcurrency
open CertiFFI.Card.Rules.Std.MemModel.Bridge
open CertiFFI.Card.Rules.Std.MemModel.Bridge.RunStep
open CertiFFI.Card.Rules.Std.MemModel.Bridge.RunTrace
open CertiFFI.Card.Rules.Std.MemModel.Conformance
open CertiFFI.Card.Rules.Std.MemModel.Conformance.HwRunStep
open CertiFFI.Card.Rules.Std.MemModel.Conformance.HwRunTrace
open CertiFFI.Card.Rules.Std.MemModel.Conformance.RunEv
namespace CertiFFI.Card.Rules.Release.Export.MemModelLLSCWitness
set_option autoImplicit false
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge IsaWitness.Std.MemModel.Bridge.Thread
open Sail Sail.ConcurrencyInterfaceV1

def wrE (pa : Nat) (b : BitVec 8) (va : Access_variety) (s : Access_strength) :
    Sail.ConcurrencyInterfaceV1.Event :=
  .memWrite pa 1 none (.AK_explicit ⟨va, s⟩) (some b) none
def rdE (pa : Nat) (va : Access_variety) (s : Access_strength) :
    Sail.ConcurrencyInterfaceV1.Event :=
  .memRead pa 1 none (.AK_explicit ⟨va, s⟩) false
def cyc (log : List Sail.ConcurrencyInterfaceV1.Event) (o : BitVec 8) : HwTrace :=
  { log, mem := ∅, obs := fun _ => o, singleThreaded := False }

def run : RunTrace :=
  ⟨∅, [.cycle (cyc [rdE 0x400 .AV_exclusive .AS_normal] 0),
       .cycle (cyc [wrE 0x400 5 .AV_plain .AS_normal] 0),
       .cycle (cyc [] 0),
       .cycle (cyc [rdE 0x400 .AV_exclusive .AS_normal] 5),
       .cycle (cyc [wrE 0x400 6 .AV_exclusive .AS_normal] 0)]⟩

abbrev T := run.toIface
def thr : Nat → Nat := fun i => if i = 1 then 1 else 0

def e0 : Conformance.RunEv T := .step ⟨0, by decide⟩ ⟨.inl ⟨0, by decide⟩, rfl⟩
def e1 : Conformance.RunEv T := .step ⟨1, by decide⟩ ⟨.inl ⟨0, by decide⟩, rfl⟩
def e3 : Conformance.RunEv T := .step ⟨3, by decide⟩ ⟨.inl ⟨0, by decide⟩, rfl⟩
def e4 : Conformance.RunEv T := .step ⟨4, by decide⟩ ⟨.inl ⟨0, by decide⟩, rfl⟩

theorem ev_cases (e : Conformance.RunEv T) :
    (∃ a, e = .init a) ∨ e = e0 ∨ e = e1 ∨ e = e3 ∨ e = e4 := by
  rcases e with a | ⟨⟨k, hk⟩, e⟩
  · exact .inl ⟨a, rfl⟩
  · match k, hk, e with
    | 0, _, ⟨.inl ⟨0, _⟩, _⟩ =>
      exact .inr (.inl rfl)
    | 0, _, ⟨.inr a, h⟩ => simp [Bridge.toIface, toExec, evOf] at h
    | 1, _, ⟨.inl ⟨0, _⟩, _⟩ =>
      exact .inr (.inr (.inl rfl))
    | 1, _, ⟨.inr a, h⟩ => simp [Bridge.toIface, toExec, evOf] at h
    | 2, _, ⟨.inl ⟨n, h⟩, _⟩ => exact absurd h (Nat.not_lt_zero _)
    | 2, _, ⟨.inr a, h⟩ => simp [Bridge.toIface, toExec, evOf] at h
    | 3, _, ⟨.inl ⟨0, _⟩, _⟩ =>
      exact .inr (.inr (.inr (.inl rfl)))
    | 3, _, ⟨.inr a, h⟩ => simp [Bridge.toIface, toExec, evOf] at h
    | 4, _, ⟨.inl ⟨0, _⟩, _⟩ =>
      exact .inr (.inr (.inr (.inr (rfl))))
    | 4, _, ⟨.inr a, h⟩ => simp [Bridge.toIface, toExec, evOf] at h

/-- The failed store-exclusive (step 2) contributes no event. -/
theorem failed_stxr_no_event (e : (T.steps[(⟨2, by decide⟩ : Fin T.steps.length)]).evType) :
    False := by
  rcases e with ⟨⟨n, h⟩ | a, hs⟩
  · exact absurd h (Nat.not_lt_zero _)
  · simp [Bridge.toIface, toExec, evOf] at hs

def key : Conformance.RunEv T → Option (Nat × Nat)
  | .init _ => none
  | .step i e => some (i.val, (runEvLocalIdx run i e).val)
def rank : Conformance.RunEv T → Nat
  | .init _ => 0
  | .step i e => (toLinIdx run i e).val + 1

theorem init_val (a : Addr) : (Conformance.runBaseEvMT T thr (.init a)).val = 0 := by
  simp [Conformance.runBaseEvMT, Conformance.runBaseEv, RunTrace.toIface, memFn, run]

def locOf' : Conformance.RunEv T → Addr
  | .init a => a
  | .step _ _ => 0x400#64

def evW (e : Conformance.RunEv T) : Bool := (Conformance.runBaseEvMT T thr e).isW

def ex : CandidateExec (Conformance.RunEv T) where
  ev := Conformance.runBaseEvMT T thr
  po := Conformance.runPoMT T thr
  rf := fun w r => (w = .init 0x400#64 ∧ key r = some (0, 0)) ∨
    (key w = some (1, 0) ∧ key r = some (3, 0))
  co := fun a b => evW a = true ∧ evW b = true ∧ locOf' a = locOf' b ∧ rank a < rank b
  rmw := rUnion (Conformance.liftCycleRel T (fun tr => tr.base.rmw)) (Conformance.runLxsxMT T thr)
  amo := Conformance.liftCycleRel T (fun tr => tr.base.amo)
  lxsx := rUnion (Conformance.liftCycleRel T (fun tr => tr.base.lxsx))
    (Conformance.runLxsxMT T thr)
  sm := Conformance.liftCycleRel T (fun tr => tr.base.sm)
  iicoData := Conformance.liftCycleRel T (fun tr => tr.base.iicoData)
  iicoCtrl := Conformance.liftCycleRel T (fun tr => tr.base.iicoCtrl)
  iicoOrder := Conformance.liftCycleRel T (fun tr => tr.base.iicoOrder)

abbrev ord : Rel (Conformance.RunEv T) := fun a b => rank a < rank b

theorem loc_ev (e : Conformance.RunEv T) :
    (ex.ev e).loc = some (locOf' e) ∧ (ex.ev e).size = 1 := by
  rcases ev_cases e with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem locRel_iff (v : Variant) (a b : Conformance.RunEv T) :
    ex.locRel v a b ↔ locOf' a = locOf' b := by
  have ha := loc_ev a; have hb := loc_ev b
  unfold CandidateExec.locRel
  split
  · simp only [Event.overlapsLoc, ha.1, hb.1, ha.2, hb.2, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro ⟨h1, h2⟩; exact BitVec.eq_of_toNat_eq (by omega)
    · intro h; rw [h]; omega
  · simp only [Event.sameExactLoc, ha.1, hb.1, beq_iff_eq]

theorem key_rank (a b : Conformance.RunEv T) (p q : Nat × Nat) (hp : key a = some p)
    (hq : key b = some q) (h : p.1 < q.1) : rank a < rank b := by
  rcases ev_cases a with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl <;>
    rcases ev_cases b with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl <;> cases hp <;> cases hq <;>
    first | decide | exact absurd h (by decide)

theorem rank_eq_loc (a b : Conformance.RunEv T) (h : rank a = rank b)
    (hl : locOf' a = locOf' b) : a = b := by
  rcases ev_cases a with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl <;>
    rcases ev_cases b with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | (cases hl; rfl)
    | exact absurd h (Nat.ne_of_lt (Nat.succ_pos _))
    | exact absurd h (Nat.ne_of_lt (Nat.succ_pos _)).symm
    | exact absurd h (by decide)

theorem po_ord (a b : Conformance.RunEv T) (h : ex.po a b) : ord a b := by
  rcases ev_cases a with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl <;>
    rcases ev_cases b with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl <;>
    first
    | exact Nat.succ_pos _
    | exact False.elim h
    | decide
    | exact absurd h.1 (by decide)
    | exact absurd h.2 (by decide)
    | (obtain ⟨i', j', h1, h2, hlt⟩ := h <;> cases h1 <;> cases h2 <;> simp at hlt)

theorem po03 : ex.po e0 e3 := ⟨by decide, rfl⟩
theorem po34 : ex.po e3 e4 := ⟨by decide, rfl⟩

theorem lift_rmw_false (a b : Conformance.RunEv T)
    (h : Conformance.liftCycleRel T (fun tr => tr.base.rmw) a b) : False := by
  rcases ev_cases a with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl <;>
    rcases ev_cases b with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl <;>
    first
    | exact False.elim h
    | (rcases h with ⟨i', j', h1, h2, hlt, -⟩ | ⟨i', j', h1, h2, hlt, -⟩ <;> cases h1 <;>
      cases h2 <;>
        simp at hlt)

theorem rmw_src {a b : Conformance.RunEv T} (h : ex.rmw a b) : a = e3 ∧ b = e4 := by
  rcases h with h | h
  · exact (lift_rmw_false a b h).elim
  · rcases ev_cases a with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl <;>
    rcases ev_cases b with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl <;>
      first
      | exact ⟨rfl, rfl⟩
      | exact (Bool.false_ne_true h.1).elim
      | exact (Bool.false_ne_true h.2.1).elim
      | exact (Bool.false_ne_true h.2.2.1).elim
      | exact (Bool.false_ne_true h.2.2.2.1).elim
      | exact absurd (h.2.2.2.2.2.2.2 e3 po03 po34 rfl) (by decide)
      | exact absurd h.2.2.2.2.2.1 (by decide)

theorem iico_empty : EmptyRel ex.iicoData ∧ EmptyRel ex.iicoCtrl ∧ EmptyRel ex.iicoOrder := by
  refine ⟨fun a b h => ?_, fun a b h => ?_, fun a b h => ?_⟩ <;>
  · rcases ev_cases a with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl <;>
    rcases ev_cases b with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl <;> exact False.elim h

theorem lift_same (a b : Conformance.RunEv T) (h : ex.sm a b) : rank a = rank b := by
  rcases ev_cases a with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl <;>
    rcases ev_cases b with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | exact False.elim h

theorem rf_src {w r : Conformance.RunEv T} (h : ex.rf w r) :
    (w = .init 0x400#64 ∧ r = e0) ∨ (w = e1 ∧ r = e3) := by
  rcases h with ⟨rfl, hr⟩ | ⟨hw, hr⟩
  · refine .inl ⟨rfl, ?_⟩
    rcases ev_cases r with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl <;>
      first | rfl | exact absurd hr (by decide) | cases hr
  · refine .inr ⟨?_, ?_⟩
    · rcases ev_cases w with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl <;>
      first | rfl | exact absurd hw (by decide) | cases hw
    · rcases ev_cases r with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl <;>
      first | rfl | exact absurd hr (by decide) | cases hr

theorem rf_ord (w r : Conformance.RunEv T) (h : ex.rf w r) : ord w r := by
  rcases rf_src h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem rf_val (w r : Conformance.RunEv T) (h : ex.rf w r) : (ex.ev w).val = (ex.ev r).val := by
  rcases rf_src h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (init_val _).trans (by decide)
  · rfl

theorem rf_total (r : Conformance.RunEv T) (h : ex.R r) : ∃ w, ex.rf w r := by
  rcases ev_cases r with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl
  all_goals first
    | exact (Bool.false_ne_true h).elim
    | exact ⟨_, .inl ⟨rfl, rfl⟩⟩
    | exact ⟨e1, .inr ⟨rfl, rfl⟩⟩

theorem co_tid (a b : Conformance.RunEv T) (h : ex.co a b) : (ex.ev b).tid.isSome = true := by
  rcases ev_cases b with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl
  · exact absurd h.2.2.2 (Nat.not_lt_zero _)
  all_goals rfl

theorem fr_ord (r w : Conformance.RunEv T) (h : ex.fr r w) : ord r w := by
  obtain ⟨w0, hrf, hco⟩ := h
  rcases rf_src hrf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases ev_cases w with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl <;>
    first
    | decide
    | exact absurd hco.2.1 (by decide)
    | exact absurd hco.2.2.2 (by decide)
    | exact absurd hco.2.2.2 (Nat.not_lt_zero _)

theorem wellFormed (v : Variant) : ex.WellFormed v where
  rf_type := by
    intro w r h
    rcases rf_src h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl, (locRel_iff v _ _).2 rfl⟩
  rf_func := by
    intro w1 w2 r h1 h2
    rcases rf_src h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases rf_src h2 with ⟨hw, hr⟩ | ⟨hw, hr⟩ <;>
    subst hw <;> first | rfl | exact absurd (congrArg key hr) (by decide)
  co_loc := fun _ _ h => ⟨h.1, h.2.1, (locRel_iff v _ _).2 h.2.2.1⟩
  co_irrefl := fun _ h => Nat.lt_irrefl _ h.2.2.2
  co_trans := fun _ _ _ h1 h2 =>
    ⟨h1.1, h2.2.1, h1.2.2.1.trans h2.2.2.1, Nat.lt_trans h1.2.2.2 h2.2.2.2⟩
  co_total_same_loc := by
    intro w1 w2 hw1 hw2 hl hne
    rw [locRel_iff] at hl
    rcases Nat.lt_trichotomy (rank w1) (rank w2) with h | h | h
    · exact .inl ⟨hw1, hw2, hl, h⟩
    · exact absurd (rank_eq_loc _ _ h hl) hne
    · exact .inr ⟨hw2, hw1, hl.symm, h⟩
  rmw_type := by
    intro r w h
    obtain ⟨rfl, rfl⟩ := rmw_src h
    exact ⟨rfl, rfl, po34, (locRel_iff v _ _).2 rfl⟩

theorem realizesX (v : Variant) : Conformance.RealizesRunMTX v T thr ex :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rf_val, rf_total, co_tid, wellFormed v⟩

def gord (v : Variant) : OrderConsistent.GlobalOrd v ex where
  no_tag := fun a h => by
    rcases ev_cases a with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl <;> exact Bool.false_ne_true h
  ord := ord
  ord_trans := fun _ _ _ h1 h2 => Nat.lt_trans h1 h2
  po_sub_ord := po_ord
  iicoData_sub_ord := fun a b h => (iico_empty.1 a b h).elim
  iicoCtrl_sub_ord := fun a b h => (iico_empty.2.1 a b h).elim
  iicoOrder_sub_ord := fun a b h => (iico_empty.2.2 a b h).elim
  rmw_sub_ord := fun a b h => by obtain ⟨rfl, rfl⟩ := rmw_src h; decide
  sm_comp_ord := fun a b c hab hbc => by
    have := lift_same b c hbc
    show rank a < rank c
    rw [← this]; exact hab
  irrefl := fun _ h => Nat.lt_irrefl _ h
  rf_sub := rf_ord
  ca_sub := fun a b h => h.elim (fr_ord a b) (fun h => h.2.2.2)

theorem atomic_ax : Cat.atomicAxiom ex := by
  rintro r w ⟨⟨hrmw, w', hfr, hco⟩, -⟩
  have h1 := fr_ord _ _ hfr
  have h2 := hco.2.2.2
  obtain ⟨rfl, rfl⟩ := rmw_src hrmw
  have : rank e4 = rank e3 + 1 := by decide
  omega

theorem consistent (v : Variant) : Cat.Consistent v ex :=
  OrderConsistent.consistent_of_order (gord v) atomic_ax

/-! ## The run-level pair, the unpaired failed attempt, and atomicity -/

theorem between34 (c : Conformance.RunEv T) (h1 : ex.po e3 c) (h2 : ex.po c e4) : False := by
  have a1 := po_ord _ _ h1
  have a2 := po_ord _ _ h2
  have : rank e4 = rank e3 + 1 := by decide
  simp only [ord] at a1 a2
  omega

theorem pair : Conformance.runLxsxMT T thr e3 e4 :=
  ⟨rfl, rfl, rfl, rfl, rfl, po34, by decide, fun c h1 h2 _ => (between34 c h1 h2).elim⟩

theorem hnone (v : Variant) : Conformance.NoPoInterveningWrite v ex e3 e4 :=
  fun c h1 h2 _ => (between34 c h1 h2).elim

theorem failed_attempt_unpaired : ¬ Conformance.runLxsxMT T thr e0 e4 :=
  fun h => absurd (h.2.2.2.2.2.2.2 e3 po03 po34 rfl) (by decide)

theorem rf13 : ex.rf e1 e3 := .inr ⟨rfl, rfl⟩

/-- **C2 witness**: the successful `STXR`'s write is the immediate `co`-successor of thread 1's
write, which the retry `LDXR` read. -/
theorem llsc_atomic (v : Variant) : ex.co e1 e4 ∧ ∀ w', ex.co e1 w' → ¬ ex.co w' e4 :=
  MemModelConcurrency.lxsx_run_atomic (R := run) ex (realizesX v) (consistent v) pair (hnone v)
    rf13

end CertiFFI.Card.Rules.Release.Export.MemModelLLSCWitness
