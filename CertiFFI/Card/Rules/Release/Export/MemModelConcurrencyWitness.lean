/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.MemModelConcurrency
@[expose] public section
/-!
# Non-vacuity witness for the weak N-thread consumer (Lane CO; burn-5 r1 H2, r2 W/N1/M2; rule 13)

A concrete 2-thread run in Sail log format (one-byte accesses; `lock = 0x300`, `x = 0x100`,
`z = 0x200`), with a lock handoff and one OS step:

| step | agent | Sail accesses |
|---|---|---|
| 0 | thread 0 | `SWPA` lock: acquire atomic read (observes 0), atomic write 1 (lock acquire) |
| 1 | thread 0 | `STR` 1 to `x` (critical section) |
| 2 | OS (atomic) | writes 7 to `z` (a syscall's buffer write) |
| 3 | thread 0 | `LDR` `z`, observes 7 (the issuing thread reads the OS write) |
| 4 | thread 0 | `STLR` 0 to lock (release) |
| 5 | thread 1 | `LDAR` lock, observes 0 (message passing: STLR/LDAR) |
| 6 | thread 1 | `SWPA` lock: acquire atomic read (observes 0), atomic write 1 (lock acquire) |
| 7 | thread 1 | `LDR` `x`, observes 1 |
| 8 | thread 1 | `LDR` `z`, observes 7 (cross-thread observer of the OS write, after handoff) |

Candidate execution `ex`: `rf` init→0r, 4→5, 4→6r, 1→7, 2→3, 2→8; `co` = writes of a location in
step order (initial write first); `rmw` = the two `SWPA` pairs (from the bridge, `rmwB`).

For EVERY variant `v`, `witness` discharges all hypotheses of
`MemModelConcurrency.crossAgentForward_of_atomic_drf`: `RealizesRunMT`, `Cat.Consistent`
(including the `atomic` axiom for both `SWPA` pairs), `BlocksAtAtomicMT` (with a cross-thread
observer of the atomic write, N1(c)), `DataRaceFreeAt v ex RunEv.IsUser` (every cross-thread
lock and data conflict is hb-ordered through `STLR → LDAR`; the lock's atomic accesses are
`Conflicting` and are ordered, M2) and `StepForward (hb ex)`. `witness_crossAgentForward` applies
the theorem.

`not_drf`: global `DataRaceFree` FAILS on this run (the OS write of `z` races thread 1's read),
so the global-DRF consumer cannot apply; the user-event restriction is what makes the weak
consumer apply.

Proof device: `Cat.Consistent` and the boundary premise come from one global order (`rank`, the
bridge's linear index `toLinIdx`), via `OrderConsistent.consistent_of_order`; the remaining facts
are finite case checks over the twelve event classes (`ev_cases`).
-/

open CertiFFI.Card.Rules.Std.MemModel
open CertiFFI.Card.Rules.Release.Export.MemModelConcurrency
open CertiFFI.Card.Rules.Std.MemModel.Bridge
open CertiFFI.Card.Rules.Std.MemModel.Bridge.RunAgent
open CertiFFI.Card.Rules.Std.MemModel.Bridge.RunStep
open CertiFFI.Card.Rules.Std.MemModel.Bridge.RunTrace
open CertiFFI.Card.Rules.Std.MemModel.Conformance
open CertiFFI.Card.Rules.Std.MemModel.Conformance.HwRunTrace
open CertiFFI.Card.Rules.Std.MemModel.Conformance.RunEv
namespace CertiFFI.Card.Rules.Release.Export.MemModelConcurrencyWitness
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

/-- `SWPA` on the lock: acquire atomic read (observes 0), then atomic write 1. -/
def swpa : HwTrace :=
  cyc [rdE 0x300 .AV_atomic_rmw .AS_rel_or_acq, wrE 0x300 1 .AV_atomic_rmw .AS_normal] 0

def run : RunTrace :=
  ⟨∅, [.cycle swpa,
       .cycle (cyc [wrE 0x100 1 .AV_plain .AS_normal] 0),
       .atomic .os [(0x200#64, 7#8)],
       .cycle (cyc [rdE 0x200 .AV_plain .AS_normal] 7),
       .cycle (cyc [wrE 0x300 0 .AV_plain .AS_rel_or_acq] 0),
       .cycle (cyc [rdE 0x300 .AV_plain .AS_rel_or_acq] 0),
       .cycle swpa,
       .cycle (cyc [rdE 0x100 .AV_plain .AS_normal] 1),
       .cycle (cyc [rdE 0x200 .AV_plain .AS_normal] 7)]⟩

abbrev T := run.toIface
def thr : Nat → Nat := fun i => if i < 5 then 0 else 1

def ev0r : Conformance.RunEv T := .step ⟨0, by decide⟩ ⟨.inl ⟨0, by decide⟩, rfl⟩
def ev0w : Conformance.RunEv T := .step ⟨0, by decide⟩ ⟨.inl ⟨1, by decide⟩, rfl⟩
def ev1 : Conformance.RunEv T := .step ⟨1, by decide⟩ ⟨.inl ⟨0, by decide⟩, rfl⟩
def ev2 : Conformance.RunEv T := .step ⟨2, by decide⟩ (⟨0, by decide⟩ : Fin 1)
def ev3 : Conformance.RunEv T := .step ⟨3, by decide⟩ ⟨.inl ⟨0, by decide⟩, rfl⟩
def ev4 : Conformance.RunEv T := .step ⟨4, by decide⟩ ⟨.inl ⟨0, by decide⟩, rfl⟩
def ev5 : Conformance.RunEv T := .step ⟨5, by decide⟩ ⟨.inl ⟨0, by decide⟩, rfl⟩
def ev6r : Conformance.RunEv T := .step ⟨6, by decide⟩ ⟨.inl ⟨0, by decide⟩, rfl⟩
def ev6w : Conformance.RunEv T := .step ⟨6, by decide⟩ ⟨.inl ⟨1, by decide⟩, rfl⟩
def ev7 : Conformance.RunEv T := .step ⟨7, by decide⟩ ⟨.inl ⟨0, by decide⟩, rfl⟩
def ev8 : Conformance.RunEv T := .step ⟨8, by decide⟩ ⟨.inl ⟨0, by decide⟩, rfl⟩

theorem ev_cases (e : Conformance.RunEv T) :
    (∃ a, e = .init a) ∨ e = ev0r ∨ e = ev0w ∨ e = ev1 ∨ e = ev2 ∨ e = ev3 ∨ e = ev4 ∨
      e = ev5 ∨ e = ev6r ∨ e = ev6w ∨ e = ev7 ∨ e = ev8 := by
  rcases e with a | ⟨⟨k, hk⟩, e⟩
  · exact .inl ⟨a, rfl⟩
  · match k, hk, e with
    | 0, _, ⟨.inl ⟨0, _⟩, _⟩ =>
      exact .inr (.inl rfl)
    | 0, _, ⟨.inl ⟨1, _⟩, _⟩ =>
      exact .inr (.inr (.inl rfl))
    | 0, _, ⟨.inr a, h⟩ => simp [Bridge.toIface, toExec, evOf] at h
    | 1, _, ⟨.inl ⟨0, _⟩, _⟩ =>
      exact .inr (.inr (.inr (.inl rfl)))
    | 1, _, ⟨.inr a, h⟩ => simp [Bridge.toIface, toExec, evOf] at h
    | 2, _, ⟨0, _⟩ =>
      exact .inr (.inr (.inr (.inr (.inl rfl))))
    | 3, _, ⟨.inl ⟨0, _⟩, _⟩ =>
      exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
    | 3, _, ⟨.inr a, h⟩ => simp [Bridge.toIface, toExec, evOf] at h
    | 4, _, ⟨.inl ⟨0, _⟩, _⟩ =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
    | 4, _, ⟨.inr a, h⟩ => simp [Bridge.toIface, toExec, evOf] at h
    | 5, _, ⟨.inl ⟨0, _⟩, _⟩ =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
    | 5, _, ⟨.inr a, h⟩ => simp [Bridge.toIface, toExec, evOf] at h
    | 6, _, ⟨.inl ⟨0, _⟩, _⟩ =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
    | 6, _, ⟨.inl ⟨1, _⟩, _⟩ =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
    | 6, _, ⟨.inr a, h⟩ => simp [Bridge.toIface, toExec, evOf] at h
    | 7, _, ⟨.inl ⟨0, _⟩, _⟩ =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
    | 7, _, ⟨.inr a, h⟩ => simp [Bridge.toIface, toExec, evOf] at h
    | 8, _, ⟨.inl ⟨0, _⟩, _⟩ =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (rfl)))))))))))
    | 8, _, ⟨.inr a, h⟩ => simp [Bridge.toIface, toExec, evOf] at h

def key : Conformance.RunEv T → Option (Nat × Nat)
  | .init _ => none
  | .step i e => some (i.val, (runEvLocalIdx run i e).val)
def rank : Conformance.RunEv T → Nat
  | .init _ => 0
  | .step i e => (toLinIdx run i e).val + 1


theorem init_val (a : Addr) : (Conformance.runBaseEvMT T thr (.init a)).val = 0 := by
  simp [Conformance.runBaseEvMT, Conformance.runBaseEv, RunTrace.toIface, memFn, run]

def locTab : Nat → Addr
  | 0 => 0x300#64 | 1 => 0x100#64 | 2 => 0x200#64 | 3 => 0x200#64 | 4 => 0x300#64
  | 5 => 0x300#64 | 6 => 0x300#64 | 7 => 0x100#64 | _ => 0x200#64

def locOf' : Conformance.RunEv T → Addr
  | .init a => a
  | .step i _ => locTab i.val

def evW (e : Conformance.RunEv T) : Bool := (Conformance.runBaseEvMT T thr e).isW

def rfP : List ((Nat × Nat) × (Nat × Nat)) :=
  [((4, 0), (5, 0)), ((4, 0), (6, 0)), ((1, 0), (7, 0)), ((2, 0), (3, 0)), ((2, 0), (8, 0))]

def ex : CandidateExec (Conformance.RunEv T) where
  ev := Conformance.runBaseEvMT T thr
  po := Conformance.runPoMT T thr
  rf := fun w r => (w = .init 0x300#64 ∧ key r = some (0, 0)) ∨
    ∃ p q, key w = some p ∧ key r = some q ∧ (p, q) ∈ rfP
  co := fun a b => evW a = true ∧ evW b = true ∧ locOf' a = locOf' b ∧ rank a < rank b
  rmw := Conformance.liftCycleRel T (fun tr => tr.base.rmw)
  amo := Conformance.liftCycleRel T (fun tr => tr.base.amo)
  lxsx := Conformance.liftCycleRel T (fun tr => tr.base.lxsx)
  sm := Conformance.liftCycleRel T (fun tr => tr.base.sm)
  iicoData := Conformance.liftCycleRel T (fun tr => tr.base.iicoData)
  iicoCtrl := Conformance.liftCycleRel T (fun tr => tr.base.iicoCtrl)
  iicoOrder := Conformance.liftCycleRel T (fun tr => tr.base.iicoOrder)

abbrev ord : Rel (Conformance.RunEv T) := fun a b => rank a < rank b

/-! ## Event metadata -/

theorem loc_ev (e : Conformance.RunEv T) :
    (ex.ev e).loc = some (locOf' e) ∧ (ex.ev e).size = 1 := by
  rcases ev_cases e with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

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
  rcases ev_cases a with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases ev_cases b with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;> cases hp <;> cases hq <;>
    first | decide | exact absurd h (by decide)

theorem rank_key (a b : Conformance.RunEv T) (p q : Nat × Nat) (h : rank a < rank b)
    (hp : key a = some p) (hq : key b = some q) : p.1 ≤ q.1 := by
  rcases ev_cases a with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases ev_cases b with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;> cases hp <;> cases hq <;>
    first | decide | exact absurd h (by decide)

theorem rank_eq_loc (a b : Conformance.RunEv T) (h : rank a = rank b)
    (hl : locOf' a = locOf' b) : a = b := by
  rcases ev_cases a with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases ev_cases b with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | (cases hl; rfl)
    | exact absurd h (Nat.ne_of_lt (Nat.succ_pos _))
    | exact absurd h (Nat.ne_of_lt (Nat.succ_pos _)).symm
    | exact absurd h (by decide)

/-! ## Intra-step relations -/



theorem lift_step {rel : ∀ tr : Conformance.HwTrace, Rel tr.carrier} {a b : Conformance.RunEv T}
    (h : Conformance.liftCycleRel T rel a b) :
    ∃ i e1 e2, a = .step i e1 ∧ b = .step i e2 ∧
      Conformance.stepCycleRel rel T.steps[i] e1 e2 := by
  cases a with
  | init _ => cases b <;> exact h.elim
  | step i1 e1 =>
    cases b with
    | init _ => exact h.elim
    | step i2 e2 =>
      simp only [Conformance.liftCycleRel] at h
      split at h
      · rename_i heq; subst heq; exact ⟨i1, e1, e2, rfl, rfl, h⟩
      · exact h.elim

theorem po_ord (a b : Conformance.RunEv T) (h : ex.po a b) : ord a b := by
  rcases ev_cases a with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases ev_cases b with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact Nat.succ_pos _
    | exact False.elim h
    | decide
    | exact absurd h.1 (by decide)
    | exact absurd h.2 (by decide)
    | (obtain ⟨i', j', h1, h2, hlt⟩ := h <;> cases h1 <;> cases h2 <;> simp at hlt)

theorem rmw_src {a b : Conformance.RunEv T} (h : ex.rmw a b) :
    (a = ev0r ∧ b = ev0w) ∨ (a = ev6r ∧ b = ev6w) := by
  rcases ev_cases a with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases ev_cases b with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact .inl ⟨rfl, rfl⟩
    | exact .inr ⟨rfl, rfl⟩
    | exact False.elim h
    | (rcases h with ⟨i', j', h1, h2, hlt, -⟩ | ⟨i', j', h1, h2, hlt, -⟩ <;> cases h1 <;>
      cases h2 <;>
        simp at hlt)

theorem iico_empty : EmptyRel ex.iicoData ∧ EmptyRel ex.iicoCtrl ∧ EmptyRel ex.iicoOrder := by
  refine ⟨fun a b h => ?_, fun a b h => ?_, fun a b h => ?_⟩ <;>
  · rcases ev_cases a with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases ev_cases b with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;> exact False.elim h

theorem lift_same (a b : Conformance.RunEv T) (h : ex.sm a b) : rank a = rank b := by
  rcases ev_cases a with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases ev_cases b with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | exact False.elim h
    | (obtain ⟨i', h1, h2⟩ := h; cases h1; cases h2)
    | (obtain ⟨i', h1, h2⟩ := h; simp_all)

/-! ## Communication -/

theorem rf_src {w r : Conformance.RunEv T} (h : ex.rf w r) :
    (w = .init 0x300#64 ∧ r = ev0r) ∨ (w = ev4 ∧ r = ev5) ∨ (w = ev4 ∧ r = ev6r) ∨
    (w = ev1 ∧ r = ev7) ∨ (w = ev2 ∧ r = ev3) ∨ (w = ev2 ∧ r = ev8) := by
  rcases h with ⟨rfl, hr⟩ | ⟨p, q, hp, hq, hm⟩
  · refine .inl ⟨rfl, ?_⟩
    rcases ev_cases r with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact absurd hr (by decide) | cases hr
  · rcases ev_cases w with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases ev_cases r with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;> cases hp <;> cases hq <;>
      first
      | exact absurd hm (by decide)
      | exact .inr (.inl ⟨rfl, rfl⟩)
      | exact .inr (.inr (.inl ⟨rfl, rfl⟩))
      | exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
      | exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
      | exact .inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩))))

theorem rf_ord (w r : Conformance.RunEv T) (h : ex.rf w r) : ord w r := by
  rcases rf_src h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    decide

theorem rf_val (w r : Conformance.RunEv T) (h : ex.rf w r) : (ex.ev w).val = (ex.ev r).val := by
  rcases rf_src h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (init_val _).trans (by decide)
  all_goals rfl

theorem rf_total (r : Conformance.RunEv T) (h : ex.R r) : ∃ w, ex.rf w r := by
  rcases ev_cases r with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact (Bool.false_ne_true h).elim
    | exact ⟨_, .inl ⟨rfl, rfl⟩⟩
    | exact ⟨ev4, .inr ⟨_, _, rfl, rfl, by decide⟩⟩
    | exact ⟨ev1, .inr ⟨_, _, rfl, rfl, by decide⟩⟩
    | exact ⟨ev2, .inr ⟨_, _, rfl, rfl, by decide⟩⟩

theorem co_tid (a b : Conformance.RunEv T) (h : ex.co a b) : (ex.ev b).tid.isSome = true := by
  rcases ev_cases b with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd h.2.2.2 (Nat.not_lt_zero _)
  all_goals rfl

theorem fr_ord (r w : Conformance.RunEv T) (h : ex.fr r w) : ord r w := by
  obtain ⟨w0, hrf, hco⟩ := h
  rcases rf_src hrf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases ev_cases w with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | decide
    | exact absurd hco.2.1 (by decide)
    | exact absurd hco.2.2.1 (by decide)
    | exact absurd hco.2.2.2 (by decide)
    | exact absurd hco.2.2.2 (Nat.not_lt_zero _)

theorem po00 : ex.po ev0r ev0w := ⟨⟨0, by decide⟩, ⟨1, by decide⟩, rfl, rfl, by decide⟩
theorem po66 : ex.po ev6r ev6w := ⟨⟨0, by decide⟩, ⟨1, by decide⟩, rfl, rfl, by decide⟩

theorem wellFormed (v : Variant) : ex.WellFormed v where
  rf_type := by
    intro w r h
    rcases rf_src h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨rfl, rfl, (locRel_iff v _ _).2 rfl⟩
  rf_func := by
    intro w1 w2 r h1 h2
    rcases rf_src h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases rf_src h2 with ⟨hw, hr⟩ | ⟨hw, hr⟩ | ⟨hw, hr⟩ | ⟨hw, hr⟩ | ⟨hw, hr⟩ | ⟨hw, hr⟩ <;>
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
    rcases rmw_src h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl, po00, (locRel_iff v _ _).2 rfl⟩
    · exact ⟨rfl, rfl, po66, (locRel_iff v _ _).2 rfl⟩

theorem realizes (v : Variant) : Conformance.RealizesRunMT v T thr ex :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rf_val, rf_total, co_tid, wellFormed v⟩

/-! ## Consistency -/

def gord (v : Variant) : OrderConsistent.GlobalOrd v ex where
  no_tag := fun a h => by
    rcases ev_cases a with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;> exact Bool.false_ne_true h
  ord := ord
  ord_trans := fun _ _ _ h1 h2 => Nat.lt_trans h1 h2
  po_sub_ord := po_ord
  iicoData_sub_ord := fun a b h => (iico_empty.1 a b h).elim
  iicoCtrl_sub_ord := fun a b h => (iico_empty.2.1 a b h).elim
  iicoOrder_sub_ord := fun a b h => (iico_empty.2.2 a b h).elim
  rmw_sub_ord := fun a b h => by rcases rmw_src h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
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
  rcases rmw_src hrmw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have : rank ev0w = rank ev0r + 1 := by decide
    omega
  · have : rank ev6w = rank ev6r + 1 := by decide
    omega

theorem consistent (v : Variant) : Cat.Consistent v ex :=
  OrderConsistent.consistent_of_order (gord v) atomic_ax

/-! ## Happens-before, boundary premise, data-race freedom -/

theorem trans_ord {r : Rel (Conformance.RunEv T)} (h : Included r ord) :
    Included (rPlus r) ord := by
  intro a b hab
  induction hab with
  | single hs => exact h _ _ hs
  | tail _ hs ih => exact Nat.lt_trans ih (h _ _ hs)

theorem hb_ord : Included (DRFSC.hb ex) ord :=
  trans_ord fun a b h =>
    h.elim (fun h => po_ord a b h.2.2.2.2) (fun h => rf_ord a b h.2.2.2.2.2.2.1)

theorem hcompat : Conformance.StepForward T (DRFSC.hb ex) := by
  intro i j a b h hne
  have h1 : rank _ < rank _ := hb_ord _ _ h
  have h2 := rank_key _ _ _ _ h1 rfl rfl
  dsimp only at h2
  have : i.val ≠ j.val := fun e => hne (Fin.ext e)
  omega

theorem blocks (v : Variant) : Conformance.BlocksAtAtomicMT v T ex := by
  intro a h
  have hsub : Included (rUnion (Cat.ob v ex) (Conformance.atomicBoundaryOrderMT T)) ord := by
    intro x y hxy
    rcases hxy with hob | hab
    · exact OrderConsistent.ob_sub (gord v) x y hob
    · cases x with
      | init _ => cases y <;> exact hab.elim
      | step i1 e1 =>
        cases y with
        | init _ => exact hab.elim
        | step i2 e2 => exact key_rank _ _ _ _ rfl rfl hab.1
  exact Nat.lt_irrefl _ (trans_ord hsub a a h)

theorem sameLoc_loc (v : Variant) {a b : Conformance.RunEv T} (h : Cat.sameLoc v ex a b) :
    locOf' a = locOf' b := by
  rcases h with ⟨y, ⟨x, ⟨rfl, -⟩, hl⟩, ⟨rfl, -⟩⟩ | ⟨y, ⟨x, ⟨rfl, ⟨ht, -⟩⟩, -⟩, -⟩
  · exact (locRel_iff v _ _).1 hl
  · exact ((gord v).no_tag _ ht).elim

theorem sync45 : DRFSC.syncEdge ex ev4 ev5 :=
  ⟨rfl, rfl, rfl, rfl, rfl, .inl rfl, .inr ⟨_, _, rfl, rfl, by decide⟩,
    fun h => absurd h.2 (by decide)⟩

theorem pe_ev0r_ev4 : DRFSC.poExpM ex ev0r ev4 := ⟨rfl, rfl, rfl, rfl, ⟨by decide, rfl⟩⟩
theorem pe_ev0w_ev4 : DRFSC.poExpM ex ev0w ev4 := ⟨rfl, rfl, rfl, rfl, ⟨by decide, rfl⟩⟩
theorem pe_ev1_ev4 : DRFSC.poExpM ex ev1 ev4 := ⟨rfl, rfl, rfl, rfl, ⟨by decide, rfl⟩⟩
theorem pe_ev5_ev6r : DRFSC.poExpM ex ev5 ev6r := ⟨rfl, rfl, rfl, rfl, ⟨by decide, rfl⟩⟩
theorem pe_ev5_ev6w : DRFSC.poExpM ex ev5 ev6w := ⟨rfl, rfl, rfl, rfl, ⟨by decide, rfl⟩⟩
theorem pe_ev5_ev7 : DRFSC.poExpM ex ev5 ev7 := ⟨rfl, rfl, rfl, rfl, ⟨by decide, rfl⟩⟩
theorem hb_ev0r_ev6w : DRFSC.hb ex ev0r ev6w :=
  have h1 : DRFSC.hb ex ev0r ev5 := .tail (.single (.inl pe_ev0r_ev4)) (.inr sync45)
  .tail h1 (.inl pe_ev5_ev6w)
theorem hb_ev0w_ev5 : DRFSC.hb ex ev0w ev5 := .tail (.single (.inl pe_ev0w_ev4)) (.inr sync45)
theorem hb_ev0w_ev6r : DRFSC.hb ex ev0w ev6r :=
  have h1 : DRFSC.hb ex ev0w ev5 := .tail (.single (.inl pe_ev0w_ev4)) (.inr sync45)
  .tail h1 (.inl pe_ev5_ev6r)
theorem hb_ev0w_ev6w : DRFSC.hb ex ev0w ev6w :=
  have h1 : DRFSC.hb ex ev0w ev5 := .tail (.single (.inl pe_ev0w_ev4)) (.inr sync45)
  .tail h1 (.inl pe_ev5_ev6w)
theorem hb_ev4_ev5 : DRFSC.hb ex ev4 ev5 := .single (.inr sync45)
theorem hb_ev4_ev6r : DRFSC.hb ex ev4 ev6r :=
  have h1 : DRFSC.hb ex ev4 ev5 := .single (.inr sync45)
  .tail h1 (.inl pe_ev5_ev6r)
theorem hb_ev4_ev6w : DRFSC.hb ex ev4 ev6w :=
  have h1 : DRFSC.hb ex ev4 ev5 := .single (.inr sync45)
  .tail h1 (.inl pe_ev5_ev6w)
theorem hb_ev1_ev7 : DRFSC.hb ex ev1 ev7 :=
  have h1 : DRFSC.hb ex ev1 ev5 := .tail (.single (.inl pe_ev1_ev4)) (.inr sync45)
  .tail h1 (.inl pe_ev5_ev7)

theorem drf_user (v : Variant) : DRFSC.DataRaceFreeAt v ex Conformance.RunEv.IsUser := by
  intro a b hua hub _ _ hc hext
  have hl := sameLoc_loc v hc.2.2.2.2.2.1
  have hne := hc.2.2.2.2.1
  have hw := hc.2.2.2.2.2.2
  rcases ev_cases a with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases ev_cases b with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact hua.elim
    | exact hub.elim
    | exact absurd rfl hne
    | exact absurd hl (by decide)
    | exact (hext ⟨rfl, rfl⟩).elim
    | exact (hw.elim Bool.false_ne_true Bool.false_ne_true).elim
    | exact .inl hb_ev0r_ev6w
    | exact .inr hb_ev0r_ev6w
    | exact .inl hb_ev0w_ev5
    | exact .inr hb_ev0w_ev5
    | exact .inl hb_ev0w_ev6r
    | exact .inr hb_ev0w_ev6r
    | exact .inl hb_ev0w_ev6w
    | exact .inr hb_ev0w_ev6w
    | exact .inl hb_ev4_ev5
    | exact .inr hb_ev4_ev5
    | exact .inl hb_ev4_ev6r
    | exact .inr hb_ev4_ev6r
    | exact .inl hb_ev4_ev6w
    | exact .inr hb_ev4_ev6w
    | exact .inl hb_ev1_ev7
    | exact .inr hb_ev1_ev7

/-! ## The witness, and that it needs the user-event restriction -/

/-- All hypotheses of `crossAgentForward_of_atomic_drf` hold for the witness run, for every
variant. -/
theorem witness (v : Variant) :
    Conformance.RealizesRunMT v T thr ex ∧ Cat.Consistent v ex ∧
      Conformance.BlocksAtAtomicMT v T ex ∧
      DRFSC.DataRaceFreeAt v ex Conformance.RunEv.IsUser ∧
      Conformance.StepForward T (DRFSC.hb ex) :=
  ⟨realizes v, consistent v, blocks v, drf_user v, hcompat⟩

theorem witness_crossAgentForward (v : Variant) : Conformance.CrossAgentForward T thr ex :=
  MemModelConcurrency.crossAgentForward_of_atomic_drf (v := v) ex
    (realizes v) (consistent v) (blocks v) (drf_user v) hcompat

theorem transGen_head {α : Type} {r : Rel α} {a b : α} (h : rPlus r a b) : ∃ c, r a c := by
  induction h with
  | single hs => exact ⟨_, hs⟩
  | tail _ _ ih => exact ih

theorem no_hb_from_ev2 (c : Conformance.RunEv T) : ¬ DRFSC.hb ex ev2 c := by
  intro h
  obtain ⟨d, hd⟩ := transGen_head h
  rcases hd with hpo | hsy
  · have hpo := hpo.2.2.2.2
    rcases ev_cases d with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact hpo
      | (have h2 : rank _ < rank _ := po_ord _ _ hpo; exact absurd h2 (by decide))
  · exact Bool.false_ne_true hsy.2.2.1

/-- Global `DataRaceFree` FAILS on the witness: the OS step's write of `z` (step 2) and thread
1's read of `z` (step 8) conflict and are not hb-ordered. -/
theorem not_drf (v : Variant) : ¬ DRFSC.DataRaceFree v ex := by
  intro h
  have hne : ev2 ≠ ev8 := fun h => absurd (congrArg key h) (by decide)
  have hc : DRFSC.Conflicting v ex ev2 ev8 :=
    ⟨rfl, rfl, rfl, rfl, hne,
      .inl ⟨ev8, ⟨ev2, ⟨rfl, ⟨.inl (.inl rfl), fun h => Bool.false_ne_true h.1⟩⟩,
        (locRel_iff v _ _).2 rfl⟩, ⟨rfl, ⟨.inl (.inl rfl), fun h => Bool.false_ne_true h.1⟩⟩⟩,
      .inl rfl⟩
  rcases h ev2 ev8 trivial trivial rfl rfl hc (fun h => absurd h.2 (by decide)) with h | h
  · exact no_hb_from_ev2 _ h
  · have h2 : rank _ < rank _ := hb_ord _ _ h; exact absurd h2 (by decide)

end CertiFFI.Card.Rules.Release.Export.MemModelConcurrencyWitness
