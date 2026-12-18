/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.MemModelSeqlockRun
@[expose] public section
/-!
# Non-vacuity witness for the run-level seqlock reader (Lane CO, O-RunBarriers)

A concrete run in Sail log format (one-byte accesses; `seq = 0x500`, `data = 0x600`):

| step | agent | Sail log |
|---|---|---|
| 0 | env (kernel) | atomic write `seq := 1` |
| 1 | env (kernel) | atomic write `data := 9` |
| 2 | env (kernel) | atomic write `seq := 2` |
| 3 | thread 0 | `LDR seq`, observes 2 |
| 4 | thread 0 | `DMB ISHLD` (Sail `Barrier_DMB ⟨InnerShareable, Reads⟩`) |
| 5 | thread 0 | `LDR data`, observes 9 |
| 6 | thread 0 | `DMB ISHLD` |
| 7 | thread 0 | `LDR seq`, observes 2 |

The kernel's update uses one atomic step per store (N1). Barrier events come from the cycle logs
through `Bridge.runBars`. The candidate execution `ex` over `RunEvB` has `rf` 2→3, 1→5, 2→7, and
`co` = writes to one location in step order.

* `realizes`, `consistent`, `blocks`: `RealizesRunMTBar`, `Cat.Consistent` and
  `BlocksAtAtomicMTB`, for every variant.
* `pass`: `MemModelSeqlockRun.seqlock_run_pass_sail` applied (barriers from the Sail logs).
  The reader's ordering is DERIVED from the two
  `DMB ISHLD` cycles, and every hypothesis is discharged.
* `snapshot`: `MemModelSeqlockRun.vdso_seqlock_snapshot` applied; the kernel writer protocol
  is discharged for this run (the data store precedes the even counter write).
* `reader_sees_data`: the instance's content. The data read's source is not `co`-before the
  kernel's data store (step 1), the store that precedes the even counter write it saw.
-/

open CertiFFI.Card.Rules.Std.MemModel
open CertiFFI.Card.Rules.Release.Export.MemModelSeqlockRun
open CertiFFI.Card.Rules.Std.MemModel.Bridge
open CertiFFI.Card.Rules.Std.MemModel.Bridge.RunAgent
open CertiFFI.Card.Rules.Std.MemModel.Bridge.RunStep
open CertiFFI.Card.Rules.Std.MemModel.Bridge.RunTrace
open CertiFFI.Card.Rules.Std.MemModel.Conformance
open CertiFFI.Card.Rules.Std.MemModel.Conformance.RunEv
open CertiFFI.Card.Rules.Std.MemModel.Conformance.RunEvB
open CertiFFI.Card.Rules.Std.MemModel.Seqlock
namespace CertiFFI.Card.Rules.Release.Export.MemModelSeqlockRunWitness
set_option autoImplicit false
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge IsaWitness.Std.MemModel.Bridge.Thread
open Sail Sail.ConcurrencyInterfaceV1

def rdE (pa : Nat) : Sail.ConcurrencyInterfaceV1.Event :=
  .memRead pa 1 none (.AK_explicit ⟨.AV_plain, .AS_normal⟩) false
def dmbLd : Sail.ConcurrencyInterfaceV1.Event :=
  .barrier (.Barrier_DMB ⟨.MBReqDomain_InnerShareable, .MBReqTypes_Reads, false⟩)
def cyc (log : List Sail.ConcurrencyInterfaceV1.Event) (o : BitVec 8) : HwTrace :=
  { log, mem := ∅, obs := fun _ => o, singleThreaded := False }

def run : RunTrace :=
  ⟨∅, [.atomic .env [(0x500#64, 1#8)],
       .atomic .env [(0x600#64, 9#8)],
       .atomic .env [(0x500#64, 2#8)],
       .cycle (cyc [rdE 0x500] 2),
       .cycle (cyc [dmbLd] 0),
       .cycle (cyc [rdE 0x600] 9),
       .cycle (cyc [dmbLd] 0),
       .cycle (cyc [rdE 0x500] 2)]⟩

abbrev T := run.toIface
abbrev B := runBars run
def thr : Nat → Nat := fun _ => 0
abbrev E := Conformance.RunEvB T B

def m0 : E := .mem (.step ⟨0, by decide⟩ (⟨0, by decide⟩ : Fin 1))
def m1 : E := .mem (.step ⟨1, by decide⟩ (⟨0, by decide⟩ : Fin 1))
def m2 : E := .mem (.step ⟨2, by decide⟩ (⟨0, by decide⟩ : Fin 1))
def m3 : E := .mem (.step ⟨3, by decide⟩ ⟨.inl ⟨0, by decide⟩, rfl⟩)
def b4 : E := .bar ⟨4, by decide⟩ ⟨0, by decide⟩
def m5 : E := .mem (.step ⟨5, by decide⟩ ⟨.inl ⟨0, by decide⟩, rfl⟩)
def b6 : E := .bar ⟨6, by decide⟩ ⟨0, by decide⟩
def m7 : E := .mem (.step ⟨7, by decide⟩ ⟨.inl ⟨0, by decide⟩, rfl⟩)

theorem ev_cases (e : E) :
    (∃ a, e = .mem (.init a)) ∨ e = m0 ∨ e = m1 ∨ e = m2 ∨ e = m3 ∨ e = b4 ∨ e = m5 ∨
      e = b6 ∨ e = m7 := by
  rcases e with (a | ⟨⟨k, hk⟩, e⟩) | ⟨⟨k, hk⟩, ⟨n, hn⟩⟩
  · exact .inl ⟨a, rfl⟩
  · match k, hk, e with
    | 0, _, ⟨0, _⟩ => exact .inr (.inl rfl)
    | 1, _, ⟨0, _⟩ => exact .inr (.inr (.inl rfl))
    | 2, _, ⟨0, _⟩ => exact .inr (.inr (.inr (.inl rfl)))
    | 3, _, ⟨.inl ⟨0, _⟩, _⟩ => exact .inr (.inr (.inr (.inr (.inl rfl))))
    | 3, _, ⟨.inr a, h⟩ => simp [Bridge.toIface, toExec, evOf] at h
    | 4, _, ⟨.inl ⟨n, h⟩, _⟩ => exact absurd h (Nat.not_lt_zero _)
    | 4, _, ⟨.inr a, h⟩ => simp [Bridge.toIface, toExec, evOf] at h
    | 5, _, ⟨.inl ⟨0, _⟩, _⟩ => exact .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
    | 5, _, ⟨.inr a, h⟩ => simp [Bridge.toIface, toExec, evOf] at h
    | 6, _, ⟨.inl ⟨n, h⟩, _⟩ => exact absurd h (Nat.not_lt_zero _)
    | 6, _, ⟨.inr a, h⟩ => simp [Bridge.toIface, toExec, evOf] at h
    | 7, _, ⟨.inl ⟨0, _⟩, _⟩ =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))
    | 7, _, ⟨.inr a, h⟩ => simp [Bridge.toIface, toExec, evOf] at h
  · match k, hk, n, hn with
    | 0, _, n, hn => exact absurd hn (Nat.not_lt_zero n)
    | 1, _, n, hn => exact absurd hn (Nat.not_lt_zero n)
    | 2, _, n, hn => exact absurd hn (Nat.not_lt_zero n)
    | 3, _, n, hn => exact absurd hn (Nat.not_lt_zero n)
    | 4, _, 0, _ => exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
    | 4, _, n + 1, hn => exact absurd (Nat.lt_of_succ_lt_succ hn) (Nat.not_lt_zero n)
    | 5, _, n, hn => exact absurd hn (Nat.not_lt_zero n)
    | 6, _, 0, _ => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
    | 6, _, n + 1, hn => exact absurd (Nat.lt_of_succ_lt_succ hn) (Nat.not_lt_zero n)
    | 7, _, n, hn => exact absurd hn (Nat.not_lt_zero n)


def rank (e : E) : Nat :=
  match e.stepIdx with
  | none => 0
  | some i => i + 1

def locTab : Nat → Addr
  | 1 => 0x600#64 | 5 => 0x600#64 | _ => 0x500#64

def locOf : E → Addr
  | .mem (.init a) => a
  | .mem (.step i _) => locTab i.val
  | .bar _ _ => 0#64

def evW (e : E) : Bool := (Conformance.runBaseEvB T thr B e).isW

def ex : CandidateExec E where
  ev := Conformance.runBaseEvB T thr B
  po := Conformance.runPoMTB T thr B
  rf := fun w r => (w = m2 ∧ (r = m3 ∨ r = m7)) ∨ (w = m1 ∧ r = m5)
  co := fun a b => evW a = true ∧ evW b = true ∧ locOf a = locOf b ∧ rank a < rank b
  rmw := Conformance.liftCycleRelB T B (fun tr => tr.base.rmw)
  amo := Conformance.liftCycleRelB T B (fun tr => tr.base.amo)
  lxsx := Conformance.liftCycleRelB T B (fun tr => tr.base.lxsx)
  sm := Conformance.liftCycleRelB T B (fun tr => tr.base.sm)
  iicoData := Conformance.liftCycleRelB T B (fun tr => tr.base.iicoData)
  iicoCtrl := Conformance.liftCycleRelB T B (fun tr => tr.base.iicoCtrl)
  iicoOrder := Conformance.liftCycleRelB T B (fun tr => tr.base.iicoOrder)

abbrev ord : Rel E := fun a b => rank a < rank b

theorem init_val (a : Addr) : (ex.ev (.mem (.init a))).val = 0 := by
  simp [ex, Conformance.runBaseEvB, Conformance.runBaseEvMT, Conformance.runBaseEv,
    RunTrace.toIface, memFn, run]

/-- Memory events (not barriers) have location `locOf` and size 1. -/
theorem loc_ev (e : E) (h : (ex.ev e).isW = true ∨ (ex.ev e).isR = true) :
    (ex.ev e).loc = some (locOf e) ∧ (ex.ev e).size = 1 := by
  rcases ev_cases e with
      ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact ⟨rfl, rfl⟩ | (rcases h with h | h <;> exact absurd h (by decide))

theorem locRel_iff (v : Variant) (a b : E)
    (ha : (ex.ev a).isW = true ∨ (ex.ev a).isR = true)
    (hb : (ex.ev b).isW = true ∨ (ex.ev b).isR = true) :
    ex.locRel v a b ↔ locOf a = locOf b := by
  have ha := loc_ev a ha; have hb := loc_ev b hb
  unfold CandidateExec.locRel
  split
  · simp only [Event.overlapsLoc, ha.1, hb.1, ha.2, hb.2, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro ⟨h1, h2⟩; exact BitVec.eq_of_toNat_eq (by omega)
    · intro h; rw [h]; omega
  · simp only [Event.sameExactLoc, ha.1, hb.1, beq_iff_eq]

theorem rank_eq_loc (a b : E) (hwa : evW a = true) (hwb : evW b = true) (h : rank a = rank b)
    (hl : locOf a = locOf b) : a = b := by
  rcases ev_cases a with
      ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ev_cases b with
      ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | (cases hl; rfl)
    | exact absurd hwa (by decide)
    | exact absurd hwb (by decide)
    | exact absurd h (Nat.ne_of_lt (Nat.succ_pos _))
    | exact absurd h (Nat.ne_of_lt (Nat.succ_pos _)).symm
    | exact absurd h (by decide)

theorem po_ord (a b : E) (h : ex.po a b) : ord a b := by
  rcases ev_cases a with
      ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ev_cases b with
      ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact Nat.succ_pos _
    | decide
    | exact False.elim h
    | exact absurd h.1 (by decide)
    | (obtain ⟨i, hi, hlt, -⟩ := h
       simp only [m0, m1, m2, m3, m5, m7, b4, b6, Conformance.RunEvB.stepIdx,
         Conformance.RunEv.stepIdx, Option.map_some, Option.map_none, Option.some.injEq,
         reduceCtorEq] at hi hlt <;> subst hi <;> simp at hlt)
    | (rcases h with ⟨-, h⟩ | ⟨h, -⟩ <;> simp [b4, b6] at h)
    | (obtain ⟨i', j', h1, h2, hlt⟩ := h <;> cases h1 <;> cases h2 <;> simp at hlt)
    | simp [ex, Conformance.runPoMTB, Conformance.runPoMT, Conformance.stepPo, Bridge.toIface,
        toExec, m0, m1, m2, m3, m5, m7] at h

theorem lift_rank {rel : ∀ tr : Conformance.HwTrace, Rel tr.carrier} (a b : E)
    (h : Conformance.liftCycleRelB T B rel a b) : rank a = rank b := by
  rcases ev_cases a with
      ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ev_cases b with
      ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | exact False.elim h
    | simp [Conformance.liftCycleRelB, Conformance.liftCycleRel, Conformance.stepCycleRel,
        m0, m1, m2, m3, m5, m7] at h

theorem rmw_empty : EmptyRel ex.rmw := by
  intro a b h
  rcases ev_cases a with
      ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ev_cases b with
      ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact False.elim h
    | (rcases h with ⟨i', j', h1, h2, hlt, -⟩ | ⟨i', j', h1, h2, hlt, -⟩ <;> cases h1 <;>
        cases h2 <;>
        simp at hlt)
    | simp [Conformance.liftCycleRelB, Conformance.liftCycleRel, Conformance.stepCycleRel,
        m0, m1, m2, m3, m5, m7] at h

theorem iico_empty : EmptyRel ex.iicoData ∧ EmptyRel ex.iicoCtrl ∧ EmptyRel ex.iicoOrder := by
  refine ⟨fun a b h => ?_, fun a b h => ?_, fun a b h => ?_⟩ <;>
  · rcases ev_cases a with
        ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases ev_cases b with
        ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact False.elim h
      | simp [Conformance.liftCycleRelB, Conformance.liftCycleRel, Conformance.stepCycleRel,
          m0, m1, m2, m3, m5, m7] at h

theorem rf_ord (w r : E) (h : ex.rf w r) : ord w r := by
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem rf_val (w r : E) (h : ex.rf w r) : (ex.ev w).val = (ex.ev r).val := by
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

theorem rf_total (r : E) (h : ex.R r) : ∃ w, ex.rf w r := by
  rcases ev_cases r with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact (Bool.false_ne_true h).elim
    | exact ⟨m2, .inl ⟨rfl, .inl rfl⟩⟩
    | exact ⟨m2, .inl ⟨rfl, .inr rfl⟩⟩
    | exact ⟨m1, .inr ⟨rfl, rfl⟩⟩

theorem co_tid (a b : E) (h : ex.co a b) : (ex.ev b).tid.isSome = true := by
  rcases ev_cases b with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd h.2.2.2 (Nat.not_lt_zero _)
  all_goals first | rfl | exact absurd h.2.1 (by decide)

theorem fr_ord (r w : E) (h : ex.fr r w) : ord r w := by
  obtain ⟨w0, hrf, hco⟩ := h
  rcases hrf with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases ev_cases w with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | decide
    | exact absurd hco.2.1 (by decide)
    | exact absurd hco.2.2.1 (by decide)
    | exact absurd hco.2.2.2 (by decide)
    | exact absurd hco.2.2.2 (Nat.not_lt_zero _)

theorem isW_or_R_of_W {a : E} (h : ex.W a) : (ex.ev a).isW = true ∨ (ex.ev a).isR = true := .inl h
theorem isW_or_R_of_R {a : E} (h : ex.R a) : (ex.ev a).isW = true ∨ (ex.ev a).isR = true := .inr h

theorem wellFormed (v : Variant) : ex.WellFormed v where
  rf_type := by
    intro w r h
    rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨rfl, rfl, (locRel_iff v _ _ (.inl rfl) (.inr rfl)).2 rfl⟩
  rf_func := by
    intro w1 w2 r h1 h2
    rcases h1 with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h2 with ⟨hw, hr | hr⟩ | ⟨hw, hr⟩ <;>
    first | exact hw.symm | exact absurd (congrArg rank hr) (by decide)
  co_loc := fun a b h => ⟨h.1, h.2.1, (locRel_iff v _ _ (.inl h.1) (.inl h.2.1)).2 h.2.2.1⟩
  co_irrefl := fun _ h => Nat.lt_irrefl _ h.2.2.2
  co_trans := fun _ _ _ h1 h2 =>
    ⟨h1.1, h2.2.1, h1.2.2.1.trans h2.2.2.1, Nat.lt_trans h1.2.2.2 h2.2.2.2⟩
  co_total_same_loc := by
    intro w1 w2 hw1 hw2 hl hne
    rw [locRel_iff v _ _ (.inl hw1) (.inl hw2)] at hl
    rcases Nat.lt_trichotomy (rank w1) (rank w2) with h | h | h
    · exact .inl ⟨hw1, hw2, hl, h⟩
    · exact absurd (rank_eq_loc _ _ hw1 hw2 h hl) hne
    · exact .inr ⟨hw2, hw1, hl.symm, h⟩
  rmw_type := fun r w h => (rmw_empty r w h).elim

theorem realizes (v : Variant) : Conformance.RealizesRunMTBar v T thr B ex :=
  ⟨barsOnCycles_runBars run, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rf_val, rf_total, co_tid,
    wellFormed v⟩

def gord (v : Variant) : OrderConsistent.GlobalOrd v ex where
  no_tag := fun a h => by
    rcases ev_cases a with
        ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Bool.false_ne_true h
  ord := ord
  ord_trans := fun _ _ _ h1 h2 => Nat.lt_trans h1 h2
  po_sub_ord := po_ord
  iicoData_sub_ord := fun a b h => (iico_empty.1 a b h).elim
  iicoCtrl_sub_ord := fun a b h => (iico_empty.2.1 a b h).elim
  iicoOrder_sub_ord := fun a b h => (iico_empty.2.2 a b h).elim
  rmw_sub_ord := fun a b h => (rmw_empty a b h).elim
  sm_comp_ord := fun a b c hab hbc => by
    have := lift_rank b c hbc
    show rank a < rank c
    rw [← this]; exact hab
  irrefl := fun _ h => Nat.lt_irrefl _ h
  rf_sub := rf_ord
  ca_sub := fun a b h => h.elim (fr_ord a b) (fun h => h.2.2.2)

theorem consistent (v : Variant) : Cat.Consistent v ex :=
  OrderConsistent.consistent_of_order (gord v) (OrderConsistent.atomicAxiom_of_rmw_empty rmw_empty)

theorem trans_ord {r : Rel E} (h : Included r ord) : Included (rPlus r) ord := by
  intro a b hab
  induction hab with
  | single hs => exact h _ _ hs
  | tail _ hs ih => exact Nat.lt_trans ih (h _ _ hs)

theorem blocks (v : Variant) : Conformance.BlocksAtAtomicMTB v T B ex := by
  intro a h
  have hsub : Included (rUnion (Cat.ob v ex) (Conformance.atomicBoundaryOrderMTB T B)) ord := by
    intro x y hxy
    rcases hxy with hob | ⟨i, j, hi, hj, hlt, -⟩
    · exact OrderConsistent.ob_sub (gord v) x y hob
    · show rank x < rank y
      simp only [rank, hi, hj]
      omega
  exact Nat.lt_irrefl _ (trans_ord hsub a a h)

theorem ext_read {x : E} (hx : x = m3 ∨ x = m5 ∨ x = m7) : Seqlock.ExtToWrites ex x := by
  refine ⟨fun w h => ?_, fun w h => ?_⟩
  · rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> exact fun h => absurd h.2 (by decide)
  · obtain ⟨w0, hrf, hco⟩ := h
    have := fr_ord x w ⟨w0, hrf, hco⟩
    rcases hrf with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases ev_cases w with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd hco.2.1 (by decide)
      | exact absurd hco.2.2.1 (by decide)
      | exact absurd hco.2.2.2 (by decide)
      | exact absurd hco.2.2.2 (Nat.not_lt_zero _)

/-- **The run-level seqlock reader theorem applies**: every hypothesis discharged; the reader's
ordering comes from the two `DMB ISHLD` cycles. -/
theorem pass (v : Variant) :
    (∀ wd0 w', ex.Exp wd0 → Conformance.atomicStepOrderB T B wd0 m2 → ex.rf w' m5 →
      ¬ ex.co w' wd0) ∧
    (∀ ws' wd', ex.Exp ws' → ex.Exp wd' → ex.co m2 ws' → Conformance.atomicStepOrderB T B ws' wd' →
      ¬ ex.rf wd' m5) :=
  MemModelSeqlockRun.seqlock_run_pass_sail run (realizes v) (blocks v)
    (i1 := ⟨3, by decide⟩) (ib1 := ⟨4, by decide⟩) (id := ⟨5, by decide⟩) (ib2 := ⟨6, by decide⟩)
    (i2 := ⟨7, by decide⟩) (rs1 := m3) (rd := m5) (rs2 := m7) (ws := m2)
    ⟨0, by decide⟩ ⟨0, by decide⟩ rfl rfl rfl (by decide) ⟨rfl, rfl, rfl, rfl⟩ rfl rfl
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ ⟨Bool.false_ne_true, Bool.false_ne_true⟩
    ⟨ext_read (.inl rfl), ext_read (.inr (.inl rfl)), ext_read (.inr (.inr rfl))⟩
    ⟨rfl, rfl⟩ (.inl ⟨rfl, .inl rfl⟩) (.inl ⟨rfl, .inr rfl⟩)

/-- The instance's content: the data read's source is not `co`-before the kernel's data store
(step 1), which precedes the even counter write (step 2) both counter reads saw. -/
theorem reader_sees_data (v : Variant) : ∀ w', ex.rf w' m5 → ¬ ex.co w' m1 :=
  fun w' hrf => (pass v).1 m1 w' rfl ⟨1, 2, rfl, rfl, by decide, nofun, nofun⟩ hrf

theorem proto (v : Variant) : MemModelSeqlockRun.WriterProtocol v ex m2 m5 := by
  refine ⟨fun w hw hl => ?_, fun d hw hl hu i j hi hj hle => ?_⟩
  · rcases ev_cases w with
      ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact .inl rfl
      | exact (Bool.false_ne_true hw).elim
      | exact .inr nofun
  · rcases ev_cases d with
      ⟨_, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact (Bool.false_ne_true hw).elim
      | exact absurd ((locRel_iff v _ _ (.inl hw) (.inr rfl)).1 hl) (by decide)
      | (cases hi; cases hj; exact absurd hle (by decide))
      | exact absurd hj (by simp [Conformance.RunEvB.stepIdx, Conformance.RunEv.stepIdx])

/-- **The vDSO snapshot theorem applies** (writer protocol discharged): the data read's source
`m1` is `co`-after every kernel data store before the counter write, and is before it. -/
theorem snapshot (v : Variant) :
    (∀ d, ex.Exp d → ex.W d → Conformance.atomicStepOrderB T B d m2 → ex.locRel v d m1 →
      d = m1 ∨ ex.co d m1) ∧
    (∀ i j, m2.stepIdx = some i → m1.stepIdx = some j → j < i) :=
  MemModelSeqlockRun.vdso_seqlock_snapshot run (realizes v) (blocks v)
    (i1 := ⟨3, by decide⟩) (ib1 := ⟨4, by decide⟩) (id := ⟨5, by decide⟩) (ib2 := ⟨6, by decide⟩)
    (i2 := ⟨7, by decide⟩) (rs1 := m3) (rd := m5) (rs2 := m7) (ws := m2)
    ⟨0, by decide⟩ ⟨0, by decide⟩ rfl rfl rfl (by decide) ⟨rfl, rfl, rfl, rfl⟩ rfl rfl
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ ⟨Bool.false_ne_true, Bool.false_ne_true⟩
    ⟨ext_read (.inl rfl), ext_read (.inr (.inl rfl)), ext_read (.inr (.inr rfl))⟩
    ⟨rfl, rfl⟩ (.inl ⟨rfl, .inl rfl⟩) (.inl ⟨rfl, .inr rfl⟩) (proto v) (.inr ⟨rfl, rfl⟩)

end CertiFFI.Card.Rules.Release.Export.MemModelSeqlockRunWitness
