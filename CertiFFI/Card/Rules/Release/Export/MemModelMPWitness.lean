/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.MemModelConcurrency
@[expose] public section
/-!
# Witness for global DRF-SC and the boundary consumer (Lane CO, D2049 W2/W3)

A concrete 2-thread message-passing run in Sail log format with no OS step (one-byte accesses;
`x = 0x100`, `flag = 0x300`):

| step | agent | Sail access |
|---|---|---|
| 0 | thread 0 | `STR` 1 to `x` |
| 1 | thread 0 | `STLR` 1 to `flag` (release) |
| 2 | thread 1 | `LDAR` `flag`, observes 1 (acquire) |
| 3 | thread 1 | `LDR` `x`, observes 1 |

Candidate execution `ex`: `rf` 1→2, 0→3; `co` = writes of a location in step order (initial
write first); `rmw` empty. For EVERY variant:
* W2: `witness_drf` discharges all hypotheses of `MemModelConcurrency.drf_sc_run`
  (`RealizesRunMT`, `Cat.Consistent`, global `DataRaceFree`: both cross-thread conflicts are
  hb-ordered through `STLR → LDAR`), and `witness_sc` applies it.
* W3: `witness_blocks` discharges all hypotheses of `Bridge.crossAgentForward_of_blocks`
  (`RealizesRunMT`, `BlocksAtBoundariesMT`: the run's step order is a sequential interleaving),
  and `witness_crossAgentForward` applies it.
* `mp_sees_data`: the instance's content, the data read reads the data write.

Proof device as `MemModelConcurrencyWitness`: one global order `rank` (the bridge's linear index)
gives `Cat.Consistent` and the boundary premise; the rest are finite case checks.
-/

open CertiFFI.Card.Rules.Std.MemModel
open CertiFFI.Card.Rules.Release.Export.MemModelConcurrency
open CertiFFI.Card.Rules.Std.MemModel.Bridge
open CertiFFI.Card.Rules.Std.MemModel.Bridge.RunStep
open CertiFFI.Card.Rules.Std.MemModel.Bridge.RunTrace
open CertiFFI.Card.Rules.Std.MemModel.Conformance
open CertiFFI.Card.Rules.Std.MemModel.Conformance.RunEv
namespace CertiFFI.Card.Rules.Release.Export.MemModelMPWitness
set_option autoImplicit false
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge IsaWitness.Std.MemModel.Bridge.Thread
open Sail Sail.ConcurrencyInterfaceV1

def wrE (pa : Nat) (b : BitVec 8) (s : Access_strength) : Sail.ConcurrencyInterfaceV1.Event :=
  .memWrite pa 1 none (.AK_explicit ⟨.AV_plain, s⟩) (some b) none

def rdE (pa : Nat) (s : Access_strength) : Sail.ConcurrencyInterfaceV1.Event :=
  .memRead pa 1 none (.AK_explicit ⟨.AV_plain, s⟩) false

def cyc (log : List Sail.ConcurrencyInterfaceV1.Event) (o : BitVec 8) : HwTrace :=
  { log, mem := ∅, obs := fun _ => o, singleThreaded := False }

def run : RunTrace :=
  ⟨∅, [.cycle (cyc [wrE 0x100 1 .AS_normal] 0),
       .cycle (cyc [wrE 0x300 1 .AS_rel_or_acq] 0),
       .cycle (cyc [rdE 0x300 .AS_rel_or_acq] 1),
       .cycle (cyc [rdE 0x100 .AS_normal] 1)]⟩

abbrev T := run.toIface
def thr : Nat → Nat := fun i => if i < 2 then 0 else 1

def ev0 : Conformance.RunEv T := .step ⟨0, by decide⟩ ⟨.inl ⟨0, by decide⟩, rfl⟩
def ev1 : Conformance.RunEv T := .step ⟨1, by decide⟩ ⟨.inl ⟨0, by decide⟩, rfl⟩
def ev2 : Conformance.RunEv T := .step ⟨2, by decide⟩ ⟨.inl ⟨0, by decide⟩, rfl⟩
def ev3 : Conformance.RunEv T := .step ⟨3, by decide⟩ ⟨.inl ⟨0, by decide⟩, rfl⟩

theorem ev_cases (e : Conformance.RunEv T) :
    (∃ a, e = .init a) ∨ e = ev0 ∨ e = ev1 ∨ e = ev2 ∨ e = ev3 := by
  rcases e with a | ⟨⟨k, hk⟩, e⟩
  · exact .inl ⟨a, rfl⟩
  · match k, hk, e with
    | 0, _, ⟨.inl ⟨0, _⟩, _⟩ => exact .inr (.inl rfl)
    | 0, _, ⟨.inr a, h⟩ => simp [Bridge.toIface, toExec, evOf] at h
    | 1, _, ⟨.inl ⟨0, _⟩, _⟩ => exact .inr (.inr (.inl rfl))
    | 1, _, ⟨.inr a, h⟩ => simp [Bridge.toIface, toExec, evOf] at h
    | 2, _, ⟨.inl ⟨0, _⟩, _⟩ => exact .inr (.inr (.inr (.inl rfl)))
    | 2, _, ⟨.inr a, h⟩ => simp [Bridge.toIface, toExec, evOf] at h
    | 3, _, ⟨.inl ⟨0, _⟩, _⟩ => exact .inr (.inr (.inr (.inr rfl)))
    | 3, _, ⟨.inr a, h⟩ => simp [Bridge.toIface, toExec, evOf] at h

def key : Conformance.RunEv T → Option (Nat × Nat)
  | .init _ => none
  | .step i e => some (i.val, (runEvLocalIdx run i e).val)
def rank : Conformance.RunEv T → Nat
  | .init _ => 0
  | .step i e => (toLinIdx run i e).val + 1

def locTab : Nat → Addr
  | 0 => 0x100#64 | 1 => 0x300#64 | 2 => 0x300#64 | _ => 0x100#64

def locOf' : Conformance.RunEv T → Addr
  | .init a => a
  | .step i _ => locTab i.val

def evW (e : Conformance.RunEv T) : Bool := (Conformance.runBaseEvMT T thr e).isW

def rfP : List ((Nat × Nat) × (Nat × Nat)) := [((1, 0), (2, 0)), ((0, 0), (3, 0))]

def ex : CandidateExec (Conformance.RunEv T) where
  ev := Conformance.runBaseEvMT T thr
  po := Conformance.runPoMT T thr
  rf := fun w r => ∃ p q, key w = some p ∧ key r = some q ∧ (p, q) ∈ rfP
  co := fun a b => evW a = true ∧ evW b = true ∧ locOf' a = locOf' b ∧ rank a < rank b
  rmw := Conformance.liftCycleRel T (fun tr => tr.base.rmw)
  amo := Conformance.liftCycleRel T (fun tr => tr.base.amo)
  lxsx := Conformance.liftCycleRel T (fun tr => tr.base.lxsx)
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

theorem rmw_empty : EmptyRel ex.rmw := by
  intro a b h
  rcases ev_cases a with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl <;>
    rcases ev_cases b with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl <;>
    first
    | exact False.elim h
    | (rcases h with ⟨i', j', h1, h2, hlt, -⟩ | ⟨i', j', h1, h2, hlt, -⟩ <;> cases h1 <;>
        cases h2 <;> simp at hlt)
    | simp [Conformance.liftCycleRel, Conformance.stepCycleRel, ev0, ev1, ev2, ev3] at h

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
    | (obtain ⟨i', h1, h2⟩ := h; cases h1; cases h2)
    | (obtain ⟨i', h1, h2⟩ := h; simp_all)

theorem rf_src {w r : Conformance.RunEv T} (h : ex.rf w r) :
    (w = ev1 ∧ r = ev2) ∨ (w = ev0 ∧ r = ev3) := by
  obtain ⟨p, q, hp, hq, hm⟩ := h
  rcases ev_cases w with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl <;>
    rcases ev_cases r with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl <;> cases hp <;> cases hq <;>
    first
    | exact absurd hm (by decide)
    | exact .inl ⟨rfl, rfl⟩
    | exact .inr ⟨rfl, rfl⟩

theorem rf_ord (w r : Conformance.RunEv T) (h : ex.rf w r) : ord w r := by
  rcases rf_src h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem rf_val (w r : Conformance.RunEv T) (h : ex.rf w r) : (ex.ev w).val = (ex.ev r).val := by
  rcases rf_src h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

theorem rf_total (r : Conformance.RunEv T) (h : ex.R r) : ∃ w, ex.rf w r := by
  rcases ev_cases r with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl
  all_goals first
    | exact (Bool.false_ne_true h).elim
    | exact ⟨ev1, ⟨_, _, rfl, rfl, by decide⟩⟩
    | exact ⟨ev0, ⟨_, _, rfl, rfl, by decide⟩⟩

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
    | exact absurd hco.2.2.1 (by decide)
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
  rmw_type := fun r w h => (rmw_empty r w h).elim

theorem realizes (v : Variant) : Conformance.RealizesRunMT v T thr ex :=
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
  rmw_sub_ord := fun a b h => (rmw_empty a b h).elim
  sm_comp_ord := fun a b c hab hbc => by
    have := lift_same b c hbc
    show rank a < rank c
    rw [← this]; exact hab
  irrefl := fun _ h => Nat.lt_irrefl _ h
  rf_sub := rf_ord
  ca_sub := fun a b h => h.elim (fr_ord a b) (fun h => h.2.2.2)

theorem consistent (v : Variant) : Cat.Consistent v ex :=
  OrderConsistent.consistent_of_order (gord v) (OrderConsistent.atomicAxiom_of_rmw_empty rmw_empty)

theorem trans_ord {r : Rel (Conformance.RunEv T)} (h : Included r ord) :
    Included (rPlus r) ord := by
  intro a b hab
  induction hab with
  | single hs => exact h _ _ hs
  | tail _ hs ih => exact Nat.lt_trans ih (h _ _ hs)

/-- W3: the run's step order is a sequential interleaving (`BlocksAtBoundariesMT`). -/
theorem blocks (v : Variant) : Conformance.BlocksAtBoundariesMT v T thr ex := by
  intro a h
  have hsub : Included (rUnion (Cat.ob v ex) (Conformance.boundaryOrderMT T thr)) ord := by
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

theorem sync12 : DRFSC.syncEdge ex ev1 ev2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, .inl rfl, ⟨_, _, rfl, rfl, by decide⟩,
    fun h => absurd h.2 (by decide)⟩

theorem pe01 : DRFSC.poExpM ex ev0 ev1 := ⟨rfl, rfl, rfl, rfl, ⟨by decide, rfl⟩⟩
theorem pe23 : DRFSC.poExpM ex ev2 ev3 := ⟨rfl, rfl, rfl, rfl, ⟨by decide, rfl⟩⟩
theorem hb12 : DRFSC.hb ex ev1 ev2 := .single (.inr sync12)
theorem hb03 : DRFSC.hb ex ev0 ev3 :=
  .tail (.tail (.single (.inl pe01)) (.inr sync12)) (.inl pe23)

/-- W2: global data-race freedom (both cross-thread conflicts are hb-ordered). -/
theorem drf (v : Variant) : DRFSC.DataRaceFree v ex := by
  intro a b _ _ hpa hpb hc hext
  have hl := sameLoc_loc v hc.2.2.2.2.2.1
  have hne := hc.2.2.2.2.1
  rcases ev_cases a with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl <;>
    rcases ev_cases b with ⟨_, rfl⟩ | rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hne
    | exact absurd hl (by decide)
    | exact (Bool.false_ne_true hpa).elim
    | exact (Bool.false_ne_true hpb).elim
    | exact (hext ⟨rfl, rfl⟩).elim
    | exact .inl hb12
    | exact .inr hb12
    | exact .inl hb03
    | exact .inr hb03

/-- **W2**: every hypothesis of `drf_sc_run` holds for the witness run, for every variant. -/
theorem witness_drf (v : Variant) :
    Conformance.RealizesRunMT v T thr ex ∧ Cat.Consistent v ex ∧ DRFSC.DataRaceFree v ex :=
  ⟨realizes v, consistent v, drf v⟩

/-- `drf_sc_run` applied. -/
theorem witness_sc (v : Variant) : DRFSC.SequentiallyConsistent ex :=
  MemModelConcurrency.drf_sc_run (v := v) ex (realizes v) (consistent v) (drf v)

/-- **W3**: every hypothesis of `crossAgentForward_of_blocks` holds, for every variant. -/
theorem witness_blocks (v : Variant) :
    Conformance.RealizesRunMT v T thr ex ∧ Conformance.BlocksAtBoundariesMT v T thr ex :=
  ⟨realizes v, blocks v⟩

/-- `crossAgentForward_of_blocks` applied. -/
theorem witness_crossAgentForward (v : Variant) : Conformance.CrossAgentForward T thr ex :=
  Bridge.crossAgentForward_of_blocks (v := v) (realizes v) (blocks v)

/-- The instance's content: the data read reads the data write. -/
theorem mp_sees_data : ex.rf ev0 ev3 := ⟨_, _, rfl, rfl, by decide⟩

end CertiFFI.Card.Rules.Release.Export.MemModelMPWitness
