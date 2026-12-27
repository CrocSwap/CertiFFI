/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.MemSet2D
public import CertiFFI.Card.Rules.Release.Export.FetchUpdateView
public import CertiFFI.Card.Rules.Release.Export.WriteReadyNormal
public import CertiFFI.Card.Rules.Release.Export.KitStpHalf
public import CertiFFI.Card.Rules.Release.Export.KitStoreVec
public import CertiFFI.Card.Rules.Release.TwoRun.CycleFetchS0

@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.TwoRun.StoreFrame
open IsaWitness.Release.TwoRun
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Leak
open IsaWitness.Std.UserView IsaWitness.ModelIface.Step.TwoRun
open CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 40000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr

abbrev Plan := List (Nat × Option LeafUpdate)

private theorem bind_congr {α β : Type} {x y : Option α} {f g : α → Option β}
    (e : x = y) (h : ∀ a, x = some a → f a = g a) : x.bind f = y.bind g := by
  subst y
  cases x with
  | none => rfl
  | some a => exact h a rfl

theorem plan_eq {L : Lab} {s t : State} (h : Low L s t)
    (walk : WalkCongr.WalkRegsEqHDE s.regs t.regs) (tab : TablesPublic L.pubMem s)
    (va : BitVec 64) (n : Nat) :
    ArchExport.Mem.Store.writePlan s va n = ArchExport.Mem.Store.writePlan t va n := by
  have atEq : ArchExport.Mem.Store.writeAt? s = ArchExport.Mem.Store.writeAt? t := by
    funext v al
    unfold ArchExport.Mem.Store.writeAt?
    refine bind_congr (cfgAt_eq_of_walkRegsEqHDE (s₁ := s) (s₂ := t) walk v) ?_
    intro c eq
    apply congrArg okResult
    symm
    refine IsaWitness.Std.Translate.readSetLocal c _ v (memOf s) (memOf t) fun a ha i hi => ?_
    simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
    rw [h.mem (a + i) (tab v c _ eq a ha i hi)]
  unfold ArchExport.Mem.Store.writePlan
  rw [atEq]

abbrev Bytes := Std.ExtHashMap Nat (BitVec 8)

def put (ee : Bool) (data : Nat → BitVec 8) (m : Bytes) (x : (Nat × Option LeafUpdate) × Nat) :=
  (applyUpdate ee m x.1.2).insert x.1.1 (data x.2)

/-- Each public destination must receive the same byte in both runs.
The translation updates need not be empty. -/
theorem fold_agree {pub : Nat → Prop} {m m' : Bytes} (ee : Bool) (a b : Nat → BitVec 8)
    (xs : List ((Nat × Option LeafUpdate) × Nat))
    (same : ∀ p ∈ xs, pub p.1.1 → a p.2 = b p.2)
    (h : ∀ pa, pub pa → m.get? pa = m'.get? pa) :
    ∀ pa, pub pa → (xs.foldl (put ee a) m).get? pa = (xs.foldl (put ee b) m').get? pa := by
  induction xs generalizing m m' with
  | nil => exact h
  | cons x xs ih =>
    apply ih (fun p hp => same p (List.mem_cons_of_mem _ hp))
    intro pa hp
    by_cases eq : x.1.1 = pa
    · subst pa
      simp only [put, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert,
        beq_iff_eq, ↓reduceIte, same x (List.mem_cons_self ..) hp]
    simpa only [put, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert,
      beq_iff_eq, eq, ↓reduceIte] using applyUpdate_get?_agree (ee := ee) h x.1.2 pa hp

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_WpDet

/-- A write plan may update page tables. Only its data destinations must be private. -/
def Private (pub : Nat → Prop) (s : State) (va : BitVec 64) (n : Nat) : Prop :=
  ∀ plan, ArchExport.Mem.Store.writePlan s va n = some plan → ∀ p ∈ plan, ¬ pub p.1

theorem mem_after {L : Lab} {s t u v : State} {va : BitVec 64} {acc accR : AccessDescriptor}
    {n : Nat} {pair : Bool} {a b : BitVec (n * 8)}
    (h : Low L s t) (walk : WalkCongr.WalkRegsEqHDE s.regs t.regs) (tab : TablesPublic L.pubMem s)
    (safe : Private L.pubMem s va n ∨ a = b)
    (ws : WriteReady s va acc n pair false) (wt : WriteReady t va accR n pair false)
    (left : (Mem.Call.writeP va n acc pair a).run s = .ok () u)
    (right : (Mem.Call.writeP va n accR pair b).run t = .ok () v) :
    ∀ pa, L.pubMem pa → u.mem.get? pa = v.mem.get? pa := by
  obtain ⟨C, plan, I, A, M, size, pairs, scope, eq, ok, little, ord, _⟩ := ws
  obtain ⟨C', plan', I', A', M', size', pairs', scope', eq', ok', little', ord', _⟩ := wt
  have cfg := cfgAt_eq_of_walkRegsEqHDE (s₁ := s) (s₂ := t) walk va
  rw [I.cfg, I'.cfg] at cfg
  cases Option.some.inj cfg
  have same := plan_eq h walk tab va n
  rw [eq, eq'] at same
  cases Option.some.inj same
  rw [storePlanMem I A M size pairs scope eq ok little ord (Or.inr (Or.inl ⟨rfl, left⟩)),
    storePlanMem I' A' M' size' pairs' scope' eq' ok' little' ord' (Or.inr (Or.inl ⟨rfl, right⟩))]
  refine fold_agree C.ee (fun i => (a.cast (Nat.mul_comm n 8)).extractLsb' (8 * i) 8)
    (fun i => (b.cast (Nat.mul_comm n 8)).extractLsb' (8 * i) 8) plan.zipIdx ?_ h.mem
  rintro ⟨p, i⟩ hp publicByte
  rcases safe with sec | rfl
  · exact (sec plan eq p (by rw [(List.mem_zipIdx hp).2.2]; exact List.getElem_mem ..) publicByte).elim
  rfl

theorem choice_after {s t : State} {va : BitVec 64} {acc : AccessDescriptor}
    {n : Nat} {pair : Bool} {a : BitVec (n * 8)}
    (w : WriteReady s va acc n pair false)
    (plain : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (run : (Mem.Call.writeP va n acc pair a).run s = .ok () t) :
    t.choiceState = s.choiceState := by
  obtain ⟨C, plan, I, A, M, size, pairs, scope, eq, ok, little, _⟩ := w
  -- Specify the cast in the elimination motive so it depends only on the public interface.
  have post : ∃ t, Mem_set__2 va n acc pair false a s = .ok () t ∧
      (∀ l : { l : Loc // ∀ x ∈ IsaWitness.Std.Mem.CallFootprintFrames.memCallWrites,
          x.overlaps l = false },
        IsaWitness.Std.Mem.CallFootprintFrames.memOutside t l =
          IsaWitness.Std.Mem.CallFootprintFrames.memOutside s l) ∧
      t.regs.PSTATE = s.regs.PSTATE ∧ (∀ x, cfgAt t x = cfgAt s x) ∧
      t.mem = plan.zipIdx.foldl (fun m (p, i) =>
        (applyUpdate C.ee m p.2).insert p.1
          ((a.cast (Nat.mul_comm n 8)).extractLsb' (8 * i) 8)) s.mem ∧
      t.choiceState = s.choiceState ∧ t.cycleCount = s.cycleCount ∧ t.sailOutput = s.sailOutput :=
    memSet2_plan_plain s va acc n pair false a C plan I
      (storeAcc_of_data ⟨A.data, A.write, A.read, A.plain⟩ plain) M size pairs scope eq ok little
  obtain ⟨u, hu, _, _, _, _, choice, _⟩ := post
  have he : (Mem.Call.writeP va n acc pair a).run s = .ok () u := by
    simpa only [Mem.Call.run, Mem_set__1, Sail.BitVec.castWidth_eq] using hu
  rw [run] at he
  cases he
  exact choice

open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open WriteReadyView

/-- Every byte is writable and reaches a physical address allowed by the caller. -/
def WriteFootprint (allow : Nat → Prop) (s : State) (va : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, ∃ pa upd, el0Write? s (va + BitVec.ofNat 64 i) = some (pa, upd) ∧ allow pa

/-- A private destination permits different payloads in the two runs. -/
abbrev Destination (pub : Nat → Prop) (s : State) (va : BitVec 64) (n : Nat) :=
  WriteFootprint (fun pa => ¬ pub pa) s va n

theorem WriteFootprint.privatePlan {pub : Nat → Prop} {s : State} {va : BitVec 64} {n : Nat}
    (d : Destination pub s va n) (normal : ∀ i < n, NormalLeaf s (va + BitVec.ofNat 64 i)) :
    Private pub s va n := by
  have wr : ∀ i < n, (el0Write? s (va + BitVec.ofNat 64 i)).isSome := by
    intro i hi
    obtain ⟨_, _, e, _⟩ := d i hi
    rw [e]; rfl
  intro plan eq p hp
  rw [writePlan_normal normal wr] at eq
  cases eq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
  obtain ⟨_, _, e, sec⟩ := d i (List.mem_range.mp hi)
  rw [e]
  exact sec


theorem WriteFootprint.regs {allow : Nat → Prop} {s t : State} {va : BitVec 64} {n : Nat}
    (d : WriteFootprint allow s va n) (cfg : ∀ q, cfgAt t q = cfgAt s q) (hm : t.mem = s.mem) :
    WriteFootprint allow t va n := by
  intro i hi
  obtain ⟨pa, upd, eq, sec⟩ := d i hi
  refine ⟨pa, upd, ?_, sec⟩
  have m : memOf t = memOf s := by unfold memOf; rw [hm]
  unfold el0Write? at *
  rw [cfg, m]
  exact eq

theorem WriteFootprint.fetch {allow : Nat → Prop} {s t : State} {va : BitVec 64} {n : Nat}
    {c : Cfg} {pa : Nat} {upd : Option LeafUpdate}
    (d : WriteFootprint allow s va n) (cfg : ∀ q, cfgAt t q = cfgAt s q)
    (hc : cfgAt s s.regs._PC = some c)
    (ok : okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, upd))
    (hm : t.mem = applyUpdate c.ee s.mem upd) :
    WriteFootprint allow t va n := by
  intro i hi
  obtain ⟨p, _, eq, sec⟩ := d i hi
  obtain ⟨u, e⟩ := FetchUpdateView.el0Write?_keep_of_afOnly hc cfg
    (by rw [hm]; exact afOnlyFlagStep_applyUpdate_okResult ok rfl) eq
  exact ⟨p, u, e, sec⟩

end CertiFFI.Card.Rules.Release.TwoRun.StoreFrame
end
