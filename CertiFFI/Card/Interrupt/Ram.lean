/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Lanes
public import CertiFFI.Card.Interrupt.Paired
public import IsaWitness.ModelIface.Arch.Export.AddressBound
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.Internal.LoadData
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.FetchReadAgree

/-! The RAM premises of the memory call nodes, from backing of the translated bytes. A successful
aligned translation inside one quantity reaches its bytes lane by lane, so byte facts about
translated user addresses give the facts the nodes ask of the whole access. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Machine
open IsaWitness.Std (State)
open IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.Std.Cycle (BackedRam)
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)
open IsaWitness.Cycle.Proof.User.Translation (okResult_some)
open CertiFFI.Card.Rules.Release.Export
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
set_option autoImplicit false
set_option maxRecDepth 20000

variable {s : State} {v : VA} {c : Cfg} {acc : ArmFull.AccessDescriptor} {n : Nat}

/-- A successful alternative of a data translation is its only one. -/
theorem okOfAlt {ac : IsaWitness.Std.Translate.Access} {m : IsaWitness.Std.Translate.PhysMem} (data : ac.fetch = false)
    {alt : Alt} {pa : Nat} {attrs : Attrs} {ng gp : Bool}
    (chosen : alt ∈ (translate c m ac v).alts) (ok : alt.outcome = .ok pa attrs ng gp) :
    okResult (translate c m ac v) = some (pa, alt.update) := by
  rcases IsaWitness.Std.Translate.Proof.dataTranslation_cases c m ac v data with
    ⟨one, pa', attrs', ng', gp', single, ok'⟩ | faults
  · rw [single, List.mem_singleton] at chosen
    subst chosen
    rw [ok] at ok'
    cases ok'
    unfold okResult
    rw [single]
    obtain ⟨o, u⟩ := alt
    cases ok
    rfl
  · obtain ⟨kind, level, bad⟩ := faults alt chosen
    rw [ok] at bad
    cases bad

theorem okFst {ac : IsaWitness.Std.Translate.Access} {m : IsaWitness.Std.Translate.PhysMem}
    (data : ac.fetch = false) {alt : Alt} {pa : Nat} {attrs : Attrs} {ng gp : Bool}
    (chosen : alt ∈ (translate c m ac v).alts) (ok : alt.outcome = .ok pa attrs ng gp) :
    (okResult (translate c m ac v)).map Prod.fst = some pa :=
  Option.map_eq_some_iff.mpr ⟨(pa, alt.update), okOfAlt data chosen ok, rfl⟩

/-- A leaf update removes no byte. -/
theorem applyUpdate_isSome (ee : Bool) (m : Std.ExtHashMap Nat (BitVec 8))
    (u : Option LeafUpdate) {x : Nat} (h : (m.get? x).isSome = true) :
    ((applyUpdate ee m u).get? x).isSome = true := by
  cases u with
  | none => exact h
  | some u =>
    unfold applyUpdate
    generalize List.range 8 = l
    induction l generalizing m with
    | nil => exact h
    | cons i l ih =>
      apply ih
      rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
      split
      · rfl
      · rw [← Std.ExtHashMap.get?_eq_getElem?]; exact h

/-- The node facts of an aligned access of `n` bytes inside one quantity. -/
theorem lanesRam {ac : IsaWitness.Std.Translate.Access} (data : ac.fetch = false)
    (cfg : cfgAt s v = some c) (qty : inQuantity16 v n) (width : n ≤ 16) (pos : 0 < n)
    (backed : ∀ i < n, ∀ q u,
      okResult (translate c (memOf s) ac (v + BitVec.ofNat 64 i)) = some (q, u) → BackedRam s q)
    {alt : Alt} {pa : Nat} {attrs : Attrs} {ng gp : Bool}
    (chosen : alt ∈ (translate c (memOf s) ac v).alts) (ok : alt.outcome = .ok pa attrs ng gp) :
    (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
      ReadBacked n pa {s with mem := applyUpdate c.ee s.mem alt.update} := by
  have res := okFst data chosen ok
  have lane : ∀ i < n, BackedRam s (pa + i) := by
    intro i hi
    obtain ⟨_, u, b⟩ := laneResult cfg qty width res hi
    exact backed i hi _ u b
  refine ⟨fun i hi => (lane i hi).2, ?_, fun i hi => ?_⟩
  · obtain ⟨_, u, b⟩ := laneResult cfg qty width res (i := n - 1) (by omega)
    obtain ⟨at', g', p', one⟩ := okResult_some b
    have mem : (⟨.ok (pa + (n - 1)) at' g' p', u⟩ : Alt) ∈
        (translate c (memOf s) ac (v + BitVec.ofNat 64 (n - 1))).alts := by
      rw [one]; exact List.mem_singleton_self _
    have := successBound mem rfl
    omega
  · exact Option.isSome_iff_exists.mp (applyUpdate_isSome _ _ _ (lane i hi).1)

/-- Backing of the bytes a store of the span reaches. -/
def WriteBacked (s : State) (v : VA) (n : Nat) : Prop :=
  ∀ i < n, ∀ q, IsaWitness.Std.Leak.el0WritePA? s (v + BitVec.ofNat 64 i) = some q →
    BackedRam s q

/-- Backing of the bytes a load of the span reaches. -/
def ReadBackedAt (s : State) (v : VA) (n : Nat) : Prop :=
  ∀ i < n, ∀ q, el0ReadPA? s (v + BitVec.ofNat 64 i) = some q → BackedRam s q

theorem storeLanes (cfg : cfgAt s v = some c) (qty : inQuantity16 v n) (width : n ≤ 16)
    (pos : 0 < n) (gpr : acc.acctype = .AccessType_GPR) (store : StoreAcc acc)
    (backed : WriteBacked s v n) :
    ∀ alt ∈ (translate c (memOf s) (accessOf acc true) v).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 := by
  intro alt chosen pa attrs ng gp ok
  have e : accessOf acc true = ⟨false, false, true, true⟩ := by
    unfold accessOf
    rw [gpr, store.read, store.write]
    rfl
  rw [e] at chosen
  have h := lanesRam (ac := ⟨false, false, true, true⟩) rfl cfg qty width pos (fun i hi q u b =>
    backed i hi q (by
      obtain ⟨a, _⟩ := laneResult (i := i) cfg qty width (okFst rfl chosen ok) hi
      simp only [IsaWitness.Std.Leak.el0WritePA?, el0Write?, a, Option.bind_eq_bind,
        Option.bind_some, b, Option.map_some])) chosen ok
  exact ⟨h.1, h.2.1⟩

theorem loadLanes (cfg : cfgAt s v = some c) (qty : inQuantity16 v n) (width : n ≤ 16)
    (pos : 0 < n) (gpr : acc.acctype = .AccessType_GPR) (load : DataLoadAcc acc)
    (backed : ReadBackedAt s v n) :
    ∀ alt ∈ (translate c (memOf s) (accessOf acc true) v).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ReadBacked n pa {s with mem := applyUpdate c.ee s.mem alt.update} := by
  intro alt chosen pa attrs ng gp ok
  have e : accessOf acc true = ⟨false, true, false, true⟩ := by
    unfold accessOf
    rw [gpr, load.read, load.write]
    rfl
  rw [e] at chosen
  exact lanesRam (ac := ⟨false, true, false, true⟩) rfl cfg qty width pos (fun i hi q u b =>
    backed i hi q (by
      obtain ⟨a, _⟩ := laneResult (i := i) cfg qty width (okFst rfl chosen ok) hi
      simp only [el0ReadPA?, a, Option.bind_eq_bind, Option.bind_some, b, pure])) chosen ok

/-! The premises in the form the paired nodes take them. -/

theorem ramOf (cfg : cfgAt s v = some c) (qty : inQuantity16 v n) (width : n ≤ 16) (pos : 0 < n)
    (gpr : acc.acctype = .AccessType_GPR) (store : StoreAcc acc) (backed : WriteBacked s v n)
    (al : ArmFull.Functions.IsAligned__1 v n = true) : Ram s c acc v n := by
  unfold Ram
  rw [al]
  exact storeLanes cfg qty width pos gpr store backed

theorem ramReadOf (cfg : cfgAt s v = some c) (qty : inQuantity16 v n) (width : n ≤ 16)
    (pos : 0 < n) (gpr : acc.acctype = .AccessType_GPR) (load : DataLoadAcc acc)
    (backed : ReadBackedAt s v n) (al : ArmFull.Functions.IsAligned__1 v n = true) :
    RamRead s c acc v n := by
  unfold RamRead
  rw [al]
  exact loadLanes cfg qty width pos gpr load backed

theorem ramPOf (cfg : cfgAt s v = some c) (qty : inQuantity16 v n) (width : n ≤ 16) (pos : 0 < n)
    (gpr : acc.acctype = .AccessType_GPR) (store : StoreAcc acc) (backed : WriteBacked s v n)
    (al : isAligned v (n / 2) = true) : RamP s c acc v n := by
  unfold RamP
  rw [al]
  exact storeLanes cfg qty width pos gpr store backed

theorem ramReadPOf (cfg : cfgAt s v = some c) (qty : inQuantity16 v n) (width : n ≤ 16)
    (pos : 0 < n) (gpr : acc.acctype = .AccessType_GPR) (load : DataLoadAcc acc)
    (backed : ReadBackedAt s v n) (al : isAligned v (n / 2) = true) : RamReadP s c acc v n := by
  unfold RamReadP
  rw [al]
  exact loadLanes cfg qty width pos gpr load backed

/-- A crossing store pair: the low half from `s`; the high half from every state the low half
can reach, where it must again be in scope, ready, configured and backed. -/
theorem crossRamOf (cfg : cfgAt s v = some c) (qty : inQuantity16 v (readHalf n))
    (width : readHalf n ≤ 16) (pos : 0 < readHalf n)
    (gpr : acc.acctype = .AccessType_GPR) (store : StoreAcc acc)
    (backed : WriteBacked s v (readHalf n))
    (qtyHigh : inQuantity16 (Sail.BitVec.addInt v (readHalf n)) (readHalf n))
    (second : ∀ (low : BitVec (8 * readHalf n)) t,
      StorePost s (translate c (memOf s) (accessOf acc true) v) c.ee (readHalf n) low t →
      InScope t (Sail.BitVec.addInt v (readHalf n)) acc c ∧
        IsaWitness.Std.UserView.CycleExecReady t ∧
        cfgAt t (Sail.BitVec.addInt v (readHalf n)) = some c ∧
        WriteBacked t (Sail.BitVec.addInt v (readHalf n)) (readHalf n)) :
    CrossRam s c acc v n :=
  ⟨storeLanes cfg qty width pos gpr store backed, fun low t post =>
    let h := second low t post
    ⟨h.1, h.2.1, storeLanes h.2.2.1 qtyHigh width pos gpr store h.2.2.2⟩⟩

/-- A crossing load pair, likewise. -/
theorem crossRamReadOf (cfg : cfgAt s v = some c) (qty : inQuantity16 v (readHalf n))
    (width : readHalf n ≤ 16) (pos : 0 < readHalf n)
    (gpr : acc.acctype = .AccessType_GPR) (load : DataLoadAcc acc)
    (backed : ReadBackedAt s v (readHalf n))
    (qtyHigh : inQuantity16 (Sail.BitVec.addInt v (readHalf n)) (readHalf n))
    (second : ∀ (low : BitVec (readHalf n * 8)) t,
      ReadPost s (translate c (memOf s) (accessOf acc true) v) c.ee (readHalf n) low t →
      InScope t (Sail.BitVec.addInt v (readHalf n)) acc c ∧
        IsaWitness.Std.UserView.CycleExecReady t ∧
        cfgAt t (Sail.BitVec.addInt v (readHalf n)) = some c ∧
        ReadBackedAt t (Sail.BitVec.addInt v (readHalf n)) (readHalf n)) :
    CrossRamRead s c acc v n :=
  ⟨loadLanes cfg qty width pos gpr load backed, fun low t post =>
    let h := second low t post
    ⟨h.1, h.2.1, loadLanes h.2.2.1 qtyHigh width pos gpr load h.2.2.2⟩⟩

end CertiFFI.Card.Interrupt
end
