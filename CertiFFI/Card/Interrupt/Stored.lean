/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Effect
public import IsaWitness.ModelIface.Step.Export.CardAbort
public import IsaWitness.Release.Export.TwoRunMachineTop

/-! The physical shape of the stores of one attempt, and the local memory obligations that
follow from it. A completed store, a store pair across two pages, a pair that faulted after its
low half and an access that faulted before any data byte all have this shape. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open IsaWitness.Std (State)
open IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.ModelIface.Step.Export.PairRetrySupply
open IsaWitness.ModelIface.Step.Export.ScalarLdpSupply
set_option autoImplicit false

/-- Physical byte `q` now holds `b` wherever `w q = some b`; every other byte outside the
descriptor bytes `desc` is unchanged. -/
structure Wrote (s t : State) (w : Nat → Option (BitVec 8)) (desc : Nat → Prop) : Prop where
  inside : ∀ q b, w q = some b → t.mem.get? q = some b
  outside : ∀ q, w q = none → ¬ desc q → t.mem.get? q = s.mem.get? q

/-- The bytes `byte j` at `pa + j` for `j < n`. -/
def span (pa n : Nat) (byte : Nat → BitVec 8) (q : Nat) : Option (BitVec 8) :=
  if pa ≤ q ∧ q < pa + n then some (byte (q - pa)) else none

/-- The descriptor bytes a translation alternative may update. -/
def descOf (alt : Alt) (q : Nat) : Prop :=
  ∃ lu, alt.update = some lu ∧ lu.addr ≤ q ∧ q < lu.addr + 8

/-- One model store between two states of the cycle. -/
theorem Wrote.of_post {u fin : State} {r : Result} {ee : Bool} {n : Nat}
    {v : BitVec (8 * n)} (post : StorePost u r ee n v fin) :
    ∃ alt ∈ r.alts, ∃ pa a g p, alt.outcome = .ok pa a g p ∧ fin.regs = u.regs ∧
      Wrote u fin (span pa n fun j => v.extractLsb' (8 * j) 8) (descOf alt) := by
  obtain ⟨alt, mem, pa, a, g, p, ok, regs, inside, outside⟩ := IsaWitness.ModelIface.Step.Export.CardAbort.storePost_physFrame post
  refine ⟨alt, mem, pa, a, g, p, ok, regs, fun q b hq => ?_, fun q hq nd => ?_⟩
  · unfold span at hq
    split at hq
    · cases hq
      have e : pa + (q - pa) = q := by omega
      have r := inside (q - pa) (by omega)
      rw [e] at r
      exact r
    · cases hq
  · unfold span at hq
    split at hq
    · cases hq
    · exact outside q ‹_› fun lu eq range => nd ⟨lu, eq, range⟩

/-- A data abort writes no data byte. -/
theorem Wrote.of_abort {u t : State} {c : Cfg} {acc : ArmFull.AccessDescriptor} {al : Bool}
    {va : BitVec 64} (proj : AbortUserProjection u c acc al va t) :
    ∃ alt ∈ (translate c (memOf u) (accessOf acc al) va).alts,
      Wrote u t (fun _ => none) (descOf alt) := by
  obtain ⟨el, alt, _, mem, _, _, _, _, _, _, _, _, _, _, _, _, _, frame⟩ :=
    IsaWitness.ModelIface.Step.Export.CardAbort.abortUserProjection_iff.mp proj
  refine ⟨alt, mem, fun _ _ h => ?_, fun q _ nd => ?_⟩
  · cases h
  · exact frame q fun lu eq range => nd ⟨lu, eq, range⟩

variable {s m t : State} {w w' : Nat → Option (BitVec 8)} {desc desc' : Nat → Prop}

/-- Memory equal before the first store and after the last one. -/
theorem Wrote.between {s' t' : State} (h : Wrote s t w desc) (pre : s.mem = s'.mem)
    (post : t'.mem = t.mem) : Wrote s' t' w desc :=
  ⟨fun q b hq => by rw [post]; exact h.inside q b hq,
    fun q hq nd => by rw [post, ← pre]; exact h.outside q hq nd⟩

/-- Two successive shapes; the later one's descriptor bytes miss the earlier data bytes. -/
theorem Wrote.trans (a : Wrote s m w desc) (b : Wrote m t w' desc')
    (sep : ∀ q c, w q = some c → ¬ desc' q) :
    Wrote s t (fun q => (w' q).or (w q)) (fun q => desc q ∨ desc' q) := by
  refine ⟨fun q c hq => ?_, fun q hq nd => ?_⟩
  · cases e : w' q with
    | some d =>
      rw [e] at hq
      cases hq
      exact b.inside q _ e
    | none =>
      rw [e] at hq
      rw [b.outside q e (sep q c hq)]
      exact a.inside q c hq
  · cases e : w' q with
    | some d => rw [e] at hq; cases hq
    | none =>
      rw [e] at hq
      rw [b.outside q e fun x => nd (.inr x)]
      exact a.outside q hq fun x => nd (.inl x)

variable {P : VA → Prop} {k l : LinuxK} {p : RunStep}

/-- A changed byte that some address translates to is one of the stored bytes. -/
theorem Wrote.changed (h : Wrote s t w desc)
    (clean : ∀ (x : VA) a, translated s x a → ¬ desc a)
    {x : VA} {a : Nat} (tr : translated s x a) (diff : s.mem.get? a ≠ t.mem.get? a) :
    ∃ b, w a = some b := by
  cases e : w a with
  | some b => exact ⟨b, rfl⟩
  | none => exact (diff (h.outside a e (clean x a tr)).symm).elim

/-- The local memory obligations of an attempt with this physical shape. -/
theorem Wrote.effect (h : Wrote s t w desc) (access : Access P l s) (frame : ReadFrame s t)
    (clean : ∀ (x : VA) a, translated s x a → ¬ desc a)
    (target : ∀ q b, w q = some b →
      ∃ v, TagClosed P v ∧ IsaWitness.Std.Leak.el0WritePA? s v = some q)
    (ref : ∀ v q b, w q = some b → TagClosed P v → translated s v q →
      content k p.post v = some b)
    (visible : ∀ v a, TagClosed P v → el0ReadPA? s v = some a → s.mem.get? a ≠ t.mem.get? a →
      content l t v = t.mem.get? a)
    (high : ∀ v : VA, TagClosed P v → v.getLsbD 55 = true → userMem s v = userMem t v) :
    Effect P k p l s t where
  access := access
  frame := frame
  writes := by
    intro x a _ tr diff
    obtain ⟨b, hb⟩ := h.changed clean tr diff
    exact target a b hb
  value := by
    intro v a hv tr diff
    obtain ⟨b, hb⟩ := h.changed clean tr diff
    rw [h.inside a b hb]
    exact (ref v a b hb hv tr).symm
  visible := visible
  high := high

/-- An attempt that wrote no data byte. -/
theorem Wrote.idle (h : Wrote s t (fun _ => none) desc) (access : Access P l s)
    (frame : ReadFrame s t) (clean : ∀ (x : VA) a, translated s x a → ¬ desc a)
    (high : ∀ v : VA, TagClosed P v → v.getLsbD 55 = true → userMem s v = userMem t v) :
    Effect P k p l s t :=
  noDataWrite access frame high fun x a tr => (h.outside a rfl (clean x a tr)).symm

end CertiFFI.Card.Interrupt
end
