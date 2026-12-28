/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.SharedWindows

/-! Access facts at the current entry. The byte view changes after a store. -/
open IsaWitness.Release.Export.SvebM1b (pair16)
open IsaWitness.Release.Export.KitMem (InFoot Untagged)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.Standalone
open CertiFFI.Card.Walk CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Interrupt
open CertiFFI.Card.Rules.Release.Export KitMem SvebM1b
open CertiFFI.Programs.Signer.Function.CTKernel FE
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open OSWitness.Machine OpStep Region
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 40000
attribute [local instance] Load.signed

structure Mapped (P : VA → Prop) (s : State) : Prop where
  normal : ∀ q, P q → IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) q
  low : ∀ q, P q → Untagged q
  present : ∀ q, P q → (el0ReadByte? (seeReset s) q).isSome

variable {P : VA → Prop} {E : Env} {s t : State} {p q : VA} {a b n m : Nat}

theorem mapped {lr : VA} (e : Shared.FunctionEntry lr) (i : Fin 2) :
    Mapped Shared.FunctionEntry.scope (e.start i) := by
  constructor
  · intro q h
    apply (e.front i).normal
    apply (Shared.x i).normal
    rcases h with ⟨j,hj,hq⟩|ro
    · exact .inr (.inl ⟨j,by omega,hq⟩)
    exact .inl ro
  · intro q h
    have data : ctDataScope Shared.layout Shared.args q := by
      rcases h with ⟨j,hj,hq⟩|ro
      · exact .inr (.inl ⟨j,by omega,hq⟩)
      exact .inl ro
    have := (Shared.system i).disjoint.low_half q (.inr data)
    unfold Untagged
    omega
  intro q h
  rw [IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset]
  exact e.present i h

theorem Mapped.pair (h : Mapped P s) (span : SpanAt P p 16 a) :
    ∃ lo hi, ReadOK s (el0ReadByte? (seeReset s)) p 16 (pair16 lo hi) := by
  obtain ⟨lo,hi,eq⟩ := CT0Decode.pairBytes (f := fun j =>
    el0ReadByte? (seeReset s) (p + BitVec.ofNat 64 j))
    (fun j hj => h.present _ (span.covers j hj))
  exact ⟨lo,hi,eq,fun j hj => h.normal _ (span.covers j hj),span.low⟩

def Filled (P : VA → Prop) (V : CertiFFI.Card.Walk.Bytes) :=
  ∀ q, P q → (V q).isSome

theorem Filled.patchAt {V : CertiFFI.Card.Walk.Bytes} {f : Nat → BitVec 8} (h : Filled P V) :
    Filled P (patch V p n f) := by
  intro q hq
  unfold patch
  split
  · rfl
  exact h q hq

theorem Mapped.atSnapshot {snap : StateSnap} (h : Mapped P s) (hs : atSnap s snap t)
    (fill : Filled P snap.V) : Mapped P t := by
  refine ⟨fun q hq => hs.1.normal (h.normal q hq),h.low,?_⟩
  intro q hq
  rw [hs.2.2.2.2 _ (h.low q hq)]
  exact fill q hq

theorem Mapped.jump {imm : BitVec 26} (h : Mapped P s)
    (bp : BlPost s t imm) (run : Run E 1 s t) : Mapped P t := by
  refine ⟨fun q hq => run.walk.normal (h.normal q hq),h.low,?_⟩
  intro q hq
  rw [IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset,bp.frame]
  exact h.present _ hq

theorem slices (h : ByteBudget E s p n) (off : Nat) (fit : off + m ≤ n) :
    ∀ j k, j + k ≤ m → WriteNormalOK E s (p + BitVec.ofNat 64 off + BitVec.ofNat 64 j) k := by
  intro j k sub
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact h.write _ _ (by omega)

theorem carryWrite (h : WriteNormalOK E s p n)
    (w : Walks (seeReset s) (seeReset t)) : WriteNormalOK E t p n :=
  ⟨⟨h.access.carry w,h.inW⟩,fun j hj => w.normal (h.normal j hj)⟩

theorem arg {imm : BitVec 26} (bp : BlPost s t imm) (i : Nat)
    (hi : i < 30) (h : s.regs.gpr[i] = p) : t.regs.gpr[i] = p := by
  rw [bp.gpr,Vector.getElem_set_ne (by omega),h] <;> omega

theorem link {imm : BitVec 26} (bp : BlPost s t imm) (pc : s.regs._PC = p) :
    t.regs.gpr[30] = p + 4#64 := by rw [bp.gpr,Vector.getElem_set_self,pc]

def Apart (p : VA) (n : Nat) (q : VA) (m : Nat) :=
  p.toNat + n ≤ q.toNat ∨ q.toNat + m ≤ p.toNat

theorem Apart.prefix (h : Apart p n q m) {k : Nat} (fit : k ≤ n) : Apart p k q m := by
  unfold Apart at *
  omega

theorem Apart.slot (h : SpanAt P p n a) (off : Nat) (fit : off + m ≤ n) (size : b ≤ off) :
    Apart p b (p + BitVec.ofNat 64 off) m := by
  left
  have := h.low
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem Apart.excludes (h : Apart p n q m) (l : SpanAt P p n a) (r : SpanAt P q m b) :
    ∀ j < m, ¬ InFoot p n (q + BitVec.ofNat 64 j) := by
  intro j hj
  rintro ⟨i,hi,eq⟩
  have := l.low
  have := r.low
  have low (x : VA) (k : Nat) (fit : x.toNat + k < 2^55) :
      (x + BitVec.ofNat 64 k).toNat = x.toNat + k := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have lp := low p i (by omega)
  have lq := low q j (by omega)
  have := FE.tagEq_low_toNat (a := q + BitVec.ofNat 64 j)
    (b := p + BitVec.ofNat 64 i) (by omega) (by omega) eq
  unfold Apart at h
  omega

end CertiFFI.Programs.Signer.Function.Card.CTKernel.Standalone
end
