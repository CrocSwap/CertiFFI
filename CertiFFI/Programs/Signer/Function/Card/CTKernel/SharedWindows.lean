/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.SharedFunctionEntry
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.SharedReadPair
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Entry
public import CertiFFI.Card.Entry.AccessSpan

/-! Concrete windows for a placed standalone call. An offset of 4096 is
the first public spill byte. Only the lower bytes supply private windows. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared.FunctionEntry
open CertiFFI.Card.Walk CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Interrupt
open CertiFFI.Programs.Signer.Function.CTKernel FE
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open OSWitness.Machine
open CertiFFI.Card.Rules.Release.Export
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 40000
attribute [local instance] Load.signed

def slot (off : Nat) := args.sp0 - 4128#64 + BitVec.ofNat 64 off

theorem covered (off n : Nat) (fit : off+n ≤ 4096) :
    ∀ j < n, scope (slot off + BitVec.ofNat 64 j) := by
  intro j hj
  refine .inl ⟨off+j,by omega,?_⟩
  unfold slot
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  rfl

variable {ret : VA} (e : FunctionEntry ret) (i : Fin 2)

theorem grant (k n : Nat) (fit : 16*k+n ≤ 4096) :
    ByteBudget env (e.start i) (slot (16*k)) n :=
  (e.stack i).slice k n (by omega)

include e i in
theorem span (off n a : Nat) (fit : off+n ≤ 4096) (baseAl : a ∣ 16) (offAl : a ∣ off) :
    SpanAt scope (slot off) n a := by
  have b := e.grant i 0 4096 (by decide)
  have cover := b.scopeSpan (covered 0 4096 (by decide))
  exact cover.subspan off fit (by simp [slot]) baseAl offAl

theorem present {q : VA} (h : scope q) : (el0ReadByte? (e.start i) q).isSome := by
  have data : ctDataScope layout args q := by
    rcases h with ⟨j,hj,hq⟩|ro
    · exact .inr (.inl ⟨j,by omega,hq⟩)
    exact .inl ro
  have rd := (resident i).read q (.inr data)
  rw [← IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset]
  have eq := (redirectFrame e.pc e.gpr e.sp (state i)).cfg q
  change cfgAt (seeReset (e.start i)) q = cfgAt (seeReset (state i)) q at eq
  have mem : (seeReset (e.start i)).mem = (seeReset (state i)).mem := rfl
  unfold el0ReadByte? memOf
  rw [eq,mem,reset]
  exact rd

theorem word (off : Nat) (fit : off+8 ≤ 4096) :
    ∃ v, Word64At (e.start i) (slot off) v := by
  let f (j : Nat) := if j < 8 then el0ReadByte? (e.start i) (slot off + BitVec.ofNat 64 j) else some 0
  have all : ∀ j < 16, (f j).isSome := by
    intro j hj
    unfold f
    split
    · exact e.present i (covered off 8 fit j (by omega))
    rfl
  obtain ⟨a,b,hb⟩ := CT0Decode.pairBytes all
  refine ⟨a,?_⟩
  intro j hj
  have eq := hb j (by omega)
  change f j = some ((b ++ a).extractLsb' (8*j) 8) at eq
  unfold f at eq
  rw [ite_eq_left hj,BitVec.extractLsb'_append_eq_of_add_le (by omega)] at eq
  exact eq

theorem fieldValue (off : Nat) (fit : off+32 ≤ 4096) :
    ∃ a, FeMemAt (e.start i) (slot off) a := by
  obtain ⟨a,ha⟩ := e.word i off (by omega)
  obtain ⟨b,hb⟩ := e.word i (off+8) (by omega)
  obtain ⟨c,hc⟩ := e.word i (off+16) (by omega)
  obtain ⟨d,hd⟩ := e.word i (off+24) (by omega)
  simp only [slot,BitVec.ofNat_add,← BitVec.add_assoc] at hb hc hd
  exact ⟨⟨a,b,c,d⟩,ha,hb,hc,hd⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared.FunctionEntry
end
