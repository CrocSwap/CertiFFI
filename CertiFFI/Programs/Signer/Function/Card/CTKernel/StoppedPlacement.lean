/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.RecordedAgreement
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.WindowFacts

/-! The functional walk uses the caller continuation as its stopping
address. Its own code and every internal branch target remain placed. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.Standalone
open CertiFFI.Card.Walk CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Walk.Region
open CertiFFI.Card.Entry CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open Shared.FunctionEntry CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 40000
attribute [local instance] Load.signed

theorem safe : env.Safe := imageEnv_safe (Shared.system 0).disjoint
theorem det : OpStep.CodeDet env.code := imageEnv_det (Shared.system 0).disjoint

theorem stoppedBl {E : Env} {pc target lr : VA} {w : BitVec 32} {imm : BitVec 26}
    (h : BlSite E pc target w imm) (src : pc ≠ lr) (dst : target ≠ lr) :
    BlSite (stopAt E lr) pc target w imm := by
  obtain ⟨tw,word⟩ := h.targetMem
  exact ⟨⟨h.mem,src⟩,⟨tw,word,dst⟩,h.cont,h.cf,h.enc,h.nr,h.low,h.tgt⟩

theorem outsideText (text lr : VA) (len : Nat) (low : text.toNat + 4*len ≤ 2^55)
    (apart : lr.toNat < text.toNat ∨ text.toNat + 4*len ≤ lr.toNat) :
    ∀ i < len, text + BitVec.ofNat 64 (4 * i) ≠ lr := by
  intro i hi eq
  have e := congrArg BitVec.toNat eq
  rw [BitVec.toNat_add,BitVec.toNat_ofNat] at e
  omega

theorem Apart.flip {p q : VA} {n m : Nat} (h : Apart p n q m) : Apart q m p n :=
  Or.symm h

theorem Apart.suffix {p q : VA} {n m a off size : Nat} {P : VA → Prop}
    (h : Apart p n q m) (span : SpanAt P p n a) (fit : off + size ≤ n) :
    Apart (p + BitVec.ofNat 64 off) size q m := by
  have low := span.low
  unfold Apart at *
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

/- Stopping changes code lookup and the distinguished return PC. Every
permission indexed by the write predicate remains valid in both directions. -/
open CertiFFI.Programs.Signer.Function.CTKernel FE
variable {E : Env} {lr p : VA} {s t : State}

theorem stackStop {n : Nat} :
    StackBudget (stopAt E lr) s p n ↔ StackBudget E s p n := by
  constructor <;> intro h <;>
    exact ⟨h.alignBot,h.alignBits,h.normal,h.w16,h.low,h.inW⟩

theorem writeStop : FeWriteAccess (stopAt E lr) s p ↔ FeWriteAccess E s p := by
  constructor <;> intro h <;> exact ⟨h.w16,h.align,h.low,h.inW⟩

theorem outStop : SqrNOutAccess (stopAt E lr) s p ↔ SqrNOutAccess E s p :=
  ⟨fun h => ⟨h.r,writeStop.mp h.w⟩, fun h => ⟨h.r,writeStop.mpr h.w⟩⟩

theorem normStop : NormBase (stopAt E lr) p s t ↔ NormBase E p s t := by
  constructor <;> intro h <;> cases h <;> constructor <;>
    first | assumption | apply writeStop.mp; assumption | apply writeStop.mpr; assumption

open IsaWitness.Std.Translate IsaWitness.Std.UserView
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

/-- Decode the current memory, including any writes made by the caller. -/
theorem Mapped.word {P : VA → Prop} (h : Mapped P s)
    (span : SpanAt P p 8 8) : ∃ value, Word64At s p value := by
  let f (j : Nat) := if j < 8 then el0ReadByte? (seeReset s) (p + BitVec.ofNat 64 j) else some 0
  have all : ∀ j < 16, (f j).isSome := by
    intro j hj
    unfold f
    split
    · exact h.present _ (span.covers j (by omega))
    rfl
  obtain ⟨lo,hi,eq⟩ := CT0Decode.pairBytes all
  refine ⟨lo,?_⟩
  intro j hj
  have part := eq j (by omega)
  change f j = some ((hi ++ lo).extractLsb' (8 * j) 8) at part
  unfold f at part
  rw [ite_eq_left hj,BitVec.extractLsb'_append_eq_of_add_le (by omega)] at part
  rw [IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset] at part
  exact part

theorem Mapped.value {P : VA → Prop} (h : Mapped P s) (span : SpanAt P p 32 8) :
    ∃ a, FeMemAt s p a := by
  obtain ⟨a,ha⟩ := h.word (p := p) (span.subspan 0 (by decide) (by simp) (by decide) (by decide))
  obtain ⟨b,hb⟩ := h.word (span.subspan 8 (by decide) rfl (by decide) (by decide))
  obtain ⟨c,hc⟩ := h.word (span.subspan 16 (by decide) rfl (by decide) (by decide))
  obtain ⟨d,hd⟩ := h.word (span.subspan 24 (by decide) rfl (by decide) (by decide))
  exact ⟨⟨a,b,c,d⟩,ha,hb,hc,hd⟩

theorem Mapped.read {P : VA → Prop} (h : Mapped P s) (span : SpanAt P p 32 8) :
    FeReadAccess s p :=
  ⟨fun j hj => h.normal _ (span.covers j hj), beq_iff_eq.mpr span.aligned, span.low⟩

theorem fieldWrite {P : VA → Prop} (span : SpanAt P p 32 8)
    (write : ∀ off n, off + n ≤ 32 → OpStep.WriteNormalOK E s (p + BitVec.ofNat 64 off) n) :
    FeWriteAccess E s p := by
  have full := write 0 32 (by decide)
  simp at full
  exact ⟨fun k hk => (write (16*k) 16 (by omega)).access,beq_iff_eq.mpr span.aligned,
    span.low,full.inW⟩

/-- The entry alias rule agrees with the four-limb functional contracts. -/
theorem fieldAlias {q : VA} (h : p = q ∨ Apart p 32 q 32) :
    p = q ∨ Disjoint32 p q := h

/-- A writable field supports both pair stores and individual limb stores. -/
theorem fieldWrite8 {P : VA → Prop} (span : SpanAt P p 32 8)
    (write : ∀ off n, off + n ≤ 32 → OpStep.WriteNormalOK E s (p + BitVec.ofNat 64 off) n) :
    FeWrite8Access E s p :=
  ⟨fieldWrite span write, fun k hk => (write (8*k) 8 (by omega)).access⟩

theorem write8Stop : FeWrite8Access (stopAt E lr) s p ↔ FeWrite8Access E s p :=
  ⟨fun h => ⟨writeStop.mp h.toFeWriteAccess,h.w8⟩,
   fun h => ⟨writeStop.mpr h.toFeWriteAccess,h.w8⟩⟩

theorem cmovStop {q : VA} : CmovBase (stopAt E lr) p q s t ↔ CmovBase E p q s t := by
  constructor <;> intro h <;> cases h <;> constructor <;>
    first | assumption | apply write8Stop.mp; assumption | apply write8Stop.mpr; assumption

open CertiFFI.Math.Limbs4

theorem subEntryStop {x y sp : VA} {a b : Limbs4} :
    SubEntry (stopAt E lr) p x y sp a b s t ↔ SubEntry E p x y sp a b s t := by
  constructor <;> intro h <;> cases h <;> constructor <;>
    first | assumption | apply writeStop.mp; assumption | apply writeStop.mpr; assumption
          | apply stackStop.mp; assumption | apply stackStop.mpr; assumption

theorem subExitStop {sp : VA} {a b : Limbs4} :
    SubExit (stopAt E lr) p sp a b s t ↔ SubExit E p sp a b s t := by
  constructor <;> intro h <;> cases h <;> constructor <;>
    first | assumption | apply writeStop.mp; assumption | apply writeStop.mpr; assumption
          | apply stackStop.mp; assumption | apply stackStop.mpr; assumption

theorem stack64Stop : Stack64Access (stopAt E lr) s p ↔ Stack64Access E s p :=
  ⟨fun h => ⟨stackStop.mp h.budget,h.store8_48⟩,
   fun h => ⟨stackStop.mpr h.budget,h.store8_48⟩⟩

theorem toBytesOutStop : ToBytesOutAccess (stopAt E lr) s p ↔ ToBytesOutAccess E s p :=
  ⟨fun h => ⟨h.r,writeStop.mp h.w⟩, fun h => ⟨h.r,writeStop.mpr h.w⟩⟩

theorem invAccessStop {x sp : VA} :
    InvAccess (stopAt E lr) s p x sp ↔ InvAccess E s p x sp :=
  ⟨fun h => ⟨stackStop.mp h.budget,h.aRead,h.rRead,writeStop.mp h.rWrite⟩,
   fun h => ⟨stackStop.mpr h.budget,h.aRead,h.rRead,writeStop.mpr h.rWrite⟩⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.Standalone
end
