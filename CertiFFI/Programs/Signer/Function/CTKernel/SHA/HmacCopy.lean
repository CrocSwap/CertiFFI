/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtHmacSha256Blocks
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Edges

/-! Pure cursor updates at the generated copy sites. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Copy.CtHmacSha256
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card Walk.OpStep Walk.WordResult
open Gen.CtHmacSha256Blocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
set_option autoImplicit false
set_option maxRecDepth 8192

variable (E : Env) (s₀ : State) (base : BitVec 64) (g : Vector (BitVec 64) 31)
  (sp : BitVec 64) (fl : Option (BitVec 4)) (V : Walk.Bytes) (d : BitVec 8)

section
attribute [local simp] block11_out b11_g_72 b11_g_73 b11_g_74 b11_V_74

theorem payload11 :
    let t := block11_out base g sp fl V d
    Payload E s₀ V g[9] g[8] g[10] d (Block11Ok E s₀ base g sp fl V d)
      t.V t.g[9] t.g[8] t.g[10] (b11_fl_72 base g sp fl V d) := by
  constructor
  · intro rd wr
    constructor <;> simp (disch := decide) [baseOf, read64] <;> assumption
  · simp (disch := decide) [baseOf, read64, storeByte]
    exact congrArg (put V g[8]) (lowByte_load d)
  · simp (disch := decide) [baseOf, read64] <;> rfl
  · simp (disch := decide) [baseOf, read64] <;> rfl
  · intro k count
    have h := IsaWitness.Release.Export.Walk.Counter.countdown ⟨0,10,10,1,0⟩
      (snapRegs (pcAt base 71) g sp 0#4) k (by decide) rfl count
    constructor
    · simp
      exact h.1
    · unfold condHolds
      exact IsaWitness.Release.Export.Walk.Counter.branch_ne _ k h.2

theorem keep11 (r : Fin 31) (p : r.val ≠ 9) (q : r.val ≠ 8) (c : r.val ≠ 10)
    (tmp : r.val ≠ 11) :
    (block11_out base g sp fl V d).g[r.val] = g[r.val] := by
  simp (disch := omega)

theorem edges11 (good : E.Safe) (det : CodeDet E.code) (code : CodeAt E base)
    (low : (pcAt base 71).toNat < 2 ^ 55) (init : StateSnap)
    {n : Nat} (b : Bytes n) (positive : 0 < n)
    (a : Access E s₀ init.g[9] init.g[8] n) :
    Edges E s₀ (pcAt base 71) (pcAt base 75) ⟨9,8,10,11⟩ init b := by
  refine edges positive a
    (fun t => block11_out base t.g t.sp t.fl t.V)
    (fun t => b11_fl_72 base t.g t.sp t.fl t.V)
    (fun t => Block11Ok E s₀ base t.g t.sp t.fl t.V)
    (fun t => payload11 E s₀ base t.g t.sp t.fl t.V)
    (fun _ _ => rfl) (fun t => keep11 base t.g t.sp t.fl t.V) ?_ ?_
  · intro t x ok flag
    refine block11_taken E good det s₀ base _ _ _ _ x code ok ?_ flag
    unfold pcAt
    rw [bcond_taken_eq _ _ _ 71 _ (by decide +kernel)]
    exact low
  · intro t x ok flag
    refine block11_fall E good det s₀ base _ _ _ _ x code ok ?_ flag
    unfold pcAt
    rw [bcond_taken_eq _ _ _ 71 _ (by decide +kernel)]
    exact low

end

section
attribute [local simp] block21_out b21_g_167 b21_g_168 b21_g_169 b21_V_169

theorem payload21 :
    let t := block21_out base g sp fl V d
    Payload E s₀ V g[10] g[9] g[11] d (Block21Ok E s₀ base g sp fl V d)
      t.V t.g[10] t.g[9] t.g[11] (b21_fl_167 base g sp fl V d) := by
  constructor
  · intro rd wr
    constructor <;> simp (disch := decide) [baseOf, read64] <;> assumption
  · simp (disch := decide) [baseOf, read64, storeByte]
    exact congrArg (put V g[9]) (lowByte_load d)
  · simp (disch := decide) [baseOf, read64] <;> rfl
  · simp (disch := decide) [baseOf, read64] <;> rfl
  · intro k count
    have h := IsaWitness.Release.Export.Walk.Counter.countdown ⟨0,11,11,1,0⟩
      (snapRegs (pcAt base 166) g sp 0#4) k (by decide) rfl count
    constructor
    · simp
      exact h.1
    · unfold condHolds
      exact IsaWitness.Release.Export.Walk.Counter.branch_ne _ k h.2

theorem keep21 (r : Fin 31) (p : r.val ≠ 10) (q : r.val ≠ 9) (c : r.val ≠ 11)
    (tmp : r.val ≠ 12) :
    (block21_out base g sp fl V d).g[r.val] = g[r.val] := by
  simp (disch := omega)

theorem edges21 (good : E.Safe) (det : CodeDet E.code) (code : CodeAt E base)
    (low : (pcAt base 166).toNat < 2 ^ 55) (init : StateSnap)
    {n : Nat} (b : Bytes n) (positive : 0 < n)
    (a : Access E s₀ init.g[10] init.g[9] n) :
    Edges E s₀ (pcAt base 166) (pcAt base 170) ⟨10,9,11,12⟩ init b := by
  refine edges positive a
    (fun t => block21_out base t.g t.sp t.fl t.V)
    (fun t => b21_fl_167 base t.g t.sp t.fl t.V)
    (fun t => Block21Ok E s₀ base t.g t.sp t.fl t.V)
    (fun t => payload21 E s₀ base t.g t.sp t.fl t.V)
    (fun _ _ => rfl) (fun t => keep21 base t.g t.sp t.fl t.V) ?_ ?_
  · intro t x ok flag
    refine block21_taken E good det s₀ base _ _ _ _ x code ok ?_ flag
    unfold pcAt
    rw [bcond_taken_eq _ _ _ 166 _ (by decide +kernel)]
    exact low
  · intro t x ok flag
    refine block21_fall E good det s₀ base _ _ _ _ x code ok ?_ flag
    unfold pcAt
    rw [bcond_taken_eq _ _ _ 166 _ (by decide +kernel)]
    exact low

end

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Copy.CtHmacSha256
end
