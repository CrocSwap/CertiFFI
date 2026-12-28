/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtRfc6979NextBlocks
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Edges

/-! Pure cursor updates at the generated copy sites. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Copy.CtRfc6979Next
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card Walk.OpStep Walk.WordResult
open Gen.CtRfc6979NextBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
set_option autoImplicit false
set_option maxRecDepth 8192

variable (E : Env) (s₀ : State) (base : BitVec 64) (g : Vector (BitVec 64) 31)
  (sp : BitVec 64) (fl : Option (BitVec 4)) (V : Walk.Bytes) (d : BitVec 8)

section
attribute [local simp] block2_out b2_g_13 b2_g_14 b2_g_15 b2_V_15

theorem payload2 :
    let t := block2_out base g sp fl V d
    Payload E s₀ V g[10] g[8] g[9] d (Block2Ok E s₀ base g sp fl V d)
      t.V t.g[10] t.g[8] t.g[9] (b2_fl_13 base g sp fl V d) := by
  constructor
  · intro rd wr
    constructor <;> simp (disch := decide) [baseOf, read64] <;> assumption
  · simp (disch := decide) [baseOf, read64, storeByte]
    exact congrArg (put V g[8]) (lowByte_load d)
  · simp (disch := decide) [baseOf, read64] <;> rfl
  · simp (disch := decide) [baseOf, read64] <;> rfl
  · intro k count
    have h := IsaWitness.Release.Export.Walk.Counter.countdown ⟨0,9,9,1,0⟩
      (snapRegs (pcAt base 12) g sp 0#4) k (by decide) rfl count
    constructor
    · simp
      exact h.1
    · unfold condHolds
      exact IsaWitness.Release.Export.Walk.Counter.branch_ne _ k h.2

theorem keep2 (r : Fin 31) (p : r.val ≠ 10) (q : r.val ≠ 8) (c : r.val ≠ 9)
    (tmp : r.val ≠ 11) :
    (block2_out base g sp fl V d).g[r.val] = g[r.val] := by
  simp (disch := omega)

theorem edges2 (good : E.Safe) (det : CodeDet E.code) (code : CodeAt E base)
    (low : (pcAt base 12).toNat < 2 ^ 55) (init : StateSnap)
    {n : Nat} (b : Bytes n) (positive : 0 < n)
    (a : Access E s₀ init.g[10] init.g[8] n) :
    Edges E s₀ (pcAt base 12) (pcAt base 16) ⟨10,8,9,11⟩ init b := by
  refine edges positive a
    (fun t => block2_out base t.g t.sp t.fl t.V)
    (fun t => b2_fl_13 base t.g t.sp t.fl t.V)
    (fun t => Block2Ok E s₀ base t.g t.sp t.fl t.V)
    (fun t => payload2 E s₀ base t.g t.sp t.fl t.V)
    (fun _ _ => rfl) (fun t => keep2 base t.g t.sp t.fl t.V) ?_ ?_
  · intro t x ok flag
    refine block2_taken E good det s₀ base _ _ _ _ x code ok ?_ flag
    unfold pcAt
    rw [bcond_taken_eq _ _ _ 12 _ (by decide +kernel)]
    exact low
  · intro t x ok flag
    refine block2_fall E good det s₀ base _ _ _ _ x code ok ?_ flag
    unfold pcAt
    rw [bcond_taken_eq _ _ _ 12 _ (by decide +kernel)]
    exact low

end

section
attribute [local simp] block7_out b7_g_35 b7_g_36 b7_g_37 b7_V_37

theorem payload7 :
    let t := block7_out base g sp fl V d
    Payload E s₀ V g[8] g[20] g[21] d (Block7Ok E s₀ base g sp fl V d)
      t.V t.g[8] t.g[20] t.g[21] (b7_fl_35 base g sp fl V d) := by
  constructor
  · intro rd wr
    constructor <;> simp (disch := decide) [baseOf, read64] <;> assumption
  · simp (disch := decide) [baseOf, read64, storeByte]
    exact congrArg (put V g[20]) (lowByte_load d)
  · simp (disch := decide) [baseOf, read64] <;> rfl
  · simp (disch := decide) [baseOf, read64] <;> rfl
  · intro k count
    have h := IsaWitness.Release.Export.Walk.Counter.countdown ⟨0,21,21,1,0⟩
      (snapRegs (pcAt base 34) g sp 0#4) k (by decide) rfl count
    constructor
    · simp
      exact h.1
    · unfold condHolds
      exact IsaWitness.Release.Export.Walk.Counter.branch_ne _ k h.2

theorem keep7 (r : Fin 31) (p : r.val ≠ 8) (q : r.val ≠ 20) (c : r.val ≠ 21)
    (tmp : r.val ≠ 9) :
    (block7_out base g sp fl V d).g[r.val] = g[r.val] := by
  simp (disch := omega)

theorem edges7 (good : E.Safe) (det : CodeDet E.code) (code : CodeAt E base)
    (low : (pcAt base 34).toNat < 2 ^ 55) (init : StateSnap)
    {n : Nat} (b : Bytes n) (positive : 0 < n)
    (a : Access E s₀ init.g[8] init.g[20] n) :
    Edges E s₀ (pcAt base 34) (pcAt base 38) ⟨8,20,21,9⟩ init b := by
  refine edges positive a
    (fun t => block7_out base t.g t.sp t.fl t.V)
    (fun t => b7_fl_35 base t.g t.sp t.fl t.V)
    (fun t => Block7Ok E s₀ base t.g t.sp t.fl t.V)
    (fun t => payload7 E s₀ base t.g t.sp t.fl t.V)
    (fun _ _ => rfl) (fun t => keep7 base t.g t.sp t.fl t.V) ?_ ?_
  · intro t x ok flag
    refine block7_taken E good det s₀ base _ _ _ _ x code ok ?_ flag
    unfold pcAt
    rw [bcond_taken_eq _ _ _ 34 _ (by decide +kernel)]
    exact low
  · intro t x ok flag
    refine block7_fall E good det s₀ base _ _ _ _ x code ok ?_ flag
    unfold pcAt
    rw [bcond_taken_eq _ _ _ 34 _ (by decide +kernel)]
    exact low

end

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Copy.CtRfc6979Next
end
