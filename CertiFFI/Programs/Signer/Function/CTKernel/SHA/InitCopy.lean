/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtRfc6979InitBlocks
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Edges

/-! Pure cursor updates at the generated copy sites. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Copy.CtRfc6979Init
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card Walk.OpStep Walk.WordResult
open Gen.CtRfc6979InitBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
set_option autoImplicit false
set_option maxRecDepth 8192

variable (E : Env) (s₀ : State) (base : BitVec 64) (g : Vector (BitVec 64) 31)
  (sp : BitVec 64) (fl : Option (BitVec 4)) (V : Walk.Bytes) (d : BitVec 8)

section
attribute [local simp] block3_out b3_g_20 b3_g_21 b3_g_22 b3_V_22

theorem payload3 :
    let t := block3_out base g sp fl V d
    Payload E s₀ V g[22] g[8] g[9] d (Block3Ok E s₀ base g sp fl V d)
      t.V t.g[22] t.g[8] t.g[9] (b3_fl_20 base g sp fl V d) := by
  constructor
  · intro rd wr
    constructor <;> simp (disch := decide) [baseOf, read64] <;> assumption
  · simp (disch := decide) [baseOf, read64, storeByte]
    exact congrArg (put V g[8]) (lowByte_load d)
  · simp (disch := decide) [baseOf, read64] <;> rfl
  · simp (disch := decide) [baseOf, read64] <;> rfl
  · intro k count
    have h := IsaWitness.Release.Export.Walk.Counter.countdown ⟨0,9,9,1,0⟩
      (snapRegs (pcAt base 19) g sp 0#4) k (by decide) rfl count
    constructor
    · simp
      exact h.1
    · unfold condHolds
      exact IsaWitness.Release.Export.Walk.Counter.branch_ne _ k h.2

theorem keep3 (r : Fin 31) (p : r.val ≠ 22) (q : r.val ≠ 8) (c : r.val ≠ 9)
    (tmp : r.val ≠ 10) :
    (block3_out base g sp fl V d).g[r.val] = g[r.val] := by
  simp (disch := omega)

theorem edges3 (good : E.Safe) (det : CodeDet E.code) (code : CodeAt E base)
    (low : (pcAt base 19).toNat < 2 ^ 55) (init : StateSnap)
    {n : Nat} (b : Bytes n) (positive : 0 < n)
    (a : Access E s₀ init.g[22] init.g[8] n) :
    Edges E s₀ (pcAt base 19) (pcAt base 23) ⟨22,8,9,10⟩ init b := by
  refine edges positive a
    (fun t => block3_out base t.g t.sp t.fl t.V)
    (fun t => b3_fl_20 base t.g t.sp t.fl t.V)
    (fun t => Block3Ok E s₀ base t.g t.sp t.fl t.V)
    (fun t => payload3 E s₀ base t.g t.sp t.fl t.V)
    (fun _ _ => rfl) (fun t => keep3 base t.g t.sp t.fl t.V) ?_ ?_
  · intro t x ok flag
    refine block3_taken E good det s₀ base _ _ _ _ x code ok ?_ flag
    unfold pcAt
    rw [bcond_taken_eq _ _ _ 19 _ (by decide +kernel)]
    exact low
  · intro t x ok flag
    refine block3_fall E good det s₀ base _ _ _ _ x code ok ?_ flag
    unfold pcAt
    rw [bcond_taken_eq _ _ _ 19 _ (by decide +kernel)]
    exact low

end

section
attribute [local simp] block6_out b6_g_28 b6_g_29 b6_g_30 b6_V_30

theorem payload6 :
    let t := block6_out base g sp fl V d
    Payload E s₀ V g[21] g[8] g[9] d (Block6Ok E s₀ base g sp fl V d)
      t.V t.g[21] t.g[8] t.g[9] (b6_fl_28 base g sp fl V d) := by
  constructor
  · intro rd wr
    constructor <;> simp (disch := decide) [baseOf, read64] <;> assumption
  · simp (disch := decide) [baseOf, read64, storeByte]
    exact congrArg (put V g[8]) (lowByte_load d)
  · simp (disch := decide) [baseOf, read64] <;> rfl
  · simp (disch := decide) [baseOf, read64] <;> rfl
  · intro k count
    have h := IsaWitness.Release.Export.Walk.Counter.countdown ⟨0,9,9,1,0⟩
      (snapRegs (pcAt base 27) g sp 0#4) k (by decide) rfl count
    constructor
    · simp
      exact h.1
    · unfold condHolds
      exact IsaWitness.Release.Export.Walk.Counter.branch_ne _ k h.2

theorem keep6 (r : Fin 31) (p : r.val ≠ 21) (q : r.val ≠ 8) (c : r.val ≠ 9)
    (tmp : r.val ≠ 10) :
    (block6_out base g sp fl V d).g[r.val] = g[r.val] := by
  simp (disch := omega)

theorem edges6 (good : E.Safe) (det : CodeDet E.code) (code : CodeAt E base)
    (low : (pcAt base 27).toNat < 2 ^ 55) (init : StateSnap)
    {n : Nat} (b : Bytes n) (positive : 0 < n)
    (a : Access E s₀ init.g[21] init.g[8] n) :
    Edges E s₀ (pcAt base 27) (pcAt base 31) ⟨21,8,9,10⟩ init b := by
  refine edges positive a
    (fun t => block6_out base t.g t.sp t.fl t.V)
    (fun t => b6_fl_28 base t.g t.sp t.fl t.V)
    (fun t => Block6Ok E s₀ base t.g t.sp t.fl t.V)
    (fun t => payload6 E s₀ base t.g t.sp t.fl t.V)
    (fun _ _ => rfl) (fun t => keep6 base t.g t.sp t.fl t.V) ?_ ?_
  · intro t x ok flag
    refine block6_taken E good det s₀ base _ _ _ _ x code ok ?_ flag
    unfold pcAt
    rw [bcond_taken_eq _ _ _ 27 _ (by decide +kernel)]
    exact low
  · intro t x ok flag
    refine block6_fall E good det s₀ base _ _ _ _ x code ok ?_ flag
    unfold pcAt
    rw [bcond_taken_eq _ _ _ 27 _ (by decide +kernel)]
    exact low

end

section
attribute [local simp] block10_out b10_g_44 b10_g_45 b10_g_46 b10_V_46

theorem payload10 :
    let t := block10_out base g sp fl V d
    Payload E s₀ V g[10] g[8] g[9] d (Block10Ok E s₀ base g sp fl V d)
      t.V t.g[10] t.g[8] t.g[9] (b10_fl_44 base g sp fl V d) := by
  constructor
  · intro rd wr
    constructor <;> simp (disch := decide) [baseOf, read64] <;> assumption
  · simp (disch := decide) [baseOf, read64, storeByte]
    exact congrArg (put V g[8]) (lowByte_load d)
  · simp (disch := decide) [baseOf, read64] <;> rfl
  · simp (disch := decide) [baseOf, read64] <;> rfl
  · intro k count
    have h := IsaWitness.Release.Export.Walk.Counter.countdown ⟨0,9,9,1,0⟩
      (snapRegs (pcAt base 43) g sp 0#4) k (by decide) rfl count
    constructor
    · simp
      exact h.1
    · unfold condHolds
      exact IsaWitness.Release.Export.Walk.Counter.branch_ne _ k h.2

theorem keep10 (r : Fin 31) (p : r.val ≠ 10) (q : r.val ≠ 8) (c : r.val ≠ 9)
    (tmp : r.val ≠ 11) :
    (block10_out base g sp fl V d).g[r.val] = g[r.val] := by
  simp (disch := omega)

theorem edges10 (good : E.Safe) (det : CodeDet E.code) (code : CodeAt E base)
    (low : (pcAt base 43).toNat < 2 ^ 55) (init : StateSnap)
    {n : Nat} (b : Bytes n) (positive : 0 < n)
    (a : Access E s₀ init.g[10] init.g[8] n) :
    Edges E s₀ (pcAt base 43) (pcAt base 47) ⟨10,8,9,11⟩ init b := by
  refine edges positive a
    (fun t => block10_out base t.g t.sp t.fl t.V)
    (fun t => b10_fl_44 base t.g t.sp t.fl t.V)
    (fun t => Block10Ok E s₀ base t.g t.sp t.fl t.V)
    (fun t => payload10 E s₀ base t.g t.sp t.fl t.V)
    (fun _ _ => rfl) (fun t => keep10 base t.g t.sp t.fl t.V) ?_ ?_
  · intro t x ok flag
    refine block10_taken E good det s₀ base _ _ _ _ x code ok ?_ flag
    unfold pcAt
    rw [bcond_taken_eq _ _ _ 43 _ (by decide +kernel)]
    exact low
  · intro t x ok flag
    refine block10_fall E good det s₀ base _ _ _ _ x code ok ?_ flag
    unfold pcAt
    rw [bcond_taken_eq _ _ _ 43 _ (by decide +kernel)]
    exact low

end

section
attribute [local simp] block14_out b14_g_66 b14_g_67 b14_g_68 b14_V_68

theorem payload14 :
    let t := block14_out base g sp fl V d
    Payload E s₀ V g[8] g[21] g[22] d (Block14Ok E s₀ base g sp fl V d)
      t.V t.g[8] t.g[21] t.g[22] (b14_fl_66 base g sp fl V d) := by
  constructor
  · intro rd wr
    constructor <;> simp (disch := decide) [baseOf, read64] <;> assumption
  · simp (disch := decide) [baseOf, read64, storeByte]
    exact congrArg (put V g[21]) (lowByte_load d)
  · simp (disch := decide) [baseOf, read64] <;> rfl
  · simp (disch := decide) [baseOf, read64] <;> rfl
  · intro k count
    have h := IsaWitness.Release.Export.Walk.Counter.countdown ⟨0,22,22,1,0⟩
      (snapRegs (pcAt base 65) g sp 0#4) k (by decide) rfl count
    constructor
    · simp
      exact h.1
    · unfold condHolds
      exact IsaWitness.Release.Export.Walk.Counter.branch_ne _ k h.2

theorem keep14 (r : Fin 31) (p : r.val ≠ 8) (q : r.val ≠ 21) (c : r.val ≠ 22)
    (tmp : r.val ≠ 9) :
    (block14_out base g sp fl V d).g[r.val] = g[r.val] := by
  simp (disch := omega)

theorem edges14 (good : E.Safe) (det : CodeDet E.code) (code : CodeAt E base)
    (low : (pcAt base 65).toNat < 2 ^ 55) (init : StateSnap)
    {n : Nat} (b : Bytes n) (positive : 0 < n)
    (a : Access E s₀ init.g[8] init.g[21] n) :
    Edges E s₀ (pcAt base 65) (pcAt base 69) ⟨8,21,22,9⟩ init b := by
  refine edges positive a
    (fun t => block14_out base t.g t.sp t.fl t.V)
    (fun t => b14_fl_66 base t.g t.sp t.fl t.V)
    (fun t => Block14Ok E s₀ base t.g t.sp t.fl t.V)
    (fun t => payload14 E s₀ base t.g t.sp t.fl t.V)
    (fun _ _ => rfl) (fun t => keep14 base t.g t.sp t.fl t.V) ?_ ?_
  · intro t x ok flag
    refine block14_taken E good det s₀ base _ _ _ _ x code ok ?_ flag
    unfold pcAt
    rw [bcond_taken_eq _ _ _ 65 _ (by decide +kernel)]
    exact low
  · intro t x ok flag
    refine block14_fall E good det s₀ base _ _ _ _ x code ok ?_ flag
    unfold pcAt
    rw [bcond_taken_eq _ _ _ 65 _ (by decide +kernel)]
    exact low

end

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Copy.CtRfc6979Init
end
