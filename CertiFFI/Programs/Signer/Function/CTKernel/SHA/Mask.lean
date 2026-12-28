/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtHmacSha256Blocks
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Cursor
public import CertiFFI.Card.Walk.Compare

/-! The inner and outer HMAC key masks use the same byte loop with
different source registers. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac.Mask
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtHmacSha256Blocks
open IsaWitness.Forms.Impl.Forms
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def mask (outer : Bool) : UInt8 := if outer then 0x5c else 0x36

def source (outer : Bool) (r : Vector (BitVec 64) 31) :=
  if outer then r[20] else r[11]

variable (outer : Bool) (base : BitVec 64) (g : Vector (BitVec 64) 31)
  (sp : BitVec 64) (fl : Option (BitVec 4)) (V : Walk.Bytes) (d : BitVec 8)

def out := if outer then block18_out base g sp fl V d else block1_out base g sp fl V d
def flags := if outer then b18_fl_141 base g sp fl V d else b1_fl_17 base g sp fl V d

attribute [local simp] out block1_out b1_g_17 b1_g_18 b1_g_19 b1_g_20 b1_V_20
  block18_out b18_g_141 b18_g_142 b18_g_143 b18_g_144 b18_V_144 LogicalShift.Eor.operands

theorem store :
    (out outer base g sp fl V d).V =
      Copy.put V g[8] (d ^^^ lowByte (low g[10])) := by
  cases outer <;> simp (disch := decide) [baseOf, read64, storeByte, xorWord, read,
    lowByte_xor, Copy.put]
  all_goals
    exact congrArg (fun x => Walk.patch V g[8] 1 (fun _ => x ^^^ lowByte (low g[10]))) (lowByte_load d)

theorem cursors :
    let t := out outer base g sp fl V d
    source outer t.g = source outer g + 1#64 ∧ t.g[8] = g[8] + 1#64 ∧ t.g[10] = g[10] := by
  cases outer <;> simp (disch := decide) [source, baseOf, read64]
  all_goals exact ⟨rfl,rfl⟩


theorem counter (k : Nat) (count : (g[9].setWidth 32).toNat = k+1) :
    (out outer base g sp fl V d).g[9] = BitVec.ofNat 64 k ∧
    condHolds 1#4 (flags outer base g sp fl V d) = (k != 0) := by
  have h := IsaWitness.Release.Export.Walk.Counter.countdown ⟨0,9,9,1,0⟩
    (snapRegs (pcAt base (if outer then 140 else 16)) g sp 0#4) k
    (by decide) rfl count
  cases outer <;> constructor
  · simp
    exact h.1
  · unfold condHolds
    exact IsaWitness.Release.Export.Walk.Counter.branch_ne _ k h.2
  · simp
    exact h.1
  · unfold condHolds
    exact IsaWitness.Release.Export.Walk.Counter.branch_ne _ k h.2

theorem untouched (r : Fin 31) (lo : 13 ≤ r.val) (stable : outer = true → r.val ≠ 20) :
    (out outer base g sp fl V d).g[r.val] = g[r.val] := by
  cases outer
  · simp (disch := omega)
  · have ne := stable rfl
    simp (disch := omega)

theorem frame (q : BitVec 64) (ne : q ≠ g[8]) :
    (out outer base g sp fl V d).V q = V q := by
  rw [store]
  exact Copy.put_other _ _ ne

variable {E : Env} {s₀ : State} {src dst : BitVec 64} {key : Bytes 32} (i : Fin 32)

def Ready (E : Env) (s₀ : State) : Prop :=
  if outer then Block18Ok E s₀ base g sp fl V d else Block1Ok E s₀ base g sp fl V d

theorem access (h : Copy.Cursor src dst key (mask outer) i.val V (source outer g) g[8] g[9])
    (a : Copy.Access E s₀ src dst 32) :
    Ready outer base g sp fl V (byte key i).toBitVec E s₀ := by
  obtain ⟨rd,wr⟩ := h.access a i.isLt
  cases outer <;> simp only [Ready, Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> simp (disch := decide) [baseOf, read64] <;> assumption

theorem advance (h : Copy.Cursor src dst key (mask outer) i.val V (source outer g) g[8] g[9])
    (a : Copy.Access E s₀ src dst 32) (m : lowByte (low g[10]) = (mask outer).toBitVec) :
    let t := out outer base g sp fl V (byte key i).toBitVec
    Copy.Cursor src dst key (mask outer) (i.val+1) t.V (source outer t.g) t.g[8] t.g[9] ∧
      lowByte (low t.g[10]) = (mask outer).toBitVec ∧
      condHolds 1#4 (flags outer base g sp fl V (byte key i).toBitVec) = (31 - i.val != 0) := by
  dsimp only
  have c := counter outer base g sp fl V (byte key i).toBitVec (32 - (i.val+1))
    (by have := h.remaining; omega)
  obtain ⟨s,t,u⟩ := cursors outer base g sp fl V (byte key i).toBitVec
  rw [store, m, s, t, u, c.1, c.2]
  exact ⟨h.advance a i.isLt, m, by rw [show 32 - (i.val+1) = 31 - i.val by omega]⟩

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac.Mask
end
