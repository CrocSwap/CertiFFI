/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.InvFrame

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScInv
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScInvBlocks
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.SnapEval
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.SimStep
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.Math
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScMul (Disjoint64 patchLimbs4 patchStack48 ct_sc_mul_ret_contract)
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScSqrN
open CertiFFI.Math.Limbs4
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open SvebM1b
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

/-- Zero denotes an unused slot. Only the original input can be unreduced. -/
def Power (x k : Nat) (a : ScLimbs) :=
  a.toNat % scN = x ^ k % scN ∧ (1 < k → a.Canonical)

theorem mulPower {x k l : Nat} {a b : ScLimbs} (ha : Power x k a) (hb : Power x l b) :
    Power x (k+l) (scMul a b) := by
  refine ⟨?_, fun _ => (scMul_spec a b).2⟩
  rw [(scMul_spec a b).1, Nat.mod_mod, Nat.mul_mod, ha.1, hb.1, ← Nat.mul_mod, Nat.pow_add]

theorem sqPower {x k : Nat} {a : ScLimbs} (ha : Power x k a) (n : Nat) :
    Power x (k * 2 ^ n) (scSqrN a n) := by
  induction n with
  | zero => simpa [scSqrN]
  | succ n ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two, scSqrN]
    exact mulPower ih ih

def Bank (s : State) (p : W) (V : Bytes) (x : Nat) (ks : List Nat) :=
  ks.length = 11 ∧ ∀ i < 11, ks.getD i 0 ≠ 0 →
    ∃ a, Reads s V (slot p i) a ∧ Power x (ks.getD i 0) a

variable {E : Env} {s : State} {p : W} {V U : Bytes} {ks : List Nat} {x : Nat}

theorem Bank.put (h : Bank s p V x ks) (ht : Outside p V U)
    {i k : Nat} (hi : i < 11) (out : Output E s (slot p i)) {a : ScLimbs} (ha : Power x k a) :
    Bank s p (patchLimbs4 U (slot p i) a) x (ks.set i k) := by
  refine ⟨by simp [h.1], ?_⟩
  intro j hj
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases e : i = j
  · subst j
    simp only [show i < ks.length by rw [h.1]; exact hi, ↓reduceIte, Option.getD_some]
    exact fun _ => ⟨a, patchRead out, ha⟩
  · simp only [e, ↓reduceIte]
    intro hn
    obtain ⟨b, hb, hp⟩ := h.2 j hj hn
    exact ⟨b, keepSlot hi hj e ht hb, hp⟩

structure Code (E : Env) (base mul sq : W) : Prop where
  good : E.Safe
  det : CodeDet E.code
  inv : Gen.CtScInvBlocks.CodeAt E base
  mulCode : Gen.CtScMulBlocks.CodeAt E mul
  sqCode : Gen.CtScSqrNBlocks.CodeAt E sq
  sqRet : E.code (Gen.CtScSqrNBlocks.pcAt sq 24) (Gen.CtScSqrN.words 24)
  sqBl : ∃ off, BlSiteOK E (Gen.CtScSqrNBlocks.pcAt sq 14) (Gen.CtScMulBlocks.pcAt mul 0) off
  sqLow : (Gen.CtScSqrNBlocks.pcAt sq 15).toNat < 2 ^ 55
  cbz : (Table.destination (Gen.CtScSqrNBlocks.pcAt sq 9) (⟨0, 8, 2⟩ : Branch.CBZ.Fields).imm19).toNat < 2 ^ 55
  loopLow : (Table.destination (Gen.CtScSqrNBlocks.pcAt sq 16) (⟨524283, 1⟩ : Branch.BCond.Fields).imm19).toNat < 2 ^ 55
  /-- First eight calls multiply. Starting with call eight, even sites square. -/
  sites : ∀ i < 78, ∃ off, BlSiteOK E (pcAt base (14 + 4 * i))
    (if 8 ≤ i ∧ i % 2 = 0 then Gen.CtScSqrNBlocks.pcAt sq 0 else Gen.CtScMulBlocks.pcAt mul 0) off
  returns : ∀ i < 78, (pcAt base (15 + 4 * i)).toNat < 2 ^ 55

def Saved (g g' : Regs) := ∀ (r : Nat) (hr : r < 31), 19 ≤ r → r < 30 → g'[r]'hr = g[r]'hr

/-- The live snapshot between calls. The original x30 lives in the saved frame. -/
def Live (s : State) (p : W) (U : Bytes) (g₀ : Regs) (x : Nat) (ks : List Nat) (t : State) :=
  ∃ g V, Saved g₀ g ∧ Stable p U V ∧ Bank s p V x ks ∧ atState s g p none V t

theorem linkSaved {g g' : Regs} {lr : W}
    (h : ∀ (r : Nat) (hr : r < 31), 19 ≤ r → g'[r]'hr = (g.setIfInBounds 30 lr)[r]'hr) :
    Saved g g' := by
  intro r hr a b
  rw [h r hr a, gpr_set_ne hr (Nat.ne_of_lt b)]

theorem Saved.trans {a b c : Regs} (h : Saved a b) (k : Saved b c) : Saved a c :=
  fun r hr lo hi => (k r hr lo hi).trans (h r hr lo hi)

theorem nextPC (base : W) (i : Nat) : pcAt base (14 + 4 * i) + 4#64 = pcAt base (15 + 4 * i) := by
  unfold pcAt
  bv_omega

theorem stack48 (g : Regs) : Outside p V
    (patchStack48 V p g[24] g[23] g[22] g[21] g[20] g[19]) := by
  intro q hq
  have a := byteDisj hq (show 64+16 ≤ 112 by decide)
  have b := byteDisj hq (show 80+16 ≤ 112 by decide)
  have c := byteDisj hq (show 96+16 ≤ 112 by decide)
  rw [show p + (-112#64) + 64#64 = p + (-48#64) by bv_omega] at a
  rw [show p + (-112#64) + 80#64 = p + (-32#64) by bv_omega] at b
  rw [show p + (-112#64) + 96#64 = p + (-16#64) by bv_omega] at c
  unfold patchStack48
  rw [patch_eq_of_disj c, patch_eq_of_disj b, patch_eq_of_disj a]

end CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScInv
end
