/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.ByteBudget
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.InvChain
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.InvPrologue
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.InvEpilogue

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

open CertiFFI.Card.Walk.AddChain
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

/-- The exact result of the fixed addition chain, including the zero-input case. -/
def inverse (a : ScLimbs) : ScLimbs :=
  ScLimbs.ofNat (evalVal (fun x y => (x * y) % scN) (fun x => (x * x) % scN)
    (fun r => if r = 0 then a.toNat % scN else 1 % scN) scInvChain 8)

theorem inverse_spec (a : ScLimbs) :
    (inverse a).toNat = a.toNat ^ (scN - 2) % scN ∧ (inverse a).Canonical := by
  have h := Nat.mod_lt (a.toNat ^ (scN - 2)) scN_pos
  unfold inverse ScLimbs.Canonical
  rw [scInvChain_mod, ScLimbs.toNat_ofNat (Nat.lt_trans h scN_lt_256)]
  exact ⟨rfl, h⟩

private theorem readResult {s : State} {p : W} {T : Bytes} {a : ScLimbs}
    (h : Bank s p T a.toNat
      [5192296858534827628530496329220095, 16383, scN - 2, 1, 3, 5, 7, 9, 11, 13, 15]) :
    Reads s T (slot p 2) (inverse a) := by
  obtain ⟨b, rb, pb⟩ := h.2 2 (by decide) (by decide)
  change Power a.toNat (scN - 2) b at pb
  have eq : b = inverse a := by
    apply ScLimbs.ext_of_toNat
    rw [(inverse_spec a).1, ← pb.1, Nat.mod_eq_of_lt (pb.2 (by decide))]
  exact eq ▸ rb

variable {E : Env} {s : State} {base mul sq : W}

/-- The 400-byte local frame and the deepest callee (112 bytes) jointly form the
512-byte budget. x28 is saved with an 8-byte STR. Input and output may alias. -/
theorem ct_sc_inv_contract
    (c : Code E base mul sq) (g : Regs) (sp : W) (fl : Option (BitVec 4)) (V : Bytes) (a : ScLimbs)
    (budget : CalleeFrame.StackBudget E s (sp + (-512#64)) 512)
    (w28 : WriteOK E s (sp + (-32#64)) 8)
    (input : Reads s V g[1] a) (out : Output E s g[0])
    (din : Disjoint64 (sp + (-512#64)) 512 g[1] 32)
    (dout : Disjoint64 (sp + (-512#64)) 512 g[0] 32) :
    Contract E (pcAt base 0) (pcAt base 331) (atState s g sp fl V)
      (Result s sp g V (inverse a)) := by
  let p := sp + (-400#64)
  have bottom : p + (-112#64) = sp + (-512#64) := by unfold p; bv_omega
  have save : p + 368#64 = sp + (-32#64) := by unfold p; bv_omega
  rw [← bottom] at budget din dout
  rw [← save] at w28
  obtain ⟨g₀,h19,h20,hr,body⟩ := prologue c g fl V a rfl budget w28 din input
  have body := body.seq (chain1 c budget h20)
  have body := body.seq (chain8 c budget h20)
  have body := body.seq (chain16 c budget h20)
  have body := body.seq (chain24 c budget h20)
  have body := body.seq (chain32 c budget h20)
  have body := body.seq (chain40 c budget h20)
  have body := body.seq (chain48 c budget h20)
  have body := body.seq (chain56 c budget h20)
  have body := body.seq (chain64 c budget h20)
  have body := body.seq (chain72 c budget h20)
  refine body.seq ?_
  rintro u hu ⟨g', T, hg, ht, bank, st⟩
  have spill := (savedReads (g := g) (V := V) (a := a) budget).1.carry ht
  exact epilogue c g g' V T (inverse a) rfl budget dout out (readResult bank)
    spill (savedBeyond.combine ht) ((hg 19 (by decide) (by decide) (by decide)).trans h19)
    (fun i hi lo up => (hg i hi (by omega) (by omega)).trans (hr i hi lo up)) u hu st

/-- Full contract through RET X30. -/
theorem ct_sc_inv_ret_contract
    (c : Code E base mul sq) (g : Regs) (sp : W) (fl : Option (BitVec 4)) (V : Bytes) (a : ScLimbs)
    (budget : CalleeFrame.StackBudget E s (sp + (-512#64)) 512)
    (w28 : WriteOK E s (sp + (-32#64)) 8)
    (input : Reads s V g[1] a) (out : Output E s g[0])
    (din : Disjoint64 (sp + (-512#64)) 512 g[1] 32)
    (dout : Disjoint64 (sp + (-512#64)) 512 g[0] 32)
    (site : CalleeFrame.RetSite E (pcAt base 331) g[30]) :
    Contract E (pcAt base 0) g[30] (atState s g sp fl V)
      (Result s sp g V (inverse a)) := by
  refine CalleeFrame.compose_ret c.good c.det
    (ct_sc_inv_contract c g sp fl V a budget w28 input out din dout) site ?_ ?_
  · rintro u ⟨r, T, hr, _, h⟩
    rw [h.2.1, hr 30 (by decide) (by decide)]
  · rintro u t ⟨r, T, hr, ht, h⟩ rp hw
    refine ⟨r, T, hr, ht, h.1.trans hw, ?_, ?_, trivial, ?_⟩
    · rw [rp.gpr, h.2.1]
    · rw [rp.sp, h.2.2.1]
    · intro q hq
      rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, rp.frame q]
      exact h.2.2.2.2 q hq

/-- A caller providing a byte budget can discharge the x28 spill directly. -/
theorem invSpillWrite {sp : W} (b : CalleeFrame.ByteBudget E s (sp + (-512#64)) 512) :
    WriteOK E s (sp + (-32#64)) 8 := by
  have w := (b.write 480 8 (by decide)).toWriteOK
  rwa [show sp + (-512#64) + BitVec.ofNat 64 480 = sp + (-32#64) by bv_omega] at w

/-- The generated entry provides a bottom address and a live SP equation.
The STR at word 12 uses the post-allocation SP and an unsigned offset. -/
theorem invSpillAtEntry {bot sp : W} (b : CalleeFrame.ByteBudget E s bot 512)
    (top : sp = bot + 512#64) :
    WriteOK E s (sp + (-400#64) + 368#64) 8 := by
  rw [BitVec.add_assoc, show -400#64 + 368#64 = -32#64 by decide]
  exact invSpillWrite (b.belowSP top)

/-- Recover the two pointer origins used by the generated BL bindings.
The prologue supplies the original X20 equation. Each child preserves it. -/
theorem Live.origins {p bot : W} {U : Bytes} {g₀ : Regs} {x : Nat} {ks : List Nat} {r : State}
    (live : Live s p U g₀ x ks r) (placed : p = bot + 112#64) (bank : g₀[20] = p + 96#64) :
    r.regs.SP_EL0 = bot + 112#64 ∧ r.regs.gpr[20] = bot + 208#64 := by
  obtain ⟨g, _, saved, _, _, st⟩ := live
  refine ⟨st.2.2.1.trans placed, ?_⟩
  rw [st.2.1, saved 20 (by decide) (by decide) (by decide), bank, placed, BitVec.add_assoc]
  rfl

end CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScInv
end
