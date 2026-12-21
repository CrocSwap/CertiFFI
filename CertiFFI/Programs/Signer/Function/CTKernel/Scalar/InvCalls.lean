/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.InvBank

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

variable {E : Env} {s : State} {p base mul sq : W} {U : Bytes} {g₀ : Regs} {ks : List Nat} {x : Nat}

/-- Snapshot immediately before the relocated BL. -/
def Ready (s : State) (p : W) (U : Bytes) (g₀ : Regs) (x : Nat) (ks : List Nat)
    (d a : Nat) (b : W) (t : State) :=
  ∃ g V fl, Saved g₀ g ∧ Stable p U V ∧ Bank s p V x ks ∧
    g[0] = slot p d ∧ g[1] = slot p a ∧ g[2] = b ∧ atState s g p fl V t

private theorem slices {j : Nat} (hj : j < 11) :
    Disjoint64 (p + (-48#64)) 16 (slot p j) 16 ∧
    Disjoint64 (p + (-32#64)) 16 (slot p j) 16 ∧
    Disjoint64 (p + (-48#64)) 16 (slot p j + 16#64) 16 ∧
    Disjoint64 (p + (-32#64)) 16 (slot p j + 16#64) 16 ∧
    Disjoint64 (p + (-16#64)) 16 (slot p j + 16#64) 16 := by
  unfold slot
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro k hk <;> bv_omega

theorem mulCall (c : Code E base mul sq) (h : Budget E s p)
    {i d a b : Nat} (hi : i < 78) (kind : ¬ (8 ≤ i ∧ i % 2 = 0))
    (hd : d < 11) (ha : a < 11) (hb : b < 11)
    (na : ks.getD a 0 ≠ 0) (nb : ks.getD b 0 ≠ 0) :
    Contract E (pcAt base (14 + 4 * i)) (pcAt base (15 + 4 * i))
      (Ready s p U g₀ x ks d a (slot p b))
      (Live s p U g₀ x (ks.set d (ks.getD a 0 + ks.getD b 0))) := by
  rintro u hu ⟨g, V, fl, hg, hv, bank, h0, h1, h2, st⟩
  obtain ⟨off, site⟩ := c.sites i hi
  rw [ite_eq_right kind] at site
  obtain ⟨v, rv, pv⟩ := bank.2 a ha na
  let g' := g.setIfInBounds 30 (pcAt base (14 + 4 * i) + 4#64)
  have out := slotOut h hd
  have stk := scratch h
  obtain ⟨w, hw⟩ := c.inv.2 (15 + 4 * i) (by change 15 + 4 * i < 332; omega)
  have x0 : g'[0] = slot p d := (gpr_set_ne (by decide) (by decide)).trans h0
  have x1 : g'[1] = slot p a := (gpr_set_ne (by decide) (by decide)).trans h1
  have x2 : g'[2] = slot p b := (gpr_set_ne (by decide) (by decide)).trans h2
  have lr : g'[30] = pcAt base (15 + 4 * i) := (gpr_set_eq (by decide)).trans (nextPC base i)
  obtain ⟨z, rz, pz⟩ := bank.2 b hb nb
  obtain ⟨a0,a1,a2,a3,a4⟩ := slices (p := p) ha
  obtain ⟨b0,_,b2,b3,b4⟩ := slices (p := p) hb
  obtain ⟨d0,_,d2,_,_⟩ := slices (p := p) hd
  obtain ⟨r, hr, body⟩ := ct_sc_mul_ret_contract E c.good c.det s mul c.mulCode g' p none V
    (slot p d) (slot p a) (slot p b) (pcAt base (15 + 4 * i)) w v z hw (c.returns i hi)
    x0 x1 x2 lr stk.hSpAl stk.hWr4.toWriteOK stk.hWr5 stk.hWr6
    stk.hWr4.normal stk.hWr5.normal stk.hWr6.normal
    stk.hWr4.access.low stk.hWr5.access.low stk.hWr6.access.low
    b0 a0 a1 b2 b3 b4 a2 a3 a4 (revDisj d0) (revDisj d2)
    rz.lo rz.hi rv.lo rv.hi out.lo out.al out.hi out.ah
  have ht := stack48 (p := p) (V := V) g'
  have val := mulPower pv pz
  obtain ⟨m, t, run, atT, post⟩ := callSnap (fl := fl) (g := g) c.good c.det site (nextPC base i) body u hu st
  exact ⟨m, t, run, atT, r, _, hg.trans (linkSaved hr), stableStep hd _ hv ht,
    bank.put ht hd out val, post⟩

theorem sqrCall (c : Code E base mul sq) (h : Budget E s p)
    {i d a n : Nat} (hi : i < 78) (kind : (8 ≤ i ∧ i % 2 = 0))
    (hd : d < 11) (ha : a < 11) (hn : n < 2 ^ 32)
    (na : ks.getD a 0 ≠ 0) :
    Contract E (pcAt base (14 + 4 * i)) (pcAt base (15 + 4 * i))
      (Ready s p U g₀ x ks d a (BitVec.ofNat 64 n))
      (Live s p U g₀ x (ks.set d (ks.getD a 0 * 2 ^ n))) := by
  rintro u hu ⟨g, V, fl, hg, hv, bank, h0, h1, h2, st⟩
  obtain ⟨off, site⟩ := c.sites i hi
  rw [ite_eq_left kind] at site
  obtain ⟨v, rv, pv⟩ := bank.2 a ha na
  let g' := g.setIfInBounds 30 (pcAt base (14 + 4 * i) + 4#64)
  have out := slotOut h hd
  have stk := scratch h
  obtain ⟨w, hw⟩ := c.inv.2 (15 + 4 * i) (by change 15 + 4 * i < 332; omega)
  have x0 : g'[0] = slot p d := (gpr_set_ne (by decide) (by decide)).trans h0
  have x1 : g'[1] = slot p a := (gpr_set_ne (by decide) (by decide)).trans h1
  have x2 : g'[2] = BitVec.ofNat 64 n := (gpr_set_ne (by decide) (by decide)).trans h2
  have lr : g'[30] = pcAt base (15 + 4 * i) := (gpr_set_eq (by decide)).trans (nextPC base i)
  obtain ⟨inner, link⟩ := c.sqBl
  obtain ⟨r, T, hr, ht, body⟩ := ct_sc_sqr_n_ret_contract E c.good c.det s sq mul inner
    c.sqCode c.sqRet c.mulCode link c.sqLow c.cbz c.loopLow g' p none V
    (slot p d) (slot p a) (pcAt base (15 + 4 * i)) w n hn v hw (c.returns i hi)
    x0 x1 (by rw [x2]; apply BitVec.eq_of_toNat_eq; simp) lr stk (below ha) (below hd)
    rv.lo rv.hi out.lo out.al out.hi out.ah
  have val := sqPower pv n
  obtain ⟨m, t, run, atT, post⟩ := callSnap (fl := fl) (g := g) c.good c.det site (nextPC base i) body u hu st
  exact ⟨m, t, run, atT, r, _, hg.trans (linkSaved hr), stableStep hd _ hv ht,
    bank.put ht hd out val, post⟩

end CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScInv
end
