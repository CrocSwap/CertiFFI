/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0TimedLeaf
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScIsCanonicalBlocks

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScIsCanonical
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Std.Cycle (RunG)
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open CtScIsCanonicalBlocks CT0KernelEnv
set_option autoImplicit false
set_option maxRecDepth 40000

def Start (E : Env) (base retPC : BitVec 64) (a : State) : Prop :=
  At E (pcAt base 0) a ∧
  ∃ g sp fl V lo hi lo' hi',
    atState a g sp fl V a ∧ Block0Ok E a base g sp fl V lo hi lo' hi' ∧
    (block0_out base g sp fl V lo hi lo' hi').g[30] = retPC

theorem run {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base retPC : BitVec 64} {retW : BitVec 32}
    (code : CodeAt E base) (back : E.code retPC retW)
    {a : State} (h : Start E base retPC a) :
    ∃ t, RunG (UserCycle Rat fullInventory) CtScIsCanonical.count a t ∧
      Region.Run E CtScIsCanonical.count a t ∧ At E retPC t := by
  obtain ⟨ha, g, sp, fl, V, lo, hi, lo', hi', st, ok, lr⟩ := h
  have body := block0Timed E good det a base g sp fl V lo hi lo' hi' code ok
  obtain ⟨t, r, reg, hat, _⟩ := CT0TimedLeaf.returnRun good det body
    (code 28 (by decide)) back lr ha st
  exact ⟨t, r, reg, hat⟩

theorem progress {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base retPC : BitVec 64} {retW : BitVec 32}
    (code : CodeAt E base) (back : E.code retPC retW) :
    ∀ k, k < CtScIsCanonical.count → ∀ s, reached (Start E base retPC) k s →
      ∃ t, UserCycle Rat fullInventory s t := by
  apply reached_progress
  intro a h
  obtain ⟨t, r, _⟩ := run good det code back h
  exact ⟨t, r⟩

theorem cursor {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base retPC : BitVec 64} (code : CodeAt E base) {k : Nat} (hk : k < CtScIsCanonical.count)
    {a s : State} (start : Start E base retPC a) (r : RunG (UserCycle Rat fullInventory) k a s) :
    Region.Run E k a s ∧ Cursor E.code s (pcAt base k) (CtScIsCanonical.words k) := by
  obtain ⟨ha, g, sp, fl, V, lo, hi, lo', hi', st, ok, _⟩ := start
  by_cases z : k = 0
  · subst k
    cases r
    obtain ⟨_, w, hw, cur⟩ := ha
    rw [det _ _ _ hw (code 0 hk)] at cur
    exact ⟨Region.Run.refl _ _, cur⟩
  have body := block0Prefix E good det a base g sp fl V lo hi lo' hi' code ok k
    (by omega) (by change k < 29 at hk; omega)
  rw [Nat.zero_add] at body
  have h := CT0TimedLeaf.prefixRun det body (code k hk) ha st r
  exact ⟨h.1, h.2.1⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScIsCanonical
end
