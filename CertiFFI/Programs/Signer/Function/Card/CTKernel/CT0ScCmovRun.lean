/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0TimedLeaf
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ReadLeaf
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScCmovBlocks

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScCmov
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Std.Cycle (RunG)
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open CtScCmovBlocks CT0KernelEnv
set_option autoImplicit false
set_option maxRecDepth 40000

def Start (E : Env) (base retPC : BitVec 64) (a : State) : Prop :=
  At E (pcAt base 0) a ∧
  ∃ g sp fl V a0 a1 b0 b1 c0 c1 d0 d1,
    atState a g sp fl V a ∧ Block0Ok E a base g sp fl V a0 a1 b0 b1 c0 c1 d0 d1 ∧
    (block0_out base g sp fl V a0 a1 b0 b1 c0 c1 d0 d1).g[30] = retPC

theorem run {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base retPC : BitVec 64} {retW : BitVec 32}
    (code : CodeAt E base) (back : E.code retPC retW)
    {a : State} (h : Start E base retPC a) :
    ∃ t, RunG (UserCycle Rat fullInventory) CtScCmov.count a t ∧
      Region.Run E CtScCmov.count a t ∧ At E retPC t := by
  obtain ⟨ha, g, sp, fl, V, a0, a1, b0, b1, c0, c1, d0, d1, st, ok, lr⟩ := h
  have body := block0Timed E good det a base g sp fl V a0 a1 b0 b1 c0 c1 d0 d1 code ok
  obtain ⟨t, r, reg, hat, _⟩ := CT0TimedLeaf.returnRun good det body
    (code 21 (by decide)) back lr ha st
  exact ⟨t, r, reg, hat⟩

theorem progress {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base retPC : BitVec 64} {retW : BitVec 32}
    (code : CodeAt E base) (back : E.code retPC retW) :
    ∀ k, k < CtScCmov.count → ∀ s, reached (Start E base retPC) k s →
      ∃ t, UserCycle Rat fullInventory s t := by
  apply reached_progress
  intro a h
  obtain ⟨t, r, _⟩ := run good det code back h
  exact ⟨t, r⟩

theorem cursor {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base retPC : BitVec 64} (code : CodeAt E base) {k : Nat} (hk : k < CtScCmov.count)
    {a s : State} (start : Start E base retPC a) (r : RunG (UserCycle Rat fullInventory) k a s) :
    Region.Run E k a s ∧ Cursor E.code s (pcAt base k) (CtScCmov.words k) := by
  obtain ⟨ha, g, sp, fl, V, a0, a1, b0, b1, c0, c1, d0, d1, st, ok, _⟩ := start
  by_cases z : k = 0
  · subst k
    cases r
    obtain ⟨_, w, hw, cur⟩ := ha
    rw [det _ _ _ hw (code 0 hk)] at cur
    exact ⟨Region.Run.refl _ _, cur⟩
  have body := block0Prefix E good det a base g sp fl V a0 a1 b0 b1 c0 c1 d0 d1 code ok k
    (by omega) (by change k < 22 at hk; omega)
  rw [Nat.zero_add] at body
  have h := CT0TimedLeaf.prefixRun det body (code k hk) ha st r
  exact ⟨h.1, h.2.1⟩

/-- x0 and x1 are public destination and source pointers. x2 is a private selector. -/
def mask (i : Nat) : Bool := i != 0 && i != 1 && i != 30

def load (k : Nat) := k = 0 ∨ k = 2 ∨ k = 5 ∨ k = 11
def store (k : Nat) := k = 13 ∨ k = 20

theorem register [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    (k : Nat) (hk : k < 21) (hl : ¬ load k) (hs : ¬ store k) :
    CT0Reg.Paired (CtScCmov.words k) mask mask := by
  have valid : ∀ j : Fin 21, j.val ≠ 0 → j.val ≠ 2 → j.val ≠ 5 → j.val ≠ 11 →
      j.val ≠ 13 → j.val ≠ 20 → (CtScCmov.operands j.val).encode = CtScCmov.words j.val ∧
        CT0Reg.check mask (CtScCmov.operands j.val) = true := by decide +kernel
  obtain ⟨enc, ok⟩ := valid ⟨k, hk⟩ (fun e => hl (.inl e)) (fun e => hl (.inr (.inl e)))
    (fun e => hl (.inr (.inr (.inl e)))) (fun e => hl (.inr (.inr (.inr e))))
    (fun e => hs (.inl e)) (fun e => hs (.inr e))
  rw [← enc]
  exact CT0Reg.checked (fun _ h => h) _ ok

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScCmov
end
