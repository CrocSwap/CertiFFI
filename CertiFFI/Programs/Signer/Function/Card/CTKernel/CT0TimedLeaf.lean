/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.OpStep
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0KernelEnv

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0TimedLeaf
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Std.Cycle (RunG)
open CT0KernelEnv
set_option autoImplicit false
set_option maxRecDepth 40000

/-- A straight-line body with a symbolic output followed by a return to the
caller. The endpoint includes both the caller cursor and the output snapshot. -/
theorem returnRun {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {n : Nat} {entry pc retPC : BitVec 64} {retW : BitVec 32}
    {P : State → Prop} {a : State} {out : StateSnap}
    (body : Timed n E entry pc P (atSnap a out))
    (ret : E.code pc 0xd65f03c0#32) (back : E.code retPC retW)
    (lr : out.g[30] = retPC) (ha : At E entry a) (hp : P a) :
    ∃ t, RunG (UserCycle Rat fullInventory) (n+1) a t ∧ Region.Run E (n+1) a t ∧
      At E retPC t ∧ atState a out.g out.sp none out.V t := by
  have step := stepRetTimed (s₀ := a) (sp := out.sp) (fl := out.fl) (V := out.V)
    good det ⟨30⟩ ret back (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
    (by have := good.low _ _ back; omega) lr
  exact body.seq step a ha hp

/-- The generated prefix is the unique execution at this cycle index. -/
theorem prefixRun {E : Env} (det : CodeDet E.code) {n : Nat}
    {a s : State} {entry pc : BitVec 64} {w : BitVec 32} {P Q : State → Prop}
    (body : Timed n E entry pc P Q) (word : E.code pc w)
    (ha : At E entry a) (hp : P a) (run : RunG (UserCycle Rat fullInventory) n a s) :
    Region.Run E n a s ∧ Cursor E.code s pc w ∧ Q s := by
  obtain ⟨u, r, reg, ⟨_, v, hv, cur⟩, post⟩ := body a ha hp
  have same : ∀ {i} {x y z : State}, RunG (UserCycle Rat fullInventory) i x y →
      RunG (UserCycle Rat fullInventory) i x z → y = z := by
    intro i x y z h t
    induction h with
    | zero => cases t; rfl
    | succ e _ ih =>
      cases t with
      | succ e' tail =>
        cases userCycle_det e e'
        exact ih tail
  cases same run r
  rw [det _ _ _ hv word] at cur
  exact ⟨reg, cur, post⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0TimedLeaf
end
