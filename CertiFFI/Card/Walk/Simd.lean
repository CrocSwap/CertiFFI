/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.OpStep
public import CertiFFI.Card.Walk.SimdFrame

open IsaWitness.Release.Export.KitMem (OwnWritesView)
open IsaWitness.Release.Export.SvebM1b (ExtraKept)
open IsaWitness.Release.Export.KitMem (Untagged)
open IsaWitness.Std.Simd (Bank Enabled bank)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.Simd
open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard.SealStep
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk
open KitMem S3Rebuild S3RebuildCfg SvebM1b CycleKeepsUser
open IsaWitness.Release.Export.FormInventory (fullInventory)
set_option autoImplicit false

structure Snap where
  core : OpStep.StateSnap
  v : Bank

def atSnap (s₀ : State) (a : Snap) (s : State) : Prop :=
  OpStep.atSnap s₀ a.core s ∧ bank s = a.v ∧ Enabled s

structure Post (E : Region.Env) (s t : State) (z : Snap) : Prop where
  cycle : UserCycle Rat fullInventory s t
  pc : t.regs._PC = s.regs._PC + 4#64
  extra : ExtraKept s.regs t.regs
  frame : OwnWritesView s t (TagClosed E.writes)
  gpr : t.regs.gpr = z.core.g
  sp : t.regs.SP_EL0 = z.core.sp
  flags : OpStep.flagsMatch z.core.fl t
  bytes : ∀ q, Untagged q → el0ReadByte? (seeReset t) q = z.core.V q
  vec : bank t = z.v

end CertiFFI.Card.Walk.Simd
end
