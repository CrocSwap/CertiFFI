/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Restores

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl
open OSWitness.Contract OSWitness.Linux OSWitness.Machine
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step (el0ReadByte_seeReset)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local instance] SveV1Closed.modelFacts_ForArch SveV1Closed.step_StepFacts
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_PropsWalk

open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open CertiFFI.Programs.Signer.Function.Card.IsCanonical
open KitMem
variable {r : LaunchRecord} {a : IscRt} {e : IscE Scalar} {s t : State}

open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
open CertiFFI.Programs.Signer.Spec.Secp256k1.Words (scalarModulus)
open CertiFFI.Card.OS.Standard (abiView)
open IsaWitness.Std.UserView.Abi (read64 addr)
variable {k : LinuxK} {xi : XI r e k s} {z u : State}
variable {y f : State}

variable {v : State}

theorem mainHigh (m : Main.Ent) (i : Nat) (hi : i < 31) (lo : 24 ≤ i) (up : i ≤ 28) :
    (m.gAt 23)[i] = m.g0[i] := by
  simp only [Main.Ent.gAt,Main.Ent.stepG,Vector.getElem_setIfInBounds]
  simp (disch := omega) only [ite_eq_right]

theorem blockHigh (d : SegB.Ent) (i : Nat) (hi : i < 31) (lo : 24 ≤ i) (up : i ≤ 28) :
    (d.gAt 9)[i] = d.g0[i] := by
  simp only [SegB.Ent.gAt,SegB.Ent.stepG,Vector.getElem_setIfInBounds]
  simp (disch := omega) only [ite_eq_right]

theorem Freed.high (h : Freed xi a u t z y f v)
    (i : Nat) (hi : i < 31) (lo : 24 ≤ i) (up : i ≤ 28) : v.regs.gpr[i] = s.regs.gpr[i] := by
  rw [h.post.2.1.abi.1 i hi (by omega),h.entry.high i hi lo up,h.cmp.post.2.2.1.1 i hi (by omega)]
  have toBlock : z.regs.gpr[i] = t.regs.gpr[i] := by
    rw [h.cmp.entry.g,Vector.getElem_set_ne _ hi (by omega : 30 ≠ i)]
    exact blockHigh _ i hi lo up
  rw [toBlock,h.cmp.alloc.post.2.2.1.abi.1 i hi (by omega),h.cmp.alloc.entry.g,
    Vector.getElem_set_ne _ hi (by omega : 30 ≠ i)]
  exact mainHigh _ i hi lo up

theorem Freed.tailRegs (h : Freed xi a u t z y f v)
    (i : Nat) (hi : i < 31) (lo : 19 ≤ i) (up : i ≤ 29) :
    ((tailArgs r e s v).gAt 7)[i] = s.regs.gpr[i] := by
  have which : i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨
      i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Tail.Ent.gAt,Tail.Ent.stepG,Vector.getElem_setIfInBounds] <;> simp [tailArgs]
  all_goals exact h.high _ _ (by decide) (by decide)

theorem Freed.stack (h : Freed xi a u t z y f v) : v.regs.SP_EL0 = e.sp0 - 64#64 := by
  rw [h.post.2.1.abi.2.1,h.entry.sp,h.cmp.post.2.2.1.2.1,h.cmp.entry.sp]
  change t.regs.SP_EL0 = _
  rw [h.cmp.alloc.post.2.2.1.abi.2.1,h.cmp.alloc.entry.sp]
  exact congrArg (· - 64#64) xi.entry.2

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
