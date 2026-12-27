/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Run

/-! Reference-side facts shared by interrupted instruction proofs. -/
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.KitMem (Untagged)
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Contract OSWitness.Machine OSWitness.Linux
open CertiFFI.Card.Walk
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export.KitMem
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Release.Export.CodeFetchView
open IsaWitness.ModelIface.Arch.Export.QuietPoll
set_option autoImplicit false

structure Reference (P : VA → Prop) (p : RunStep) (w : BitVec 32) : Prop where
  cycle : SailCycleV42 Rat p.pre p.post
  el : p.pre.regs.PSTATE.EL = 0#2
  elPost : p.post.regs.PSTATE.EL = 0#2
  quiet : QuietPend p.pre.regs
  aligned : p.pre.regs._PC.toNat % 4 = 0
  code : ∃ b0 b1 b2 b3, codeWord b0 b1 b2 b3 = w ∧
    CodeAtPC (seeReset p.pre) p.pre.regs._PC b0 b1 b2 b3
  backed : IsaWitness.Release.Export.CodeFetchView.FetchBacked (seeReset p.pre) p.pre.regs._PC
  low : p.pre.regs._PC.toNat + 4 ≤ 2 ^ 55
  covers : ∀ i < 4, P (p.pre.regs._PC + BitVec.ofNat 64 i)

variable {P : VA → Prop} {p : RunStep} {w : BitVec 32} {pc : VA} {main : Nat} {k : LinuxK}

theorem Reference.ofReady (ready : Ready p.pre pc w) (edge : cycleEdge main k p .user k)
    (low : pc.toNat + 4 ≤ 2 ^ 55) (covers : ∀ i < 4, P (pc + BitVec.ofNat 64 i)) :
    Reference P p w := by
  obtain ⟨_,_,_,_,_,cy,el,last⟩ := edge
  have eq := ready.atPC
  subst pc
  refine ⟨cy,el,last,ready.quiet,ready.aligned,ready.code,?_,low,covers⟩
  simpa using ready.backed 0 (by decide)

theorem Reference.tagged (h : Reference P p w) {i : Nat} (hi : i < 4) :
    TagClosed P (p.pre.regs._PC + BitVec.ofNat 64 i) := ⟨_,h.covers i hi,rfl⟩

theorem Reference.byteLow (h : Reference P p w) {i : Nat} (hi : i < 4) :
    (p.pre.regs._PC + BitVec.ofNat 64 i).getLsbD 55 = false := by
  apply IsaWitness.Release.Export.KitMem.Untagged.low
  unfold Untagged
  have := h.low
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end CertiFFI.Card.Interrupt
end
