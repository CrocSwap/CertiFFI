/- SPDX-License-Identifier: Apache-2.0 -/
module
import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.ComparatorEntry
import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferCT

namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Comparator
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness (stK regsK)
open CertiFFI.Card.Rules.Release.Export
open CalleeSummary SveV1Closed CT0Entry
open IsaWitness.Std IsaWitness.Std.Release
set_option autoImplicit false
set_option maxRecDepth 30000
attribute [local instance] missingSysValid

/-- Both existing model inputs meet the direct summary's entry conditions.
These are model controls, independent of the loop callers. -/
example (k : Bool) : Hyp I0 hI0 Rat Words.invNoLs64
    (summary 0x80#64 imgW 0#64 0x40#64 (limbA k) 0 0 0 (limbB k) 0 0 0) (stK k) := by
  apply hyp_of_pre
  · exact ⟨EntryTransfer.ct_user k, EntryTransfer.ct_system k,
      by change regsK.gpr[30].toNat % 4 = 0; decide +kernel⟩
  · exact CT0WF.pc
  · exact CT0WF.quiet

example : ¬ Hyp I0 hI0 Rat Words.invNoLs64
    (summary 0x80#64 imgW 0#64 0x40#64 (limbA true) 0 0 0 (limbB true) 0 0 0) (stK false) := by
  intro bad
  have eq : (1#64) = 0#64 :=
    Option.some.inj ((bad.2.1.1.objA 0 (by decide)).symm.trans
      ((EntryTransfer.ct_user false).objA 0 (by decide)))
  exact (by decide : (1#64) ≠ 0#64) eq

example {s : State} (inside : s.regs.gpr[30] = imgW.start 0x80#64 + 136#64) :
    ¬ Hyp I0 hI0 Rat Words.invNoLs64
      (summary 0x80#64 imgW 0#64 0x40#64 (limbA true) 0 0 0 (limbB true) 0 0 0) s :=
  fun bad => bad.2.2.2.2 ⟨34, by decide, inside⟩

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Comparator
