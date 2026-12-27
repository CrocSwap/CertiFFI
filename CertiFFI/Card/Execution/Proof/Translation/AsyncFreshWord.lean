/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Assumptions.Premises
public import IsaWitness.Release.Export.Proof.WordFromFlat

open IsaWitness.Release.Export.Assumptions (WordPremises357S)
open IsaWitness.Release.Export.Proof (wordPremises_of_flat)
open IsaWitness.Release.Export.Assumptions (RunPremises)
@[expose] public noncomputable section

open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Translate IsaWitness.Std.Release

open CertiFFI.Card.Execution.Assumptions
open IsaWitness.Cycle.Proof.User
namespace CertiFFI.Card.Execution.Proof.Translation
set_option autoImplicit false

variable [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]


theorem word357_of_flat {t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {canon inv : InventoryWitnesses} (hrun : RunPremises t c acc) (f : BitVec 64 → BitVec 8)
    (hal : t.regs._PC.toNat % 4 = 0)
    (hr : ∀ i : Fin 4, ReadableLeaf t (t.regs._PC + BitVec.ofNat 64 i.val))
    (hm : ∀ i : Fin 4, ∀ b, el0ReadByte? t (t.regs._PC + BitVec.ofNat 64 i.val) = some b →
      f (t.regs._PC + BitVec.ofNat 64 i.val) = b)
    (hc : ∃ k, classifyForm (flatWordAt f t.regs._PC) = some k ∧ (inv k).isSome)
    (hd : LdxpOverlap128Word (flatWordAt f t.regs._PC) = false)
    (hi : ImpDefSysWord (flatWordAt f t.regs._PC) = false)
    (hesb : EsbWord (flatWordAt f t.regs._PC) = true →
      t.regs.PSTATE.A = 0#1 ∧ VEsbActive t.regs = false ∧
      _get_EDSCR_Type_INTdis (Register._EDSCR.get t.regs) = 0b00#2)
    (hls : featureAt t.regs .FEAT_LS64 = true → ∀ k ∈ ls64Forms, inv k = none)
    (hcanon : ∀ k w, inv k = some w → canon k = some w)
    (h357 : WordOK357S (flatWordAt f t.regs._PC)) :
    WordPremises357S canon inv t c acc := by
  obtain ⟨wp, hP⟩ := wordPremises_of_flat (P := WordOK357S) hrun f hal hr hm hc hd hi hesb hls
      hcanon h357
  exact ⟨wp, hP⟩

end CertiFFI.Card.Execution.Proof.Translation
