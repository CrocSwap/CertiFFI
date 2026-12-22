/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.StorePair
public import CertiFFI.Card.Rules.Release.Export.CT.Mapped
public import IsaWitness.ModelIface.Arch.Export.CT.Physical
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.IgpCongr
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S3Straddle

public noncomputable section
open CertiFFI.Card.Rules.Release.CT.Layout
open CertiFFI.Card.Rules.Release.CT.Translation
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Std.CT IsaWitness.Std.Leak
namespace CertiFFI.Card.Rules.Release.CT
set_option autoImplicit false

variable {l : Layout} {s t : State} {c : Cfg} {va : BitVec 64} {acc : AccessDescriptor}
variable {ad : AddressDescriptor} {n : Int} {es : List Event} {aligned : Bool}

/-- The optional hardware update cannot overlap a single byte of the input. -/
theorem Translation.secret (h : Translation l s t va acc aligned n c ad es) (j : Fin 8) :
    t.mem.get? (l.inputPA + j.val) = s.mem.get? (l.inputPA + j.val) := by
  obtain ⟨alt, _, _, mem, log⟩ := h.effect
  rw [mem]
  let sf : IsaWitness.ModelIface.Arch.S3Straddle.Facts := inferInstance
  refine sf.applyUpdate_get?_outside c.ee s.mem alt.update (l.inputPA + j.val) ?_
  intro u hu i hi
  have hit : (true, u.addr, 8) ∈ memAccesses es := by
    rw [log, accessesOf.eq_def, hu]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hp := ((h.ram true u.addr 8 hit).2 i hi).1
  unfold PublicByte at hp
  omega

theorem Translation.backed (h : Translation l s t va acc aligned n c ad es)
    {p : Nat} (ram : BackedRam s p) : BackedRam t p := by
  obtain ⟨alt, _, _, mem, _⟩ := h.effect
  refine ⟨?_, ram.2⟩
  rw [mem]
  exact IsaWitness.Std.Mem.Store.applyUpdate_isSome _ _ _ _ ram.1

theorem Translation.inputWord (h : Translation l s t va acc aligned n c ad es) :
    readDesc (memOf t) false l.inputPA = readDesc (memOf s) false l.inputPA := by
  apply IsaWitness.Std.Translate.readDesc_congr
  intro i hi
  unfold memOf
  rw [Std.ExtHashMap.getD_eq_getD_getElem?, Std.ExtHashMap.getD_eq_getD_getElem?,
    ← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, h.secret ⟨i, hi⟩]

theorem Translation.inputRead (h : Translation l s t (input l) acc true 8 c ad es)
    (addr : ad.paddress.address.toNat = l.inputPA)
    (ram : ∀ j : Fin 8, BackedRam s (l.inputPA + j.val)) :
    Physical t ad 8 acc (readDesc (memOf s) false l.inputPA) := by
  rw [← h.inputWord, ← addr]
  apply physicalEight
  · rw [addr]; exact (ram 0).2
  · intro j; rw [addr]; exact (h.backed (ram j)).1

theorem Translation.codeRead {i : Nat} (h : Translation l s t (pc l i) acc true 4 c ad es)
    (addr : ad.paddress.address.toNat = l.codePA + 4 * i)
    (ram : ∀ j : Fin 4, BackedRam s (l.codePA + 4 * i + j.val)) :
    ∃ w, Physical t ad 4 acc w := by
  apply physicalFour
  · rw [addr]; exact (ram 0).2
  · intro j; rw [addr]; exact (h.backed (ram j)).1

end CertiFFI.Card.Rules.Release.CT
