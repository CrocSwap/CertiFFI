/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Handlers
public import CertiFFI.Card.Interrupt.Config

/-! A fetch may touch page tables. The byte backing a translated
data access is disjoint from those updates. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Machine OSWitness.Linux OSWitness.Standard
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open IsaWitness.Std (State)
open IsaWitness.Std.Translate IsaWitness.Std.Cycle
open IsaWitness.Release.Export.TwoRunCallProfile
set_option autoImplicit false

variable {P : VA → Prop} {l : LinuxK} {s a : State} {c : Cfg}

/-- The same configuration and descriptor hypotheses serve every
permitted call. Only the backing of translated addresses is needed. -/
theorem callFactsOfInput (h : InputFrame s a) (y : EntryY.AccessOK (TagClosed P) l s)
    (upper : UpperBlocked s) (controls : Controls a c)
    (backedData : DataMemoryBacked a) {pc : VA} (cfg : cfgAt a pc = some c)
    (low : pc.getLsbD 55 = false) : CallFacts P a c := by
  have backed (v : VA) (hv : TagClosed P v) (q : Nat) (tr : translated s v q) :
      BackedRam a q := by
    obtain ⟨ram,_⟩ := y.ram v q hv tr
    exact ⟨by rw [h.dataByte v q (upper.low tr) tr]; exact ram.1,ram.2⟩
  refine CallFacts.ofBacked controls (h.walks.tables y.tables) backedData cfg low ?_ ?_
  · intro v hv i hi q read
    have zero : i = 0 := by omega
    subst i
    rw [h.walks.read] at read
    exact backed v hv q (.inl (by simpa using read))
  · intro v hv i hi q write
    have zero : i = 0 := by omega
    subst i
    rw [h.walks.write] at write
    exact backed v hv q (.inr (.inl (by simpa using write)))

end CertiFFI.Card.Interrupt
end
