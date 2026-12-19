/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformWalk
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessMStart

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatform.WalkExample
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.ModelIface.Arch.L3A.Chain
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbSealWitnessM
open CertiFFI.Programs.Signer.Function.Deploy
set_option autoImplicit false

/-- Four table pages and the synthetic state’s single code page. -/
@[expose] def domain (a : Nat) : Prop := a < 0x4000 ∨ (0x20000 ≤ a ∧ a < 0x21000)

theorem memory : ModelRam stS domain where
  below a ha := by unfold domain at ha; omega
  ordinary a ha := (backed a ha).2
  present a ha := by
    have h := (backed a ha).1
    rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.isSome_getElem?_iff_mem] at h
    exact h

theorem descriptor {va : BitVec 64} {c : Translate.Cfg} (hc : Translate.cfgAt stS va = some c)
    (access : Translate.Access) {d : Nat}
    (hd : d ∈ (Translate.translate c (Translate.memOf stS) access va).reads) :
    ∀ i < 8, domain (d + i) := by
  intro i hi
  obtain ⟨l, hl, _, bound, _⟩ := chain_reads (layout va c hc) access va d hd
  unfold CertiFFI.Card.Tests.State.W11.tbM at bound
  exact .inl (by omega)

/-- The example covers every fetch walk, including the card's actual 35 starts. -/
theorem walks (base : BitVec 64) : FetchBacked base (seeReset stS) := by
  rw [seeReset_stS]
  exact walksAt (rx := fun _ => True) (fun _ _ => trivial)
    (fetchOn memory _ (fun _ _ _ hc _ hd => descriptor hc fetchAccess hd))

/-- The final whole descriptor in the first four pages is backed.
Moving it forward one byte leaves the declared RAM domain. -/
theorem edge :
    (∀ i < 8, BackedRam stS (0x3ff8 + i)) ∧ ¬ (∀ i < 8, domain (0x3ff9 + i)) := by
  refine ⟨IsaWitness.Cycle.Export.ModelRam.descriptor memory (d := 0x3ff8)
    (fun i hi => .inl (by omega)), ?_⟩
  intro h
  have bad := h 7 (by decide)
  unfold domain at bad
  omega

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatform.WalkExample
