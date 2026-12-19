/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Deploy.Contract
public import CertiFFI.Card.Bridge.Cycle.EntryRam

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatform
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open CertiFFI.Programs.Signer.Function.Deploy
set_option autoImplicit false

/-- L06. Cover the actual descriptor reads, including reads on unsuccessful
translation paths. The RAM domain is independent of the result of a lookup. -/
theorem fetchOn {u : State} {ram : Nat → Prop} (memory : ModelRam u ram)
    (rx : BitVec 64 → Prop)
    (walk : ∀ va, rx va → ∀ c, Translate.cfgAt u va = some c →
      ∀ d ∈ (Translate.translate c (Translate.memOf u) fetchAccess va).reads,
        ∀ i < 8, ram (d + i)) :
    FetchBackedOn rx u := by
  intro va hva c hc d hd
  exact IsaWitness.Cycle.Export.ModelRam.descriptor memory (d := d) (walk va hva c hc d hd)

/-- B33 walks only. The 35 instruction starts are a subset of the
140-byte fetch range. This projects no translation success or residency. -/
theorem walksAt {base : BitVec 64} {u : State} {rx : BitVec 64 → Prop}
    (bytes : ∀ j : Nat, j < 140 → rx (base + BitVec.ofNat 64 j))
    (backed : FetchBackedOn rx u) : FetchBacked base u := by
  intro j hj
  exact backed _ (bytes (4 * j) (by omega))

/-- A missing byte cannot be repaired by a default value in memOf. -/
theorem missingTail {u : State} {rx : BitVec 64 → Prop}
    {va : BitVec 64} (hv : rx va) {c : Translate.Cfg} (hc : Translate.cfgAt u va = some c)
    {d : Nat} (hd : d ∈ (Translate.translate c (Translate.memOf u) fetchAccess va).reads)
    (absent : u.mem.get? (d + 7) = none) : ¬ FetchBackedOn rx u := by
  intro backed
  have present := (backed va hv c hc d hd 7 (by decide)).1
  rw [absent] at present
  cases present

/-- Exclude a device byte even when the memory map contains a value. -/
theorem deviceByte {u : State} {ram : Nat → Prop} (memory : ModelRam u ram)
    {a : Nat} (mmio : Translate.isMMIO a = true) : ¬ ram a :=
  fun member => Bool.noConfusion (mmio.symm.trans (memory.ordinary a member))

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatform
