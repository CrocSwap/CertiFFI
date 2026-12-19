/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformWalk
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformChip

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatform
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.ModelIface.Model
open IsaWitness.Chip IsaWitness.Chip.GB10
open CertiFFI.Programs.Signer.Function.Deploy
set_option autoImplicit false

/-- L38. Table pages include both ends of each actual descriptor read,
including fetches. Only writable data pages must avoid the table domain. -/
theorem dataAt {u : State} {ram : Nat → Prop} (memory : ModelRam u ram)
    (table : Nat → Prop)
    (total : ∀ va, (Translate.cfgAt u va).isSome)
    (walk : ∀ va c, Translate.cfgAt u va = some c → ∀ a : Translate.Access,
      ∀ d ∈ (Translate.translate c (Translate.memOf u) a va).reads,
        ∀ i < 8, ram (d + i) ∧ table (pageBase (d + i)))
    (pages : ∀ va c, Translate.cfgAt u va = some c → ∀ a : Translate.Access,
      a.fetch = false → ∀ alt ∈ (Translate.translate c (Translate.memOf u) a va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < 4096, ram (pageBase pa + i)) ∧ (a.write = true → ¬ table (pageBase pa)))
    (little : ∀ k, Translate.runVal (ArmFull.Functions.BigEndian k) u = some false) :
    DataMemoryBacked u := by
  refine ⟨total, ?_, ?_, ?_, little⟩
  · intro va c hc a _ d hd
    exact IsaWitness.Cycle.Export.ModelRam.descriptor memory (d := d)
      (fun i hi => (walk va c hc a d hd i hi).1)
  · intro va c hc a hf alt ha pa attrs ng gp ok
    exact IsaWitness.Cycle.Export.ModelRam.page memory (pa := pa)
      (pages va c hc a hf alt ha pa attrs ng gp ok).1
  · intro va c hc a hf hw alt ha pa attrs ng gp ok other c' hc' a' d hd
    have out := (pages va c hc a hf alt ha pa attrs ng gp ok).2 hw
    have inside := walk other c' hc' a' d hd
    exact ⟨fun eq => out (eq ▸ (inside 7 (by decide)).2),
           fun eq => out (eq ▸ (inside 0 (by decide)).2)⟩

/-- M supplies read/descriptor separation at this very reset state.
The processor match supplies the two fixed feature tests for stores. -/
theorem sysMemoryAt {s : State} (m : MatchesChipFull gb10 s.regs)
    (disjoint : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s))
    (alignment : Translate.runVal (ArmFull.Functions.AlignmentEnforced ()) (seeReset s) =
      some false)
    (data : DataMemoryBacked (seeReset s)) : SysCfgM s := by
  have mq := matchedAtReset (s := s) m
  exact ⟨disjoint, ⟨gb10Feat mq .FEAT_LSE2 true (fun i => by unfold core; split <;> rfl),
    gb10Feat mq .FEAT_MTE2 false (fun i => by unfold core; split <;> rfl), alignment⟩, data⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatform
