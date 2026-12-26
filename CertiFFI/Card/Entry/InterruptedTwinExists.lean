/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.InterruptedTwinPlaces
public import CertiFFI.Card.Entry.InterruptedTwinPresence

/-! A real start has a twin. No declared page needs to be present in the real start. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.Interrupted.TwinPlan
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate TwinKeys
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Entry
open CertiFFI.Card.Rules.Release.Export KitMem
set_option autoImplicit false

/-- The pages are the numbers in `ps`. `w`, `x` and `gp` say which of them may be written, executed, and carry the mark
for branch targets. -/
theorem twin_exists {P : VA → Prop} {k : LinuxK} {s : State} {r : Launch} {E : Env} {pc : VA} {wd : BitVec 32} {c : Cfg}
    {ps : List Nat} {kind : Nat} {w x gp : Nat → Bool}
    (entry : Entry P k s) (poised : Poised s) (here : s.regs._PC = pc) (first : E.code pc wd)
    (geometry : Geometry c) (settings : Open c kind) (eight : kind < 8) (table : StartTable c)
    (small : ∀ n ∈ ps, n < 2 ^ (c.iaBits - granuleBits c.tgx))
    (room : 2 ^ 32 + (8 * ps.length + 1) * 2 ^ granuleBits c.tgx ≤ 2 ^ min 48 c.oaBits)
    (real : ∀ A, Real (TagClosed P) k s (places c ps A kind w x gp))
    (code : ∀ p w', E.code p w' → WordThere (TagClosed P) k s
      (fun v => (if c.wxn && w (pageNo c v) && x (pageNo c v) then false else x (pageNo c v)) && !v.getLsbD 55) p w') :
    ∃ t, At E pc t ∧ Twin r P k t s ∧ Present (TagClosed P) k s t (writable c w) (executable c w x) := by
  obtain ⟨A, z⟩ := zone_exists c ps room
  have b := built (places_good (w := w) (x := x) (gp := gp) z table eight small) geometry settings
    (places_roomy z table) (real A)
  have at' := b.at entry poised here first code
  exact ⟨_, at', b.twin entry at', b.present (entry.beforeFetch (r := r) poised).2.2⟩

end CertiFFI.Card.Entry.Interrupted.TwinPlan
end
