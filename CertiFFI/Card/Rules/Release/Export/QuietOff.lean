/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.QuietEdscr
public import IsaWitness.ModelIface.Step.Export.DebugOffAgree

/-!
# The quiet PMU / SPE hooks keep `Debug.Off`

* `pmuEvent_keeps_off`: an `.ok` run of `PMUEvent ev` from a `Debug.Off` state ends `Debug.Off`
  (`ModelIface.Arch.QuietEdscr.pmuEvent_frame` and `pmuEvent_edscr`, then
  `Step.DebugOffAgree.debugOff_of_agree`; `offLocs` is `debugOffLocs` by `rfl`).
* `spePre_keeps_off`: the same for `SPEPreExecution` (`spePre_frame`: registers, memory, tags and
  events unchanged under `Debug.Off`).
-/

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std (State)

namespace CertiFFI.Card.Rules.Release.Export.QuietOff
set_option autoImplicit false

theorem offLocs_eq : IsaWitness.Std.Debug.Off.QuietEdscr.offLocs =
    IsaWitness.ModelIface.Step.DebugOffAgree.debugOffLocs := rfl

section off
variable [IsaWitness.ModelIface.ModelFacts.ForArch] [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]

/-- **`PMUEvent ev` keeps `Debug.Off`** (G2b): every `.ok` run, every path. -/
theorem pmuEvent_keeps_off (ev : BitVec 16) {s t : State} (off : IsaWitness.Std.Debug.Off s)
    (h : (PMUEvent ev : SailM Unit) s = .ok () t) : IsaWitness.Std.Debug.Off t := by
  obtain ⟨hag, hm, htg, hev⟩ := IsaWitness.ModelIface.Arch.QuietEdscr.pmuEvent_frame ev h
  obtain ⟨hde, htda, hst⟩ := IsaWitness.ModelIface.Arch.QuietEdscr.pmuEvent_edscr ev h
  rw [offLocs_eq] at hag
  exact IsaWitness.ModelIface.Step.DebugOffAgree.debugOff_of_agree off hm htg hev hag hde htda hst

/-- **`SPEPreExecution` keeps `Debug.Off`** (G2b). -/
theorem spePre_keeps_off {s t : State} (off : IsaWitness.Std.Debug.Off s)
    (h : (SPEPreExecution () : SailM Unit) s = .ok () t) : IsaWitness.Std.Debug.Off t := by
  obtain ⟨hr, hm, htg, hev⟩ := IsaWitness.ModelIface.Arch.QuietEdscr.spePre_frame off h
  obtain ⟨hde, htda, hst⟩ := IsaWitness.ModelIface.Arch.QuietEdscr.spePre_edscr h
  exact IsaWitness.ModelIface.Step.DebugOffAgree.debugOff_of_agree off hm htg hev
    (fun l _ => by rw [hr]; exact IsaWitness.Std.UserView.LocAlg.copy_self l s.regs)
    hde htda hst

end off

end CertiFFI.Card.Rules.Release.Export.QuietOff
