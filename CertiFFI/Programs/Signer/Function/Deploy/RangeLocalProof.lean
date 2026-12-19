/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Deploy.RegionExactProof

/-!
# CertiFFI.Programs.Signer.Function.Deploy.RangeLocalProof (D2592 M2/M6/M7 / L30, L33, L60)

Local `RangeOK` construction (independent of global `RegionExact`), plus negative controls
showing:
1. An unmapped lazy/demand-paged readable VMA in `k.regions` refutes global `RegionExact k s`,
   while local `RangeOK Rd Rx Rw s` remains independent of unrelated regions.
2. An unwritable byte in `Rw` refutes `RangeOK Rd Rx Rw s`.
3. For `cardWin b P F`, `Rw` is empty (`fun _ => False`), so `RangeOK.write` is discharged
   without any write-permission premise.
-/

public section
namespace CertiFFI.Programs.Signer.Function.Deploy
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

/-- **M7 / L30 (local `RangeOK`)**: constructs `RangeOK Rd Rx Rw s` directly from local
range-scoped facts without requiring global `RegionExact k s` over unrelated VMAs. -/
theorem rangeOK_local {Rd Rx Rw : VA → Prop} {s : State}
    (hleaf : ∀ va, Rd va ∨ Rx va ∨ Rw va → (el0ReadByte? (seeReset s) va).isSome →
      IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) va)
    (hwalks : FetchBackedOn Rx (seeReset s))
    (hread : ∀ va, Rd va ∨ Rx va ∨ Rw va → (el0ReadByte? s va).isSome)
    (hfetch : ∀ va, Rx va → (el0FetchPA? s va).isSome)
    (hwrite : ∀ va, Rw va → (IsaWitness.Std.Leak.el0WritePA? s va).isSome) :
    RangeOK Rd Rx Rw s :=
  ⟨hleaf, hwalks, hread, hfetch, hwrite⟩

/-- **M7 / L30 (`cardWin` specialization)**: for `cardWin b P F`, `Rw` is empty, so `RangeOK`
reduces to `leaf`, `walks`, `read`, and `fetch` over `Rd` and `Rx`. -/
theorem rangeOK_cardWin {b : VA} {P : CertiFFI.Abi.ProgramFacts} {F : VA → Prop} {s : State}
    (hleaf : ∀ va, (cardWin b P F).Rd (userSide s) va ∨ (cardWin b P F).Rx (userSide s) va →
      (el0ReadByte? (seeReset s) va).isSome →
      IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) va)
    (hwalks : FetchBackedOn ((cardWin b P F).Rx (userSide s)) (seeReset s))
    (hread : ∀ va, (cardWin b P F).Rd (userSide s) va ∨ (cardWin b P F).Rx (userSide s) va →
      (el0ReadByte? s va).isSome)
    (hfetch : ∀ va, (cardWin b P F).Rx (userSide s) va → (el0FetchPA? s va).isSome) :
    RangeOK ((cardWin b P F).Rd (userSide s)) ((cardWin b P F).Rx (userSide s))
      ((cardWin b P F).Rw (userSide s)) s :=
  rangeOK_local
    (fun va h hr => hleaf va (h.imp_right fun h' => h'.resolve_right id) hr)
    hwalks
    (fun va h => hread va (h.imp_right fun h' => h'.resolve_right id))
    hfetch
    (fun _ h => False.elim h)

/-- Negative control (M2/M6 / L33): any readable VMA byte in `k.regions` that is not currently
EL0-readable at `s` (e.g. an untouched lazy/demand-paged mapping) refutes global
`RegionExact k s`. -/
theorem regionExact_refuted_by_unmapped_read {k : OSWitness.Linux.LinuxK} {s : State}
    {va : VA} {r : Region}
    (hreg : k.regions va = some r) (hperm : r.perms.read = true)
    (hnone : el0ReadByte? s va = none) :
    ¬ RegionExact k s := by
  intro hX
  have hsome := ((hX va r hreg).1 hperm).1
  rw [hnone] at hsome
  cases hsome

/-- Negative control (M7 / L30): a byte in `Rw` with `el0WritePA? s va = none` refutes
`RangeOK Rd Rx Rw s`. -/
theorem rangeOK_refuted_by_unwritable {Rd Rx Rw : VA → Prop} {s : State} {va : VA}
    (hrw : Rw va) (hnone : IsaWitness.Std.Leak.el0WritePA? s va = none) :
    ¬ RangeOK Rd Rx Rw s := by
  intro hR
  have hsome := hR.write va hrw
  rw [hnone] at hsome
  cases hsome

/-- Negative control (M7 / L30): a byte in `Rx` with `el0FetchPA? s va = none` refutes
`RangeOK Rd Rx Rw s`. -/
theorem rangeOK_refuted_by_unfetchable {Rd Rx Rw : VA → Prop} {s : State} {va : VA}
    (hrx : Rx va) (hnone : el0FetchPA? s va = none) :
    ¬ RangeOK Rd Rx Rw s := by
  intro hR
  have hsome := hR.fetch va hrx
  rw [hnone] at hsome
  cases hsome

end CertiFFI.Programs.Signer.Function.Deploy
