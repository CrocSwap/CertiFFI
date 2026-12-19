/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.Bridge
public import IsaWitness.Forms.Export.InstructionFacts.TwoRun.SAluShift
public import IsaWitness.Forms.Export.InstructionFacts.TwoRun.Witness
public import IsaWitness.Release.Export.TwoRunMemPolicy
public import IsaWitness.ModelIface.Core.Export.TwoRunFacts
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.Release.Export.FormsStepLoadStoreSingle

/-!
# `Release.Export.TwoRunLoadG`: two-run rules for aligned GPR loads under `GcsInv` (D1634)

As `Release.Export.TwoRunLoad`, with invariant `GcsInv` (BTYPE clear; SPE, BRBE and GCS not
implemented: a named configuration premise in the invariant), the invariant of the branch and ALU
rules (`TwoRunBranchGcs`, `TwoRunAddSubImmG`), so all three classes chain under one invariant.

The full Grades single-step contract (`TwoRunStepFullP`) for the model's decoder on the six
unsigned-offset GPR loads (LDR, LDRB, LDRH, LDRSB, LDRSH, LDRSW), for arbitrary operands. The loaded
value may be secret: `Rt` leaves the output policy. The level is the decoder (`__DecodeA64` on one
encoding), not the fetch-decode cycle.

Named premises, all hypotheses (none is an axiom):
* `hread : MemReadPair` (OPEN model obligation): a read at a public address from low states faults
  identically or succeeds in both runs with equal erased events, keeping the label. Alignment,
  release walk controls and GCS state are the caller's, through the label's invariant and policy;
* `hcall : CallsPair` for the form's calls (the stack-alignment exception), `hundef : UndefPair`;
* `hready : ReadyPub` (UserReady is decided by public registers);
* public: `FeatureImpl`, PC, the system access controls (`LdstKit.sysReads`, SP included) and the
  base register `Rn`.

Claim condition `CC-TR-UNKNOWN` (`Std.TwoRun.OraclePublic`): UNKNOWN values are chosen
independently of secret data (both runs draw from the same public choice state).
-/

public section
namespace CertiFFI.Card.Rules.Release.Export.TwoRunLoadG
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun CertiFFI.Grades
open IsaWitness.Forms IsaWitness.Forms.Impl IsaWitness.Forms.TwoRun IsaWitness.Release.TwoRun
open IsaWitness.Release.Export.FormsStepLoadStoreSingle
open CertiFFI.Card.Rules.Release.TwoRun (twoRunStepFullP_of_pair)
set_option autoImplicit false

-- The decoder-level two-run fact (`PairAt`, error case included) for any `loadUProg` form.
export IsaWitness.Forms.TwoRun (loadU_decode_pairG)

variable (pub : List Loc) (pubMem : Nat → Prop) (hf : Loc.field .FeatureImpl ∈ pub)
  (hpc : Loc.field ._PC ∈ pub) (hsys : ∀ l ∈ Impl.LdstKit.sysReads, l ∈ pub)
  (hundef : UndefPair gradeEraseValue (gcsLab pub pubMem))
  (real : Type) [SailReal real] (pc : Int)
include hf hpc hsys hundef

/-- `LdrImmU` (`LDR*` unsigned offset): `TwoRunStepFullP`; `Rt` leaves the label. -/
theorem ldrImmU_twoRunG (hread : MemReadPair gradeEraseValue (gcsLab pub pubMem))
    (hcall : CallsPair gradeEraseValue Forms.LoadStore.LdrImmU.data.calls (gcsLab pub pubMem))
    (hready : ReadyPub pub (UserReady Forms.LoadStore.LdrImmU.form))
    (x : Forms.LoadStore.LdrImmU.Fields)
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t => UserReady Forms.LoadStore.LdrImmU.form s ∧
        (__DecodeA64 (real := real) pc (Forms.LoadStore.LdrImmU.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem ((gcsLab pub pubMem).drop (Impl.LdstKit.xFp x.Rt)).pub pubMem
      (fun s => GcsInv s.regs) :=
  twoRunStepFullP_of_pair (L := gcsLab pub pubMem) (Le := gcsLab pub pubMem)
    (L' := (gcsLab pub pubMem).drop (Impl.LdstKit.xFp x.Rt)) (fun _ h => h) (pc_pub_xFpG hpc _)
    hready
    (fun _ _ hu hu' hs => loadU_decode_pairG Forms.LoadStore.LdrImmU.data rfl step_LdrImmU
      Forms.LoadStore.LdrImmU.execSpec _ _ rfl (fun x => x.Rn) (fun x => x.Rt)
      (fun _ => ⟨_, _, _, _, rfl⟩) hf hsys hread (fun s s' h => hcall _ (by decide) s s' h)
      hundef real x hRn pc hu hu' hs)

/-- `LdrbImmU` (`LDR*` unsigned offset): `TwoRunStepFullP`; `Rt` leaves the label. -/
theorem ldrbImmU_twoRunG (hread : MemReadPair gradeEraseValue (gcsLab pub pubMem))
    (hcall : CallsPair gradeEraseValue Forms.LoadStore.LdrbImmU.data.calls (gcsLab pub pubMem))
    (hready : ReadyPub pub (UserReady Forms.LoadStore.LdrbImmU.form))
    (x : Forms.LoadStore.LdrbImmU.Fields)
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t => UserReady Forms.LoadStore.LdrbImmU.form s ∧
        (__DecodeA64 (real := real) pc (Forms.LoadStore.LdrbImmU.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem ((gcsLab pub pubMem).drop (Impl.LdstKit.xFp x.Rt)).pub pubMem
      (fun s => GcsInv s.regs) :=
  twoRunStepFullP_of_pair (L := gcsLab pub pubMem) (Le := gcsLab pub pubMem)
    (L' := (gcsLab pub pubMem).drop (Impl.LdstKit.xFp x.Rt)) (fun _ h => h) (pc_pub_xFpG hpc _)
    hready
    (fun _ _ hu hu' hs => loadU_decode_pairG Forms.LoadStore.LdrbImmU.data rfl step_LdrbImmU
      Forms.LoadStore.LdrbImmU.execSpec _ _ rfl (fun x => x.Rn) (fun x => x.Rt)
      (fun _ => ⟨_, _, _, _, rfl⟩) hf hsys hread (fun s s' h => hcall _ (by decide) s s' h)
      hundef real x hRn pc hu hu' hs)

/-- `LdrhImmU` (`LDR*` unsigned offset): `TwoRunStepFullP`; `Rt` leaves the label. -/
theorem ldrhImmU_twoRunG (hread : MemReadPair gradeEraseValue (gcsLab pub pubMem))
    (hcall : CallsPair gradeEraseValue Forms.LoadStore.LdrhImmU.data.calls (gcsLab pub pubMem))
    (hready : ReadyPub pub (UserReady Forms.LoadStore.LdrhImmU.form))
    (x : Forms.LoadStore.LdrhImmU.Fields)
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t => UserReady Forms.LoadStore.LdrhImmU.form s ∧
        (__DecodeA64 (real := real) pc (Forms.LoadStore.LdrhImmU.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem ((gcsLab pub pubMem).drop (Impl.LdstKit.xFp x.Rt)).pub pubMem
      (fun s => GcsInv s.regs) :=
  twoRunStepFullP_of_pair (L := gcsLab pub pubMem) (Le := gcsLab pub pubMem)
    (L' := (gcsLab pub pubMem).drop (Impl.LdstKit.xFp x.Rt)) (fun _ h => h) (pc_pub_xFpG hpc _)
    hready
    (fun _ _ hu hu' hs => loadU_decode_pairG Forms.LoadStore.LdrhImmU.data rfl step_LdrhImmU
      Forms.LoadStore.LdrhImmU.execSpec _ _ rfl (fun x => x.Rn) (fun x => x.Rt)
      (fun _ => ⟨_, _, _, _, rfl⟩) hf hsys hread (fun s s' h => hcall _ (by decide) s s' h)
      hundef real x hRn pc hu hu' hs)

/-- `LdrsbImmU` (`LDR*` unsigned offset): `TwoRunStepFullP`; `Rt` leaves the label. -/
theorem ldrsbImmU_twoRunG (hread : MemReadPair gradeEraseValue (gcsLab pub pubMem))
    (hcall : CallsPair gradeEraseValue Forms.LoadStore.LdrsbImmU.data.calls (gcsLab pub pubMem))
    (hready : ReadyPub pub (UserReady Forms.LoadStore.LdrsbImmU.form))
    (x : Forms.LoadStore.LdrsbImmU.Fields)
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t => UserReady Forms.LoadStore.LdrsbImmU.form s ∧
        (__DecodeA64 (real := real) pc (Forms.LoadStore.LdrsbImmU.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem ((gcsLab pub pubMem).drop (Impl.LdstKit.xFp x.Rt)).pub pubMem
      (fun s => GcsInv s.regs) :=
  twoRunStepFullP_of_pair (L := gcsLab pub pubMem) (Le := gcsLab pub pubMem)
    (L' := (gcsLab pub pubMem).drop (Impl.LdstKit.xFp x.Rt)) (fun _ h => h) (pc_pub_xFpG hpc _)
    hready
    (fun _ _ hu hu' hs => loadU_decode_pairG Forms.LoadStore.LdrsbImmU.data rfl step_LdrsbImmU
      Forms.LoadStore.LdrsbImmU.execSpec _ _ rfl (fun x => x.Rn) (fun x => x.Rt)
      (fun _ => ⟨_, _, _, _, rfl⟩) hf hsys hread (fun s s' h => hcall _ (by decide) s s' h)
      hundef real x hRn pc hu hu' hs)

/-- `LdrshImmU` (`LDR*` unsigned offset): `TwoRunStepFullP`; `Rt` leaves the label. -/
theorem ldrshImmU_twoRunG (hread : MemReadPair gradeEraseValue (gcsLab pub pubMem))
    (hcall : CallsPair gradeEraseValue Forms.LoadStore.LdrshImmU.data.calls (gcsLab pub pubMem))
    (hready : ReadyPub pub (UserReady Forms.LoadStore.LdrshImmU.form))
    (x : Forms.LoadStore.LdrshImmU.Fields)
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t => UserReady Forms.LoadStore.LdrshImmU.form s ∧
        (__DecodeA64 (real := real) pc (Forms.LoadStore.LdrshImmU.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem ((gcsLab pub pubMem).drop (Impl.LdstKit.xFp x.Rt)).pub pubMem
      (fun s => GcsInv s.regs) :=
  twoRunStepFullP_of_pair (L := gcsLab pub pubMem) (Le := gcsLab pub pubMem)
    (L' := (gcsLab pub pubMem).drop (Impl.LdstKit.xFp x.Rt)) (fun _ h => h) (pc_pub_xFpG hpc _)
    hready
    (fun _ _ hu hu' hs => loadU_decode_pairG Forms.LoadStore.LdrshImmU.data rfl step_LdrshImmU
      Forms.LoadStore.LdrshImmU.execSpec _ _ rfl (fun x => x.Rn) (fun x => x.Rt)
      (fun _ => ⟨_, _, _, _, rfl⟩) hf hsys hread (fun s s' h => hcall _ (by decide) s s' h)
      hundef real x hRn pc hu hu' hs)

/-- `LdrswImmU` (`LDR*` unsigned offset): `TwoRunStepFullP`; `Rt` leaves the label. -/
theorem ldrswImmU_twoRunG (hread : MemReadPair gradeEraseValue (gcsLab pub pubMem))
    (hcall : CallsPair gradeEraseValue Forms.LoadStore.LdrswImmU.data.calls (gcsLab pub pubMem))
    (hready : ReadyPub pub (UserReady Forms.LoadStore.LdrswImmU.form))
    (x : Forms.LoadStore.LdrswImmU.Fields)
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t => UserReady Forms.LoadStore.LdrswImmU.form s ∧
        (__DecodeA64 (real := real) pc (Forms.LoadStore.LdrswImmU.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem ((gcsLab pub pubMem).drop (Impl.LdstKit.xFp x.Rt)).pub pubMem
      (fun s => GcsInv s.regs) :=
  twoRunStepFullP_of_pair (L := gcsLab pub pubMem) (Le := gcsLab pub pubMem)
    (L' := (gcsLab pub pubMem).drop (Impl.LdstKit.xFp x.Rt)) (fun _ h => h) (pc_pub_xFpG hpc _)
    hready
    (fun _ _ hu hu' hs => loadU_decode_pairG Forms.LoadStore.LdrswImmU.data rfl step_LdrswImmU
      Forms.LoadStore.LdrswImmU.execSpec _ _ rfl (fun x => x.Rn) (fun x => x.Rt)
      (fun _ => ⟨_, _, _, _, rfl⟩) hf hsys hread (fun s s' h => hcall _ (by decide) s s' h)
      hundef real x hRn pc hu hu' hs)

end CertiFFI.Card.Rules.Release.Export.TwoRunLoadG
