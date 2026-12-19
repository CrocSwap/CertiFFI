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
# `Release.Export.TwoRunStore`: two-run rules for aligned GPR stores (D1634, D1678)

The full Grades single-step contract (`TwoRunStepFullP`) for the model's decoder on the three
unsigned-offset GPR stores (STR, STRB, STRH), for arbitrary operands, under `GcsInv` (shared with
the ALU, branch and load rules). The stored value may be secret. The input memory policy is
`pubMem`; the output memory policy is any `pubMem'` for which the premise `hwrite` holds. With
one output label for every address it must drop every byte any store could write: use
`TwoRunStoreIn` (only a static region `W` dropped) or its public-value rules instead.
The register policy is unchanged (a store writes no GPR). The level is the decoder
(`__DecodeA64` on one encoding), not the cycle.

Named premises, all hypotheses (none is an axiom):
* `hwrite : MemWritePair` (OPEN model obligation): a write at a public address of possibly
  different values, from low states, faults identically or succeeds in both runs with equal erased
  events, ending low at the output label. Its discharge needs the loads' translation/permission
  class (`TablesPublic`, `translationControlLocs` public), so the store rules will be ported to the
  state-invariant layer (`SLab`, as `SLoad`) when `SMemWritePair` is attacked;
* `hcall : CallsPair` for the form's calls (the stack-alignment exception), `hundef : UndefPair`;
* `hready : ReadyPub` (UserReady is decided by public registers);
* public: `FeatureImpl`, PC, the system access controls (`LdstKit.sysReads`, SP included) and the
  base register `Rn`.

Claim condition `CC-TR-UNKNOWN` (`Std.TwoRun.OraclePublic`): UNKNOWN values are chosen
independently of secret data (both runs draw from the same public choice state).
-/

public section
namespace CertiFFI.Card.Rules.Release.Export.TwoRunStore
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun CertiFFI.Grades
open IsaWitness.Forms IsaWitness.Forms.Impl IsaWitness.Forms.TwoRun IsaWitness.Release.TwoRun
open IsaWitness.Release.Export.FormsStepLoadStoreSingle
open CertiFFI.Card.Rules.Release.TwoRun (twoRunStepFullP_of_pair)
set_option autoImplicit false

-- The decoder-level two-run facts (`PairAt`, error case included) for any `storeUProg` form.
export IsaWitness.Forms.TwoRun (pair_storeU storeU_decode_pairG)

variable (pub : List Loc) (pubMem pubMem' : Nat → Prop) (hf : Loc.field .FeatureImpl ∈ pub)
  (hpc : Loc.field ._PC ∈ pub) (hsys : ∀ l ∈ Impl.LdstKit.sysReads, l ∈ pub)
  (hundef : UndefPair gradeEraseValue (gcsLab pub pubMem))
  (real : Type) [SailReal real] (pc : Int)
include hf hpc hsys hundef

/-- `StrImmU` (`STR` unsigned offset): `TwoRunStepFullP`; memory policy `pubMem` to `pubMem'`. -/
theorem strImmU_twoRunG
    (hwrite : MemWritePair gradeEraseValue (gcsLab pub pubMem) (gcsLab pub pubMem'))
    (hcall : CallsPair gradeEraseValue Forms.LoadStore.StrImmU.data.calls (gcsLab pub pubMem))
    (hready : ReadyPub pub (UserReady Forms.LoadStore.StrImmU.form))
    (x : Forms.LoadStore.StrImmU.Fields)
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t => UserReady Forms.LoadStore.StrImmU.form s ∧
        (__DecodeA64 (real := real) pc (Forms.LoadStore.StrImmU.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem' (fun s => GcsInv s.regs) :=
  twoRunStepFullP_of_pair (L := gcsLab pub pubMem) (Le := gcsLab pub pubMem)
    (L' := gcsLab pub pubMem') (fun _ h => h) hpc hready
    (fun _ _ hu hu' hs => storeU_decode_pairG Forms.LoadStore.StrImmU.data rfl step_StrImmU
      Forms.LoadStore.StrImmU.execSpec _ _ rfl (fun x => x.Rn) (fun x => x.Rt)
      (fun _ => ⟨_, _, rfl⟩) hf hsys hwrite (fun s s' h => hcall _ (by decide) s s' h)
      hundef real x hRn pc hu hu' hs)

/-- `StrbImmU` (`STRB` unsigned offset): `TwoRunStepFullP`; memory policy `pubMem` to `pubMem'`. -/
theorem strbImmU_twoRunG
    (hwrite : MemWritePair gradeEraseValue (gcsLab pub pubMem) (gcsLab pub pubMem'))
    (hcall : CallsPair gradeEraseValue Forms.LoadStore.StrbImmU.data.calls (gcsLab pub pubMem))
    (hready : ReadyPub pub (UserReady Forms.LoadStore.StrbImmU.form))
    (x : Forms.LoadStore.StrbImmU.Fields)
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t => UserReady Forms.LoadStore.StrbImmU.form s ∧
        (__DecodeA64 (real := real) pc (Forms.LoadStore.StrbImmU.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem' (fun s => GcsInv s.regs) :=
  twoRunStepFullP_of_pair (L := gcsLab pub pubMem) (Le := gcsLab pub pubMem)
    (L' := gcsLab pub pubMem') (fun _ h => h) hpc hready
    (fun _ _ hu hu' hs => storeU_decode_pairG Forms.LoadStore.StrbImmU.data rfl step_StrbImmU
      Forms.LoadStore.StrbImmU.execSpec _ _ rfl (fun x => x.Rn) (fun x => x.Rt)
      (fun _ => ⟨_, _, rfl⟩) hf hsys hwrite (fun s s' h => hcall _ (by decide) s s' h)
      hundef real x hRn pc hu hu' hs)

/-- `StrhImmU` (`STRH` unsigned offset): `TwoRunStepFullP`; memory policy `pubMem` to `pubMem'`. -/
theorem strhImmU_twoRunG
    (hwrite : MemWritePair gradeEraseValue (gcsLab pub pubMem) (gcsLab pub pubMem'))
    (hcall : CallsPair gradeEraseValue Forms.LoadStore.StrhImmU.data.calls (gcsLab pub pubMem))
    (hready : ReadyPub pub (UserReady Forms.LoadStore.StrhImmU.form))
    (x : Forms.LoadStore.StrhImmU.Fields)
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t => UserReady Forms.LoadStore.StrhImmU.form s ∧
        (__DecodeA64 (real := real) pc (Forms.LoadStore.StrhImmU.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem' (fun s => GcsInv s.regs) :=
  twoRunStepFullP_of_pair (L := gcsLab pub pubMem) (Le := gcsLab pub pubMem)
    (L' := gcsLab pub pubMem') (fun _ h => h) hpc hready
    (fun _ _ hu hu' hs => storeU_decode_pairG Forms.LoadStore.StrhImmU.data rfl step_StrhImmU
      Forms.LoadStore.StrhImmU.execSpec _ _ rfl (fun x => x.Rn) (fun x => x.Rt)
      (fun _ => ⟨_, _, rfl⟩) hf hsys hwrite (fun s s' h => hcall _ (by decide) s s' h)
      hundef real x hRn pc hu hu' hs)

end CertiFFI.Card.Rules.Release.Export.TwoRunStore
