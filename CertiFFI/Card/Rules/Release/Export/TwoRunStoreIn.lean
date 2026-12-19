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
# `Release.Export.TwoRunStoreIn`: GPR stores that keep unrelated memory public (D1634, D1678)

`TwoRunStepFullP` for STR, STRB, STRH (unsigned offset) under `GcsInv`, in two forms:
* `*_twoRunIn`: the stored value may be secret; the output memory policy is `pubMem` minus a
  static region `W` the caller names (the buffer or stack frame the store targets). Premise
  `hwrite : MemWritePairIn` (OPEN; DEGENERATE as stated: it quantifies over every virtual
  address, so `W` must cover all EL0-writable memory. The targeted form comes with the port to the
  state-invariant layer).
* `*_twoRunPubVal`: `Rt` public; the memory policy is unchanged. Premise `hwrite :
  MemWritePairEq` (OPEN).
Other premises as `TwoRunStore`: `CallsPair` (stack-alignment exception), `UndefPair`,
`ReadyPub`; public `FeatureImpl`, PC, `LdstKit.sysReads`, `Rn`. The write premises need the
loads' translation class (`TablesPublic`) to be discharged, on the state-invariant layer. Decoder
level, not the cycle.

Claim condition `CC-TR-UNKNOWN` (`Std.TwoRun.OraclePublic`): UNKNOWN values are chosen
independently of secret data (both runs draw from the same public choice state).
-/

public section
namespace CertiFFI.Card.Rules.Release.Export.TwoRunStoreIn
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun CertiFFI.Grades
open IsaWitness.Forms IsaWitness.Forms.Impl IsaWitness.Forms.TwoRun IsaWitness.Release.TwoRun
open IsaWitness.Release.Export.FormsStepLoadStoreSingle
open CertiFFI.Card.Rules.Release.TwoRun (twoRunStepFullP_of_pair)
set_option autoImplicit false

export IsaWitness.Forms.TwoRun (labDropMem MemWritePairIn MemWritePairEq pair_storeU_pubVal
  storeU_decode_pairG_pubVal)

variable (pub : List Loc) (pubMem : Nat → Prop) (hf : Loc.field .FeatureImpl ∈ pub)
  (hpc : Loc.field ._PC ∈ pub) (hsys : ∀ l ∈ Impl.LdstKit.sysReads, l ∈ pub)
  (hundef : UndefPair gradeEraseValue (gcsLab pub pubMem))
  (real : Type) [SailReal real] (pc : Int)
include hf hpc hsys hundef

/-- `StrImmU` (`STR`): `TwoRunStepFullP`; memory policy `pubMem` minus the region `W`. -/
theorem strImmU_twoRunIn (W : Nat → Prop)
    (hwrite : MemWritePairIn gradeEraseValue (gcsLab pub pubMem) W)
    (hcall : CallsPair gradeEraseValue Forms.LoadStore.StrImmU.data.calls (gcsLab pub pubMem))
    (hready : ReadyPub pub (UserReady Forms.LoadStore.StrImmU.form))
    (x : Forms.LoadStore.StrImmU.Fields)
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t => UserReady Forms.LoadStore.StrImmU.form s ∧
        (__DecodeA64 (real := real) pc (Forms.LoadStore.StrImmU.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub (fun pa => pubMem pa ∧ ¬ W pa) (fun s => GcsInv s.regs) :=
  twoRunStepFullP_of_pair (L := gcsLab pub pubMem) (Le := gcsLab pub pubMem)
    (L' := gcsLab pub (fun pa => pubMem pa ∧ ¬ W pa)) (fun _ h => h) hpc hready
    (fun _ _ hu hu' hs => storeU_decode_pairG Forms.LoadStore.StrImmU.data rfl step_StrImmU
      Forms.LoadStore.StrImmU.execSpec _ _ rfl (fun x => x.Rn) (fun x => x.Rt)
      (fun _ => ⟨_, _, rfl⟩) hf hsys hwrite (fun s s' h => hcall _ (by decide) s s' h)
      hundef real x hRn pc hu hu' hs)

/-- `StrImmU` (`STR`) with `Rt` public: `TwoRunStepFullP`; memory policy unchanged. -/
theorem strImmU_twoRunPubVal (hwrite : MemWritePairEq gradeEraseValue (gcsLab pub pubMem))
    (hcall : CallsPair gradeEraseValue Forms.LoadStore.StrImmU.data.calls (gcsLab pub pubMem))
    (hready : ReadyPub pub (UserReady Forms.LoadStore.StrImmU.form))
    (x : Forms.LoadStore.StrImmU.Fields)
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub)
    (hRt : ∀ hn : x.Rt.toNat < 31, Loc.gpr ⟨x.Rt.toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t => UserReady Forms.LoadStore.StrImmU.form s ∧
        (__DecodeA64 (real := real) pc (Forms.LoadStore.StrImmU.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem (fun s => GcsInv s.regs) :=
  twoRunStepFullP_of_pair (L := gcsLab pub pubMem) (Le := gcsLab pub pubMem)
    (L' := gcsLab pub pubMem) (fun _ h => h) hpc hready
    (fun _ _ hu hu' hs => storeU_decode_pairG_pubVal Forms.LoadStore.StrImmU.data rfl step_StrImmU
      Forms.LoadStore.StrImmU.execSpec _ _ rfl (fun x => x.Rn) (fun x => x.Rt)
      (fun _ => ⟨_, _, rfl⟩) hf hsys hwrite (fun s s' h => hcall _ (by decide) s s' h)
      hundef real x hRn hRt pc hu hu' hs)

/-- `StrbImmU` (`STRB`): `TwoRunStepFullP`; memory policy `pubMem` minus the region `W`. -/
theorem strbImmU_twoRunIn (W : Nat → Prop)
    (hwrite : MemWritePairIn gradeEraseValue (gcsLab pub pubMem) W)
    (hcall : CallsPair gradeEraseValue Forms.LoadStore.StrbImmU.data.calls (gcsLab pub pubMem))
    (hready : ReadyPub pub (UserReady Forms.LoadStore.StrbImmU.form))
    (x : Forms.LoadStore.StrbImmU.Fields)
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t => UserReady Forms.LoadStore.StrbImmU.form s ∧
        (__DecodeA64 (real := real) pc (Forms.LoadStore.StrbImmU.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub (fun pa => pubMem pa ∧ ¬ W pa) (fun s => GcsInv s.regs) :=
  twoRunStepFullP_of_pair (L := gcsLab pub pubMem) (Le := gcsLab pub pubMem)
    (L' := gcsLab pub (fun pa => pubMem pa ∧ ¬ W pa)) (fun _ h => h) hpc hready
    (fun _ _ hu hu' hs => storeU_decode_pairG Forms.LoadStore.StrbImmU.data rfl step_StrbImmU
      Forms.LoadStore.StrbImmU.execSpec _ _ rfl (fun x => x.Rn) (fun x => x.Rt)
      (fun _ => ⟨_, _, rfl⟩) hf hsys hwrite (fun s s' h => hcall _ (by decide) s s' h)
      hundef real x hRn pc hu hu' hs)

/-- `StrbImmU` (`STRB`) with `Rt` public: `TwoRunStepFullP`; memory policy unchanged. -/
theorem strbImmU_twoRunPubVal (hwrite : MemWritePairEq gradeEraseValue (gcsLab pub pubMem))
    (hcall : CallsPair gradeEraseValue Forms.LoadStore.StrbImmU.data.calls (gcsLab pub pubMem))
    (hready : ReadyPub pub (UserReady Forms.LoadStore.StrbImmU.form))
    (x : Forms.LoadStore.StrbImmU.Fields)
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub)
    (hRt : ∀ hn : x.Rt.toNat < 31, Loc.gpr ⟨x.Rt.toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t => UserReady Forms.LoadStore.StrbImmU.form s ∧
        (__DecodeA64 (real := real) pc (Forms.LoadStore.StrbImmU.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem (fun s => GcsInv s.regs) :=
  twoRunStepFullP_of_pair (L := gcsLab pub pubMem) (Le := gcsLab pub pubMem)
    (L' := gcsLab pub pubMem) (fun _ h => h) hpc hready
    (fun _ _ hu hu' hs => storeU_decode_pairG_pubVal Forms.LoadStore.StrbImmU.data rfl step_StrbImmU
      Forms.LoadStore.StrbImmU.execSpec _ _ rfl (fun x => x.Rn) (fun x => x.Rt)
      (fun _ => ⟨_, _, rfl⟩) hf hsys hwrite (fun s s' h => hcall _ (by decide) s s' h)
      hundef real x hRn hRt pc hu hu' hs)

/-- `StrhImmU` (`STRH`): `TwoRunStepFullP`; memory policy `pubMem` minus the region `W`. -/
theorem strhImmU_twoRunIn (W : Nat → Prop)
    (hwrite : MemWritePairIn gradeEraseValue (gcsLab pub pubMem) W)
    (hcall : CallsPair gradeEraseValue Forms.LoadStore.StrhImmU.data.calls (gcsLab pub pubMem))
    (hready : ReadyPub pub (UserReady Forms.LoadStore.StrhImmU.form))
    (x : Forms.LoadStore.StrhImmU.Fields)
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t => UserReady Forms.LoadStore.StrhImmU.form s ∧
        (__DecodeA64 (real := real) pc (Forms.LoadStore.StrhImmU.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub (fun pa => pubMem pa ∧ ¬ W pa) (fun s => GcsInv s.regs) :=
  twoRunStepFullP_of_pair (L := gcsLab pub pubMem) (Le := gcsLab pub pubMem)
    (L' := gcsLab pub (fun pa => pubMem pa ∧ ¬ W pa)) (fun _ h => h) hpc hready
    (fun _ _ hu hu' hs => storeU_decode_pairG Forms.LoadStore.StrhImmU.data rfl step_StrhImmU
      Forms.LoadStore.StrhImmU.execSpec _ _ rfl (fun x => x.Rn) (fun x => x.Rt)
      (fun _ => ⟨_, _, rfl⟩) hf hsys hwrite (fun s s' h => hcall _ (by decide) s s' h)
      hundef real x hRn pc hu hu' hs)

/-- `StrhImmU` (`STRH`) with `Rt` public: `TwoRunStepFullP`; memory policy unchanged. -/
theorem strhImmU_twoRunPubVal (hwrite : MemWritePairEq gradeEraseValue (gcsLab pub pubMem))
    (hcall : CallsPair gradeEraseValue Forms.LoadStore.StrhImmU.data.calls (gcsLab pub pubMem))
    (hready : ReadyPub pub (UserReady Forms.LoadStore.StrhImmU.form))
    (x : Forms.LoadStore.StrhImmU.Fields)
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub)
    (hRt : ∀ hn : x.Rt.toNat < 31, Loc.gpr ⟨x.Rt.toNat, hn⟩ ∈ pub) :
    TwoRunStepFullP (fun s t => UserReady Forms.LoadStore.StrhImmU.form s ∧
        (__DecodeA64 (real := real) pc (Forms.LoadStore.StrhImmU.data.encode x) : SailM Unit) s =
          .ok () t)
      pub pubMem pub pubMem (fun s => GcsInv s.regs) :=
  twoRunStepFullP_of_pair (L := gcsLab pub pubMem) (Le := gcsLab pub pubMem)
    (L' := gcsLab pub pubMem) (fun _ h => h) hpc hready
    (fun _ _ hu hu' hs => storeU_decode_pairG_pubVal Forms.LoadStore.StrhImmU.data rfl step_StrhImmU
      Forms.LoadStore.StrhImmU.execSpec _ _ rfl (fun x => x.Rn) (fun x => x.Rt)
      (fun _ => ⟨_, _, rfl⟩) hf hsys hwrite (fun s s' h => hcall _ (by decide) s s' h)
      hundef real x hRn hRt pc hu hu' hs)

end CertiFFI.Card.Rules.Release.Export.TwoRunStoreIn
