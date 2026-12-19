/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.ProfileData

@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.LdstKit
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects IsaWitness.Cycle.Proof.User.Faults CertiFFI.Card.Execution.Proof.Faults
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry
namespace CertiFFI.Card.Execution.Release.Export.Profile
set_option autoImplicit false

open IsaWitness.Forms.Impl.LdstKit.ExclStoreCU IsaWitness.Forms.Impl.LdstKit.ExclPair
open IsaWitness.Forms.Impl.Forms.LoadStore.Exclusive
open IsaWitness.Std.Mem

namespace ProfileOrder

theorem descriptor (f : AccessDescriptor → Regs → AccessDescriptor) {k : AccessDescriptor → Prog}
    (h : ∀ a, ProfileOrder (k a)) : ProfileOrder (accDescProg f k) :=
  choice fun _ => skip (peek h)

theorem exBase (rn : BitVec 5) (unknown : Bool) {k : BitVec 64 → Prog}
    (h : ∀ a, ProfileOrder (k a)) : ProfileOrder (exclBaseProg rn unknown k) := by
  unfold exclBaseProg
  split
  · exact base rn h
  split
  · exact choice h
  · exact base rn h

theorem cu (site : Nat) (ov b : Bool) {k : Bool → Prog} (h : ∀ u, ProfileOrder (k u)) :
    ProfileOrder (cuStep site ov b k) := by
  unfold cuStep
  split
  · apply choice
    intro v
    split
    · exact eod b fail
    · exact eod b fail
    · apply h
  · exact h false

theorem exLoad [IsaWitness.ModelIface.ModelFacts.ForArch] (ar : Bool) (sz reg : Nat) (rn rt :
    BitVec 5) :
    ProfileOrder (exclLoadSingleProg ar sz reg rn rt) := by
  unfold exclLoadSingleProg Impl.Mem.accExLDSTProg
  exact bump (bump (descriptor _ fun _ => base rn fun _ =>
    call (fun _ h => h) fun _ => call (fun _ h => h) fun _ => write (speReturns _ _ _ _)))

theorem exStoreTail [IsaWitness.ModelIface.ModelFacts.ForArch] (ar : Bool) (sz : Nat) (rs : BitVec
    5) (acc : AccessDescriptor)
    (addr : BitVec 64) (d : BitVec sz) : ProfileOrder (exclStorePairTail ar sz rs acc addr d) := by
  unfold exclStorePairTail
  refine call (fun _ h => h) fun pass => ?_
  cases pass
  · exact test (call (fun _ h => h) fun _ => write (speReturns _ _ _ _)) (write (speReturns _ _ _
      _))
  · exact call (fun _ h => h) fun _ => choice fun _ => write (speReturns _ _ _ _)

theorem exStore [IsaWitness.ModelIface.ModelFacts.ForArch] (ar : Bool) (sz : Nat) (un ut : Bool)
    (rn rs rt : BitVec 5) :
    ProfileOrder (exclStoreSingleProg ar sz un ut rn rs rt) := by
  unfold exclStoreSingleProg Impl.Mem.accExLDSTProg
  apply bump
  apply bump
  apply descriptor
  intro acc
  apply exBase
  intro addr
  cases ut
  · exact peek fun d => exStoreTail ar sz rs acc addr d
  · exact choice fun d => exStoreTail ar sz rs acc addr d

theorem exPair [IsaWitness.ModelIface.ModelFacts.ForArch] (ar : Bool) (el sz : Nat) (un ut : Bool)
    (rn rs rt rt2 : BitVec 5) :
    ProfileOrder (exclStorePairProg ar el sz un ut rn rs rt rt2) := by
  unfold exclStorePairProg Impl.Mem.accExLDSTProg
  apply bump
  apply bump
  apply descriptor
  intro acc
  apply exBase
  intro addr
  split
  · exact choice fun d => exStoreTail ar sz rs acc addr d
  · exact peek fun _ => peek fun _ => bump (skip (peek fun _ => exStoreTail ar sz rs acc addr _))

theorem exStoreDecode [IsaWitness.ModelIface.ModelFacts.ForArch] (b ar : Bool) (sz : Nat) (rn rs
    rt : BitVec 5) :
    ProfileOrder (exclStoreCUProg b ar sz rn rs rt) :=
  cu _ _ _ fun _ => cu _ _ _ fun _ => eod b (exStore _ _ _ _ _ _ _)

theorem exPairDecode [IsaWitness.ModelIface.ModelFacts.ForArch] (b ar : Bool) (el : Nat) (rn rs rt
    rt2 : BitVec 5) :
    ProfileOrder (exclStorePairCUProg b ar el rn rs rt rt2) :=
  cu _ _ _ fun _ => cu _ _ _ fun _ => eod b (exPair _ _ _ _ _ _ _ _ _)

end ProfileOrder

def formsExclusive : List Form :=
  [LDXR.form, LDXRB.form, LDXRH.form, LDAXR.form, LDAXRB.form, LDAXRH.form, STXR.form, STXRB.form,
      STXRH.form, STLXR.form, STLXRB.form, STLXRH.form, STXP.form, STLXP.form]

theorem checkedExclusive [IsaWitness.ModelIface.ModelFacts.ForArch] :
    CheckedProfile fullInventory formsExclusive := by
  refine
    profileCons LDXR.data rfl ?_ <|
    profileCons LDXRB.data rfl ?_ <|
    profileCons LDXRH.data rfl ?_ <|
    profileCons LDAXR.data rfl ?_ <|
    profileCons LDAXRB.data rfl ?_ <|
    profileCons LDAXRH.data rfl ?_ <|
    profileCons STXR.data rfl ?_ <|
    profileCons STXRB.data rfl ?_ <|
    profileCons STXRH.data rfl ?_ <|
    profileCons STLXR.data rfl ?_ <|
    profileCons STLXRB.data rfl ?_ <|
    profileCons STLXRH.data rfl ?_ <|
    profileCons STXP.data rfl ?_ <|
    profileCons STLXP.data rfl ?_ <|
    CheckedProfile.nil
  · exact by
      refine ⟨by decide +kernel, by decide +kernel,
        ProfileOrder.cases LDXR.execSpec LDXR.form.seeIndex [] ?_⟩
      exact fun _ => ProfileOrder.exLoad _ _ _ _ _
  · exact by
      refine ⟨by decide +kernel, by decide +kernel,
        ProfileOrder.cases LDXRB.execSpec LDXRB.form.seeIndex [] ?_⟩
      exact fun _ => ProfileOrder.exLoad _ _ _ _ _
  · exact by
      refine ⟨by decide +kernel, by decide +kernel,
        ProfileOrder.cases LDXRH.execSpec LDXRH.form.seeIndex [] ?_⟩
      exact fun _ => ProfileOrder.exLoad _ _ _ _ _
  · exact by
      refine ⟨by decide +kernel, by decide +kernel,
        ProfileOrder.cases LDAXR.execSpec LDAXR.form.seeIndex [] ?_⟩
      exact fun _ => ProfileOrder.exLoad _ _ _ _ _
  · exact by
      refine ⟨by decide +kernel, by decide +kernel,
        ProfileOrder.cases LDAXRB.execSpec LDAXRB.form.seeIndex [] ?_⟩
      exact fun _ => ProfileOrder.exLoad _ _ _ _ _
  · exact by
      refine ⟨by decide +kernel, by decide +kernel,
        ProfileOrder.cases LDAXRH.execSpec LDAXRH.form.seeIndex [] ?_⟩
      exact fun _ => ProfileOrder.exLoad _ _ _ _ _
  · exact by
      refine ⟨by decide +kernel, by decide +kernel,
        ProfileOrder.eodCases STXR.prog STXR.form.seeIndex [] ?_⟩
      exact fun _ _ => ProfileOrder.exStoreDecode _ _ _ _ _ _
  · exact by
      refine ⟨by decide +kernel, by decide +kernel,
        ProfileOrder.eodCases STXRB.prog STXRB.form.seeIndex [] ?_⟩
      exact fun _ _ => ProfileOrder.exStoreDecode _ _ _ _ _ _
  · exact by
      refine ⟨by decide +kernel, by decide +kernel,
        ProfileOrder.eodCases STXRH.prog STXRH.form.seeIndex [] ?_⟩
      exact fun _ _ => ProfileOrder.exStoreDecode _ _ _ _ _ _
  · exact by
      refine ⟨by decide +kernel, by decide +kernel,
        ProfileOrder.eodCases STLXR.prog STLXR.form.seeIndex [] ?_⟩
      exact fun _ _ => ProfileOrder.exStoreDecode _ _ _ _ _ _
  · exact by
      refine ⟨by decide +kernel, by decide +kernel,
        ProfileOrder.eodCases STLXRB.prog STLXRB.form.seeIndex [] ?_⟩
      exact fun _ _ => ProfileOrder.exStoreDecode _ _ _ _ _ _
  · exact by
      refine ⟨by decide +kernel, by decide +kernel,
        ProfileOrder.eodCases STLXRH.prog STLXRH.form.seeIndex [] ?_⟩
      exact fun _ _ => ProfileOrder.exStoreDecode _ _ _ _ _ _
  · exact by
      refine ⟨by decide +kernel, by decide +kernel,
        ProfileOrder.eodCases STXP.prog STXP.form.seeIndex [] ?_⟩
      exact fun _ _ => ProfileOrder.exPairDecode _ _ _ _ _ _ _
  · exact by
      refine ⟨by decide +kernel, by decide +kernel,
        ProfileOrder.eodCases STLXP.prog STLXP.form.seeIndex [] ?_⟩
      exact fun _ _ => ProfileOrder.exPairDecode _ _ _ _ _ _ _

end CertiFFI.Card.Execution.Release.Export.Profile
