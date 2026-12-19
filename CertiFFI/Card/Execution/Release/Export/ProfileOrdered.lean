/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.ProfileExclusive

@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.LdstKit
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects IsaWitness.Cycle.Proof.User.Faults CertiFFI.Card.Execution.Proof.Faults
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry
namespace CertiFFI.Card.Execution.Release.Export.Profile
set_option autoImplicit false

open IsaWitness.Forms.Impl.LdstKit.OrderedUnscaled IsaWitness.Forms.Impl.LdstKit.OrderedWB
open IsaWitness.Forms.Impl.Forms.LoadStore.Ordered
open IsaWitness.Std.Mem

namespace ProfileOrder

theorem acqLoad [IsaWitness.ModelIface.ModelFacts.ForArch] (sz reg : Nat) (lo : Bool) (rn rt :
    BitVec 5) :
    ProfileOrder (orderedLoadProg sz reg lo rn rt) := by
  unfold orderedLoadProg
  cases lo <;> exact bump (bump (bump (descriptor _ fun _ => base rn fun _ =>
    call (fun _ h => h) fun _ => write (speReturns _ _ _ _))))

theorem speOk (ar ex at' : BitVec 1) (load : Bool) :
    ProfileOrder (speExtendedTail ar ex at' load) :=
  test (call (fun _ h => h) fun _ => done) done

theorem relStore (sz : Nat) (lo : Bool) (rn rt : BitVec 5) (off : Int) :
    ProfileOrder (orderedStoreProg sz lo rn rt off) := by
  unfold orderedStoreProg
  cases lo <;> exact bump (bump (bump (descriptor _ fun _ => base rn fun _ =>
    peek fun _ => call (fun _ h => h) fun _ => speOk _ _ _ _)))

theorem rcLoad [IsaWitness.ModelIface.ModelFacts.ForArch] (sz reg : Nat) (rn rt : BitVec 5) :
    ProfileOrder (rcpcLoadProg sz reg rn rt) := by
  unfold rcpcLoadProg
  exact bump (descriptor _ fun _ => base rn fun _ =>
    call (fun _ h => h) fun _ => write (speReturns _ _ _ _))

theorem unscaledLoad (sz reg : Nat) (sg : Bool) (rn rt : BitVec 5) (off : BitVec 64) :
    ProfileOrder (ldapurLoadProg sz reg sg rn rt off) := by
  have ht : Prog.Returns speTail := by
    intro s
    unfold speTail
    rw [run_test_l2]
    split <;> exact ⟨_, rfl⟩
  unfold ldapurLoadProg
  exact bump (bump (bump (descriptor _ fun _ => base rn fun _ =>
    call (fun _ h => h) fun _ => write ht)))

theorem unscaledStore (sz : Nat) (rn rt : BitVec 5) (off : BitVec 64) :
    ProfileOrder (stlurStoreProg sz rn rt off) := by
  have ht : ProfileOrder speTail := test (write fun s => ⟨s, rfl⟩) done
  unfold stlurStoreProg
  exact bump (bump (bump (descriptor _ fun _ => base rn fun _ =>
    peek fun _ => call (fun _ h => h) fun _ => ht)))


theorem retBase (rn : BitVec 5) (a : BitVec 64) {p : Prog} (h : Prog.Returns p) :
    Prog.Returns (setBase rn a p) := by
  unfold setBase
  split <;> intro s <;> exact h _

theorem rcTail [IsaWitness.ModelIface.ModelFacts.ForArch] (rn : BitVec 5) (wb unk : Bool) (a :
    BitVec 64) :
    Prog.Returns (rcpcWbTail rn wb unk a) := by
  unfold rcpcWbTail
  dsimp only
  split
  · split
    · intro s
      obtain ⟨v, hv⟩ := undef_pure_l2 (.bits (Sail.Int.toNatChecked ((64 : Nat) : Int))) trivial
        (nextLabel 6 s) (bumpState 6 s)
      rw [run_choose_l2, EStateM.bind, hv]
      exact retBase _ _ (speReturns _ _ _ _) _
    · exact retBase _ _ (speReturns _ _ _ _)
  · exact speReturns _ _ _ _

theorem rcWb [IsaWitness.ModelIface.ModelFacts.ForArch] (sz reg off : Nat) (rn rt : BitVec 5) (wb
    unk : Bool) :
    ProfileOrder (rcpcLoadWBProg sz reg off rn rt wb unk) := by
  unfold rcpcLoadWBProg
  exact bump (descriptor _ fun _ => base rn fun _ =>
    call (fun _ h => h) fun _ => write (rcTail _ _ _ _))

theorem storeWb [IsaWitness.ModelIface.ModelFacts.ForArch] (sz : Nat) (off : Int) (rn rt : BitVec
    5) (unk : Bool) :
    ProfileOrder (orderedStoreWBProg sz off rn rt unk) := by
  have post (addr : BitVec 64) : ProfileOrder (setBase rn addr (speExtendedTail 1#1 0#1 0#1
      false)) := by
    unfold setBase
    split <;> exact write (speReturns _ _ _ _)
  unfold orderedStoreWBProg
  refine bump (bump (bump (descriptor _ fun _ => base rn fun _ => ?_)))
  dsimp only
  split
  · exact choice fun _ => call (fun _ h => h) fun _ => post _
  · exact peek fun _ => call (fun _ h => h) fun _ => post _

theorem overlapLoad (b ov : Bool) {k : Bool → Bool → Prog}
    (h : ∀ w u, ProfileOrder (k w u)) : ProfileOrder (wbOverlapLD b ov k) := by
  unfold wbOverlapLD
  split
  · apply choice
    intro v
    split
    · exact eod b fail
    · exact eod b fail
    · exact eod b (h _ _)
    · exact eod b (h _ _)
  · exact eod b (h _ _)

theorem overlapStore (b ov : Bool) {k : Bool → Prog}
    (h : ∀ u, ProfileOrder (k u)) : ProfileOrder (wbOverlapST b ov k) := by
  unfold wbOverlapST
  split
  · apply choice
    intro v
    split
    · exact eod b (h _)
    · exact eod b fail
    · exact eod b fail
    · exact eod b (h _)
  · exact eod b (h _)

end ProfileOrder

def formsOrdered : List Form :=
  [LDAPR.form, LDAPRB.form, LDAPRH.form, LDAPR_WB.form, LDAPUR.form, LDAPURB.form, LDAPURH.form,
      LDAPURSB.form, LDAPURSH.form, LDAPURSW.form, LDAR.form, LDARB.form, LDARH.form, LDLAR.form,
      LDLARB.form, LDLARH.form, STLLR.form, STLLRB.form, STLLRH.form, STLR.form, STLRB.form,
      STLRH.form, STLR_WB.form, STLUR.form, STLURB.form, STLURH.form]

theorem checkedOrdered [IsaWitness.ModelIface.ModelFacts.ForArch] :
    CheckedProfile fullInventory formsOrdered := by
  refine
    profileCons LDAPR.data rfl ?_ <|
    profileCons LDAPRB.data rfl ?_ <|
    profileCons LDAPRH.data rfl ?_ <|
    profileCons LDAPR_WB.data rfl ?_ <|
    profileCons LDAPUR.data rfl ?_ <|
    profileCons LDAPURB.data rfl ?_ <|
    profileCons LDAPURH.data rfl ?_ <|
    profileCons LDAPURSB.data rfl ?_ <|
    profileCons LDAPURSH.data rfl ?_ <|
    profileCons LDAPURSW.data rfl ?_ <|
    profileCons LDAR.data rfl ?_ <|
    profileCons LDARB.data rfl ?_ <|
    profileCons LDARH.data rfl ?_ <|
    profileCons LDLAR.data rfl ?_ <|
    profileCons LDLARB.data rfl ?_ <|
    profileCons LDLARH.data rfl ?_ <|
    profileCons STLLR.data rfl ?_ <|
    profileCons STLLRB.data rfl ?_ <|
    profileCons STLLRH.data rfl ?_ <|
    profileCons STLR.data rfl ?_ <|
    profileCons STLRB.data rfl ?_ <|
    profileCons STLRH.data rfl ?_ <|
    profileCons STLR_WB.data rfl ?_ <|
    profileCons STLUR.data rfl ?_ <|
    profileCons STLURB.data rfl ?_ <|
    profileCons STLURH.data rfl ?_ <|
    CheckedProfile.nil
  · exact by
      refine ⟨by decide +kernel, by decide +kernel,
        ProfileOrder.cases LDAPR.execSpec LDAPR.form.seeIndex [] ?_⟩
      exact fun _ => ProfileOrder.rcLoad _ _ _ _
  · exact by
      refine ⟨by decide +kernel, by decide +kernel,
        ProfileOrder.cases LDAPRB.execSpec LDAPRB.form.seeIndex [] ?_⟩
      exact fun _ => ProfileOrder.rcLoad _ _ _ _
  · exact by
      refine ⟨by decide +kernel, by decide +kernel,
        ProfileOrder.cases LDAPRH.execSpec LDAPRH.form.seeIndex [] ?_⟩
      exact fun _ => ProfileOrder.rcLoad _ _ _ _
  · exact by
      refine ⟨by decide +kernel, by decide +kernel,
        ProfileOrder.eodCases LDAPR_WB.prog LDAPR_WB.form.seeIndex [] ?_⟩
      exact fun _ _ => ProfileOrder.overlapLoad _ _ fun _ _ => ProfileOrder.rcWb _ _ _ _ _ _ _
  · exact by
      refine ⟨by decide +kernel, by decide +kernel,
        ProfileOrder.cases LDAPUR.execSpec LDAPUR.form.seeIndex [4401, 4402, 4403] ?_⟩
      exact fun _ => ProfileOrder.unscaledLoad _ _ _ _ _ _
  · exact by
      refine ⟨by decide +kernel, by decide +kernel,
        ProfileOrder.cases LDAPURB.execSpec LDAPURB.form.seeIndex [4404, 4405, 4406] ?_⟩
      exact fun _ => ProfileOrder.unscaledLoad _ _ _ _ _ _
  · exact by
      refine ⟨by decide +kernel, by decide +kernel,
        ProfileOrder.cases LDAPURH.execSpec LDAPURH.form.seeIndex [4407, 4408, 4409] ?_⟩
      exact fun _ => ProfileOrder.unscaledLoad _ _ _ _ _ _
  · exact by
      refine ⟨by decide +kernel, by decide +kernel,
        ProfileOrder.cases LDAPURSB.execSpec LDAPURSB.form.seeIndex [4410, 4411, 4412] ?_⟩
      exact fun _ => ProfileOrder.unscaledLoad _ _ _ _ _ _
  · exact by
      refine ⟨by decide +kernel, by decide +kernel,
        ProfileOrder.cases LDAPURSH.execSpec LDAPURSH.form.seeIndex [4413, 4414, 4415] ?_⟩
      exact fun _ => ProfileOrder.unscaledLoad _ _ _ _ _ _
  · exact by
      refine ⟨by decide +kernel, by decide +kernel,
        ProfileOrder.cases LDAPURSW.execSpec LDAPURSW.form.seeIndex [4416, 4417, 4418] ?_⟩
      exact fun _ => ProfileOrder.unscaledLoad _ _ _ _ _ _
  · exact by
      refine ⟨by decide +kernel, by decide +kernel,
        ProfileOrder.cases LDAR.execSpec LDAR.form.seeIndex [] ?_⟩
      exact fun _ => ProfileOrder.acqLoad _ _ _ _ _
  · exact by
      refine ⟨by decide +kernel, by decide +kernel,
        ProfileOrder.cases LDARB.execSpec LDARB.form.seeIndex [] ?_⟩
      exact fun _ => ProfileOrder.acqLoad _ _ _ _ _
  · exact by
      refine ⟨by decide +kernel, by decide +kernel,
        ProfileOrder.cases LDARH.execSpec LDARH.form.seeIndex [] ?_⟩
      exact fun _ => ProfileOrder.acqLoad _ _ _ _ _
  · exact by
      refine ⟨by decide +kernel, by decide +kernel,
        ProfileOrder.cases LDLAR.execSpec LDLAR.form.seeIndex [] ?_⟩
      exact fun _ => ProfileOrder.acqLoad _ _ _ _ _
  · exact by
      refine ⟨by decide +kernel, by decide +kernel,
        ProfileOrder.cases LDLARB.execSpec LDLARB.form.seeIndex [] ?_⟩
      exact fun _ => ProfileOrder.acqLoad _ _ _ _ _
  · exact by
      refine ⟨by decide +kernel, by decide +kernel,
        ProfileOrder.cases LDLARH.execSpec LDLARH.form.seeIndex [] ?_⟩
      exact fun _ => ProfileOrder.acqLoad _ _ _ _ _
  · exact by
      refine ⟨by decide +kernel, by decide +kernel,
        ProfileOrder.cases STLLR.execSpec STLLR.form.seeIndex [] ?_⟩
      exact fun _ => ProfileOrder.relStore _ _ _ _ _
  · exact by
      refine ⟨by decide +kernel, by decide +kernel,
        ProfileOrder.cases STLLRB.execSpec STLLRB.form.seeIndex [] ?_⟩
      exact fun _ => ProfileOrder.relStore _ _ _ _ _
  · exact by
      refine ⟨by decide +kernel, by decide +kernel,
        ProfileOrder.cases STLLRH.execSpec STLLRH.form.seeIndex [] ?_⟩
      exact fun _ => ProfileOrder.relStore _ _ _ _ _
  · exact by
      refine ⟨by decide +kernel, by decide +kernel,
        ProfileOrder.cases STLR.execSpec STLR.form.seeIndex [] ?_⟩
      exact fun _ => ProfileOrder.relStore _ _ _ _ _
  · exact by
      refine ⟨by decide +kernel, by decide +kernel,
        ProfileOrder.cases STLRB.execSpec STLRB.form.seeIndex [] ?_⟩
      exact fun _ => ProfileOrder.relStore _ _ _ _ _
  · exact by
      refine ⟨by decide +kernel, by decide +kernel,
        ProfileOrder.cases STLRH.execSpec STLRH.form.seeIndex [] ?_⟩
      exact fun _ => ProfileOrder.relStore _ _ _ _ _
  · exact by
      refine ⟨by decide +kernel, by decide +kernel,
        ProfileOrder.eodCases STLR_WB.prog STLR_WB.form.seeIndex [] ?_⟩
      exact fun _ _ => ProfileOrder.overlapStore _ _ fun _ => ProfileOrder.storeWb _ _ _ _ _
  · exact by
      refine ⟨by decide +kernel, by decide +kernel,
        ProfileOrder.cases STLUR.execSpec STLUR.form.seeIndex [4419, 4420, 4421] ?_⟩
      exact fun _ => ProfileOrder.unscaledStore _ _ _ _
  · exact by
      refine ⟨by decide +kernel, by decide +kernel,
        ProfileOrder.cases STLURB.execSpec STLURB.form.seeIndex [4422, 4423, 4424] ?_⟩
      exact fun _ => ProfileOrder.unscaledStore _ _ _ _
  · exact by
      refine ⟨by decide +kernel, by decide +kernel,
        ProfileOrder.cases STLURH.execSpec STLURH.form.seeIndex [4425, 4426, 4427] ?_⟩
      exact fun _ => ProfileOrder.unscaledStore _ _ _ _

end CertiFFI.Card.Execution.Release.Export.Profile
