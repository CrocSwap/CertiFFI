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

open IsaWitness.Forms.Impl.LdstKit.Atomic128 IsaWitness.Forms.Impl.LdstKit.MemFeatureGate
open IsaWitness.Forms.Impl.Forms.LoadStore.Atomic
open IsaWitness.Std.Mem

namespace ProfileOrder

-- CORE: once a destination is changed only the total profiling tail remains.
theorem atomicCas [IsaWitness.ModelIface.ModelFacts.ForArch] (a r : Bool) (d n : Nat) (rn rs rt :
    BitVec 5) :
    ProfileOrder (casSingleProg a r d n rn rs rt) :=
  bump (descriptor _ fun _ => peek fun _ => peek fun _ => base rn fun _ =>
    call (fun _ h => h) fun _ => write (speReturns _ _ _ _))

theorem atomicSwap [IsaWitness.ModelIface.ModelFacts.ForArch] (a r : Bool) (d n : Nat) (rn rs rt :
    BitVec 5) :
    ProfileOrder (swpSingleProg a r d n rn rs rt) :=
  bump (descriptor _ fun _ => base rn fun _ => peek fun _ => choice fun _ =>
    call (fun _ h => h) fun _ => write (speReturns _ _ _ _))

theorem atomicLd [IsaWitness.ModelIface.ModelFacts.ForArch] (a r l : Bool) (op : MemAtomicOp) (d n
    : Nat) (rn rs rt : BitVec 5) :
    ProfileOrder (atomicLdProg a r l op d n rn rs rt) := by
  unfold atomicLdProg Impl.Mem.accAtomicOpProg
  refine bump (descriptor _ fun _ => peek fun _ => base rn fun _ => choice fun _ =>
    call (fun _ h => h) fun _ => ?_)
  split
  · exact write (speReturns _ _ _ _)
  · exact test (call (fun _ h => h) fun _ => done) done

-- CORE: in either byte order, the second write returns unconditionally.
theorem atomicWide (site : Nat) (op : Lse128Op) (a r : Bool) (rn rt rt2 : BitVec 5) :
    ProfileOrder (atomic128Prog site op a r rn rt rt2) := by
  unfold atomic128Prog Impl.Mem.accAtomicOpProg
  refine bump (peek fun _ => peek fun _ => descriptor _ fun _ => base rn fun _ =>
    bump (skip (peek fun _ => choice fun _ => call (fun _ h => h) fun _ =>
      bump (skip (peek fun be => ?_)))))
  cases be <;> exact write (fun _ => ⟨_, rfl⟩)

theorem wideGate (b : Bool) (rt rt2 : BitVec 5) (site : Option Nat) {p : Prog}
    (h : ProfileOrder p) : ProfileOrder (lse128DecodeProg b rt rt2 site p) := by
  unfold lse128DecodeProg
  refine test ?_ (eod b fail)
  split
  · exact eod b fail
  · cases site
    · exact eod b h
    · exact bump (eod b h)

end ProfileOrder

def formsAtomic : List Form :=
  [CAS.form, CASB.form, CASH.form, LDADD.form, LDADDB.form, LDADDH.form, LDCLR.form, LDCLRB.form,
      LDCLRH.form, LDEOR.form, LDEORB.form, LDEORH.form, LDSET.form, LDSETB.form, LDSETH.form,
      LDSMAX.form, LDSMAXB.form, LDSMAXH.form, LDSMIN.form, LDSMINB.form, LDSMINH.form,
      LDUMAX.form, LDUMAXB.form, LDUMAXH.form, LDUMIN.form, LDUMINB.form, LDUMINH.form,
      LDCLRP.form, LDSETP.form, SWP.form, SWPB.form, SWPH.form, SWPP.form]

theorem checkedAtomic [IsaWitness.ModelIface.ModelFacts.ForArch] :
    CheckedProfile fullInventory formsAtomic := by
  refine
    profileCons CAS.data rfl ?_ <|
    profileCons CASB.data rfl ?_ <|
    profileCons CASH.data rfl ?_ <|
    profileCons LDADD.data rfl ?_ <|
    profileCons LDADDB.data rfl ?_ <|
    profileCons LDADDH.data rfl ?_ <|
    profileCons LDCLR.data rfl ?_ <|
    profileCons LDCLRB.data rfl ?_ <|
    profileCons LDCLRH.data rfl ?_ <|
    profileCons LDEOR.data rfl ?_ <|
    profileCons LDEORB.data rfl ?_ <|
    profileCons LDEORH.data rfl ?_ <|
    profileCons LDSET.data rfl ?_ <|
    profileCons LDSETB.data rfl ?_ <|
    profileCons LDSETH.data rfl ?_ <|
    profileCons LDSMAX.data rfl ?_ <|
    profileCons LDSMAXB.data rfl ?_ <|
    profileCons LDSMAXH.data rfl ?_ <|
    profileCons LDSMIN.data rfl ?_ <|
    profileCons LDSMINB.data rfl ?_ <|
    profileCons LDSMINH.data rfl ?_ <|
    profileCons LDUMAX.data rfl ?_ <|
    profileCons LDUMAXB.data rfl ?_ <|
    profileCons LDUMAXH.data rfl ?_ <|
    profileCons LDUMIN.data rfl ?_ <|
    profileCons LDUMINB.data rfl ?_ <|
    profileCons LDUMINH.data rfl ?_ <|
    profileCons LDCLRP.data rfl ?_ <|
    profileCons LDSETP.data rfl ?_ <|
    profileCons SWP.data rfl ?_ <|
    profileCons SWPB.data rfl ?_ <|
    profileCons SWPH.data rfl ?_ <|
    profileCons SWPP.data rfl ?_ <|
    CheckedProfile.nil
  · exact ⟨by decide +kernel, by decide +kernel, by
        apply ProfileOrder.cases
        intro x
        apply ProfileOrder.test
        · apply ProfileOrder.atomicCas
        · exact ProfileOrder.fail⟩
  · exact ⟨by decide +kernel, by decide +kernel, by
        apply ProfileOrder.cases
        intro x
        apply ProfileOrder.test
        · apply ProfileOrder.atomicCas
        · exact ProfileOrder.fail⟩
  · exact ⟨by decide +kernel, by decide +kernel, by
        apply ProfileOrder.cases
        intro x
        apply ProfileOrder.test
        · apply ProfileOrder.atomicCas
        · exact ProfileOrder.fail⟩
  · exact ⟨by decide +kernel, by decide +kernel, by
        apply ProfileOrder.eodCases
        intro b x
        apply ProfileOrder.test
        · apply ProfileOrder.bump
          apply ProfileOrder.eod
          apply ProfileOrder.atomicLd
        · exact ProfileOrder.eod b ProfileOrder.fail⟩
  · exact ⟨by decide +kernel, by decide +kernel, by
        apply ProfileOrder.eodCases
        intro b x
        apply ProfileOrder.test
        · apply ProfileOrder.bump
          apply ProfileOrder.eod
          apply ProfileOrder.atomicLd
        · exact ProfileOrder.eod b ProfileOrder.fail⟩
  · exact ⟨by decide +kernel, by decide +kernel, by
        apply ProfileOrder.eodCases
        intro b x
        apply ProfileOrder.test
        · apply ProfileOrder.bump
          apply ProfileOrder.eod
          apply ProfileOrder.atomicLd
        · exact ProfileOrder.eod b ProfileOrder.fail⟩
  · exact ⟨by decide +kernel, by decide +kernel, by
        apply ProfileOrder.eodCases
        intro b x
        apply ProfileOrder.test
        · apply ProfileOrder.bump
          apply ProfileOrder.eod
          apply ProfileOrder.atomicLd
        · exact ProfileOrder.eod b ProfileOrder.fail⟩
  · exact ⟨by decide +kernel, by decide +kernel, by
        apply ProfileOrder.eodCases
        intro b x
        apply ProfileOrder.test
        · apply ProfileOrder.bump
          apply ProfileOrder.eod
          apply ProfileOrder.atomicLd
        · exact ProfileOrder.eod b ProfileOrder.fail⟩
  · exact ⟨by decide +kernel, by decide +kernel, by
        apply ProfileOrder.eodCases
        intro b x
        apply ProfileOrder.test
        · apply ProfileOrder.bump
          apply ProfileOrder.eod
          apply ProfileOrder.atomicLd
        · exact ProfileOrder.eod b ProfileOrder.fail⟩
  · exact ⟨by decide +kernel, by decide +kernel, by
        apply ProfileOrder.eodCases
        intro b x
        apply ProfileOrder.test
        · apply ProfileOrder.bump
          apply ProfileOrder.eod
          apply ProfileOrder.atomicLd
        · exact ProfileOrder.eod b ProfileOrder.fail⟩
  · exact ⟨by decide +kernel, by decide +kernel, by
        apply ProfileOrder.eodCases
        intro b x
        apply ProfileOrder.test
        · apply ProfileOrder.bump
          apply ProfileOrder.eod
          apply ProfileOrder.atomicLd
        · exact ProfileOrder.eod b ProfileOrder.fail⟩
  · exact ⟨by decide +kernel, by decide +kernel, by
        apply ProfileOrder.eodCases
        intro b x
        apply ProfileOrder.test
        · apply ProfileOrder.bump
          apply ProfileOrder.eod
          apply ProfileOrder.atomicLd
        · exact ProfileOrder.eod b ProfileOrder.fail⟩
  · exact ⟨by decide +kernel, by decide +kernel, by
        apply ProfileOrder.eodCases
        intro b x
        apply ProfileOrder.test
        · apply ProfileOrder.bump
          apply ProfileOrder.eod
          apply ProfileOrder.atomicLd
        · exact ProfileOrder.eod b ProfileOrder.fail⟩
  · exact ⟨by decide +kernel, by decide +kernel, by
        apply ProfileOrder.eodCases
        intro b x
        apply ProfileOrder.test
        · apply ProfileOrder.bump
          apply ProfileOrder.eod
          apply ProfileOrder.atomicLd
        · exact ProfileOrder.eod b ProfileOrder.fail⟩
  · exact ⟨by decide +kernel, by decide +kernel, by
        apply ProfileOrder.eodCases
        intro b x
        apply ProfileOrder.test
        · apply ProfileOrder.bump
          apply ProfileOrder.eod
          apply ProfileOrder.atomicLd
        · exact ProfileOrder.eod b ProfileOrder.fail⟩
  · exact ⟨by decide +kernel, by decide +kernel, by
        apply ProfileOrder.eodCases
        intro b x
        apply ProfileOrder.test
        · apply ProfileOrder.bump
          apply ProfileOrder.eod
          apply ProfileOrder.atomicLd
        · exact ProfileOrder.eod b ProfileOrder.fail⟩
  · exact ⟨by decide +kernel, by decide +kernel, by
        apply ProfileOrder.eodCases
        intro b x
        apply ProfileOrder.test
        · apply ProfileOrder.bump
          apply ProfileOrder.eod
          apply ProfileOrder.atomicLd
        · exact ProfileOrder.eod b ProfileOrder.fail⟩
  · exact ⟨by decide +kernel, by decide +kernel, by
        apply ProfileOrder.eodCases
        intro b x
        apply ProfileOrder.test
        · apply ProfileOrder.bump
          apply ProfileOrder.eod
          apply ProfileOrder.atomicLd
        · exact ProfileOrder.eod b ProfileOrder.fail⟩
  · exact ⟨by decide +kernel, by decide +kernel, by
        apply ProfileOrder.eodCases
        intro b x
        apply ProfileOrder.test
        · apply ProfileOrder.bump
          apply ProfileOrder.eod
          apply ProfileOrder.atomicLd
        · exact ProfileOrder.eod b ProfileOrder.fail⟩
  · exact ⟨by decide +kernel, by decide +kernel, by
        apply ProfileOrder.eodCases
        intro b x
        apply ProfileOrder.test
        · apply ProfileOrder.bump
          apply ProfileOrder.eod
          apply ProfileOrder.atomicLd
        · exact ProfileOrder.eod b ProfileOrder.fail⟩
  · exact ⟨by decide +kernel, by decide +kernel, by
        apply ProfileOrder.eodCases
        intro b x
        apply ProfileOrder.test
        · apply ProfileOrder.bump
          apply ProfileOrder.eod
          apply ProfileOrder.atomicLd
        · exact ProfileOrder.eod b ProfileOrder.fail⟩
  · exact ⟨by decide +kernel, by decide +kernel, by
        apply ProfileOrder.eodCases
        intro b x
        apply ProfileOrder.test
        · apply ProfileOrder.bump
          apply ProfileOrder.eod
          apply ProfileOrder.atomicLd
        · exact ProfileOrder.eod b ProfileOrder.fail⟩
  · exact ⟨by decide +kernel, by decide +kernel, by
        apply ProfileOrder.eodCases
        intro b x
        apply ProfileOrder.test
        · apply ProfileOrder.bump
          apply ProfileOrder.eod
          apply ProfileOrder.atomicLd
        · exact ProfileOrder.eod b ProfileOrder.fail⟩
  · exact ⟨by decide +kernel, by decide +kernel, by
        apply ProfileOrder.eodCases
        intro b x
        apply ProfileOrder.test
        · apply ProfileOrder.bump
          apply ProfileOrder.eod
          apply ProfileOrder.atomicLd
        · exact ProfileOrder.eod b ProfileOrder.fail⟩
  · exact ⟨by decide +kernel, by decide +kernel, by
        apply ProfileOrder.eodCases
        intro b x
        apply ProfileOrder.test
        · apply ProfileOrder.bump
          apply ProfileOrder.eod
          apply ProfileOrder.atomicLd
        · exact ProfileOrder.eod b ProfileOrder.fail⟩
  · exact ⟨by decide +kernel, by decide +kernel, by
        apply ProfileOrder.eodCases
        intro b x
        apply ProfileOrder.test
        · apply ProfileOrder.bump
          apply ProfileOrder.eod
          apply ProfileOrder.atomicLd
        · exact ProfileOrder.eod b ProfileOrder.fail⟩
  · exact ⟨by decide +kernel, by decide +kernel, by
        apply ProfileOrder.eodCases
        intro b x
        apply ProfileOrder.test
        · apply ProfileOrder.bump
          apply ProfileOrder.eod
          apply ProfileOrder.atomicLd
        · exact ProfileOrder.eod b ProfileOrder.fail⟩
  · exact ⟨by decide +kernel, by decide +kernel, by
        apply ProfileOrder.eodCases
        intro b x
        apply ProfileOrder.wideGate
        apply ProfileOrder.atomicWide⟩
  · exact ⟨by decide +kernel, by decide +kernel, by
        apply ProfileOrder.eodCases
        intro b x
        apply ProfileOrder.wideGate
        apply ProfileOrder.atomicWide⟩
  · exact ⟨by decide +kernel, by decide +kernel, by
        apply ProfileOrder.cases
        intro x
        apply ProfileOrder.test
        · apply ProfileOrder.atomicSwap
        · exact ProfileOrder.fail⟩
  · exact ⟨by decide +kernel, by decide +kernel, by
        apply ProfileOrder.cases
        intro x
        apply ProfileOrder.test
        · apply ProfileOrder.atomicSwap
        · exact ProfileOrder.fail⟩
  · exact ⟨by decide +kernel, by decide +kernel, by
        apply ProfileOrder.cases
        intro x
        apply ProfileOrder.test
        · apply ProfileOrder.atomicSwap
        · exact ProfileOrder.fail⟩
  · exact ⟨by decide +kernel, by decide +kernel, by
        apply ProfileOrder.eodCases
        intro b x
        apply ProfileOrder.wideGate
        apply ProfileOrder.atomicWide⟩

end CertiFFI.Card.Execution.Release.Export.Profile
