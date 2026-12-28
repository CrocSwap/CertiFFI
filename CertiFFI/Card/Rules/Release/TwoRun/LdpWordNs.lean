/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.Observation
public import IsaWitness.Release.Export.TwoRunCycleLdpXH
public import CertiFFI.Card.Rules.Release.TwoRun.LdpWord

/-!
# `Release.TwoRun.LdpWordNs`: the `LDP` word rule with `SPESampleSubclass` secret (D2122 E2')

`ldpWord_spairNs` is `LdpWord.ldpWord_spair` with `hsys` asking only `Forms.TwoRun.sysReadsNs`
public (all of `LdstKit.sysReads` but `SPESampleSubclass`). A card's public set cannot hold
`SPESampleSubclass`: it is `CycleAmbient`, so the C6 cycle frame needs it secret. The SPE
sampling tail is the only reader of that register; it runs only when `SPESampleInFlight`, which
the record's `noSPE` excludes in every `I` state (`SpeIdle`'s second case). Through
`ldp_decodeExecute_spairWXHNs`, which is `ldp_decodeExecute_spairWXH` on the `_ns` rule
`DecodePX.sldpOffset_decode_pair_at_ns_PX` (no `hsys` over the whole of `sysReads`).
Not a CT0 claim.
-/

@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.LdpWordNs
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.TwoRun
open IsaWitness.ModelIface.Step.TwoRun CertiFFI.Grades
open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl
open IsaWitness.Release.FormsStep.LoadStorePair
open IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open IsaWitness.Release.TwoRun CertiFFI.Card.Rules.Release.TwoRun.LdpWord
set_option autoImplicit false

variable {real : Type} [SailReal real]
variable [IsaWitness.ModelIface.Step.StepFacts]
variable [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]

/-- **E2'.** One signed-offset `LDP` word's two-run relation, `SPESampleSubclass` secret. -/
theorem ldpWord_spairNs
    {pub : List Loc} {pubMem : Nat → Prop} {r₀ : Regs} {I R : State → Prop}
    (hf : Loc.field .FeatureImpl ∈ pub) (hpc : Loc.field ._PC ∈ pub)
    (hsys : ∀ l ∈ sysReadsNs, l ∈ pub)
    (hctl : ∀ l ∈ ArchFacts.translationControlLocs, l ∈ pub)
    (hsub : ∀ l ∈ IsaWitness.Release.TwoRun.cyclePubE, (∀ i, l ≠ .gpr i) → l ∈ pub)
    (higp : Loc.bBool .InGuardedPage ∈ pub)
    (Inv : LdpStepInv pubMem r₀ I)
    (x : Impl.Forms.LoadStore.LdpOffset.Fields) (hsf : x.sf = 1#1)
    (hne : Impl.Forms.LoadStore.LdpOffset.ovLDP x = false) (hRn31 : x.Rn.toNat ≠ 31)
    (hRn : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub)
    (hY1 : ∀ v s, I s → I { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rt v s.regs })
    (hY2 : ∀ v s, I s → I { s with regs := Impl.Forms.AddSubShift.writeX64 x.Rt2 v s.regs })
    (haligned : ∀ s, I s →
      PairAlignedInScopeAtP (Impl.Forms.AddSubShift.rd64 x.Rn s.regs +
          Impl.Forms.LoadStore.LdpOffset.offset x)
        (Impl.LdstKit.pbytes2 64) (Impl.Forms.LoadStore.LdpOffset.tc x) s)
    (hready : ∀ s, I s → R s → UserReady Impl.Forms.LoadStore.LdpOffset.form s)
    (hbti : ∀ s, I s → R s → btiFault { s with regs :=
      (Register.SEE.set Impl.Forms.LoadStore.LdpOffset.form.seeIndex s.regs) } = false)
    (hlse : ∀ s, I s → R s → featureAt s.regs .FEAT_LSE2 = true)
    (hcall : ∀ s, I s → R s → ∀ (st : State) (D : AccessDescriptor),
      st.regs = Register.SEE.set Impl.Forms.LoadStore.LdpOffset.form.seeIndex s.regs →
      st.mem = s.mem →
      ∃ v t, (Call.mem (IsaWitness.Std.Mem.Call.readP
        (Impl.Forms.AddSubShift.rd64 x.Rn s.regs + Impl.Forms.LoadStore.LdpOffset.offset x)
        (Impl.LdstKit.pbytes2 64)
        (Impl.Mem.accGPR0 .MemOp_LOAD false false true D
          (Register.SEE.set Impl.Forms.LoadStore.LdpOffset.form.seeIndex s.regs)) true)).run st =
        .ok v t) :
    SPairM gradeEraseValue
      ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩ ⟨aluLab pub pubMem, fun s => I s ∧ R s⟩
      (((⟨aluLab pub pubMem, I⟩ : SLab).drop (Impl.LdstKit.xFp x.Rt)).drop
        (Impl.LdstKit.xFp x.Rt2)) Eq
      (__DecodeExecute (real := real) .__A64 (Impl.Forms.LoadStore.LdpOffset.data.encode x))
      (__DecodeExecute (real := real) .__A64
        (Impl.Forms.LoadStore.LdpOffset.data.encode x)) := by
  have hd : Impl.Forms.LoadStore.LdpOffset.dsz x = 64 := by
    simp [Impl.Forms.LoadStore.LdpOffset.dsz, hsf]
  refine ldp_decodeExecute_spairWXHNs hf hpc hsys hctl x Inv.loadReady
    (walk_of_inv Inv hsub higp) Inv.sameRegs Inv.leafUpdate Inv.occ Inv.see Inv.noSPE hY1 hY2
    Inv.accRegs (fun s h => by simpa [hRn31, hd] using haligned s h) hRn31 hRn
    (fun s h => IsaWitness.ModelIface.Step.Export.TwoRunHaltedOff.haltedAt_false_of_debugOff
      (Inv.debugOff s h)) hready
    (fun pc s e t hI hR herr => ?_)
  obtain ⟨t', hok⟩ := IsaWitness.Release.TwoRun.LdpDecodeOk.ldp_decode_ok (real := real) x hsf hne hRn31 pc
    (hready s hI hR) (hbti s hI hR) (hlse s hI hR) (hcall s hI hR)
  rw [hok] at herr
  cases herr

end CertiFFI.Card.Rules.Release.TwoRun.LdpWordNs
