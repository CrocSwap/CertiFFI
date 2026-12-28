/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6Witness
public import CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
public import CertiFFI.Card.Walk.Table

/-!
# `CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6W2J`: the closure part `JX` across an `ObsKeep` step (T6 (3))

`jX_obsKeep`: the witness's closure facts `JX` (`CT0LdpCard.JW`: step readiness, the walk
non-public registers against `regsK`, `BTYPE = 0`, implementation parameters, census; `CoreJ`:
`ICNTR` off, non-secure) survive a cycle's bookkeeping and quiet draws (`CT0T6.ObsKeep`) into a
state with the word's core facts (`WordCore wW`). The registers the frame needs are all
`BookFree` (decided), so `ObsKeep.out` keeps them; the rest comes from `WordCore`. Not a CT0
claim.
-/

open IsaWitness.Release.Export.S3RebuildCfg (rebuildLocs)
@[expose] public section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6 (ObsKeep BookFree WordCore)
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6Witness (JX wW)
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6W2J
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
set_option autoImplicit false

/-- The walk non-public 64-bit registers (`walkNonPub64`), listed. -/
def wl64 : List Bank_BitVec_64 :=
  [.VTCR_EL2, .VTTBR, .MPAM0_EL1, ._MPAM1_EL1, .MPAM2_EL2, ._MPAM3_EL3, .MPAMHCR_EL2,
    .MPAMIDR_EL1, .MPAMSM_EL1, .MPAMVPM0_EL2, .MPAMVPM1_EL2, .MPAMVPM2_EL2, .MPAMVPM3_EL2,
    .MPAMVPM4_EL2, .MPAMVPM5_EL2, .MPAMVPM6_EL2, .MPAMVPM7_EL2, .MPAMVPMV_EL2, .MECID_P0_EL2,
    .MECID_P1_EL2, .VMECID_P_EL2, .MECID_A0_EL2, .MECID_A1_EL2, .VMECID_A_EL2, .MECID_RL_A_EL3,
    .MAIR2_EL3, .PIR_EL3, .SCTLR2_EL3, .POR_EL0, .POR_EL1, .POR_EL2, .POR_EL3, .MDCCSR_EL0,
    .OSLSR_EL1, .OSDLR_EL1, .MDCR_EL3, ._SDER32_EL3, .SDER32_EL2, .DBGPRCR_EL1]

theorem mem_wl64 : ∀ reg : Bank_BitVec_64,
    CertiFFI.Card.Rules.Release.TwoRun.walkNonPub64 reg = true → reg ∈ wl64 := by
  intro reg hreg
  cases reg <;> (try cases hreg) <;> decide

/-- `PSTATE` fields `walkNonPubPS` keeps. -/
def psKept : List PField :=
  [.D, .A, .I, .F, .EXLOCK, .PAN, .UAO, .DIT, .TCO, .PM, .PPEND, .ZA, .SM, .ALLINT, .IL, .SP,
    .Q, .GE, .SSBS, .J, .T, .E, .M]

/-- The registers of `WalkNonPubEq`, as locations. -/
def wLocs : List Loc :=
  wl64.map Loc.bBitVec_64 ++ psKept.map Loc.pstate ++
  [.bBitVec_128 ._VTTBR_EL2, .bBitVec_32 ._DBGPRCR, .bBitVec_32 ._DBGOSDLR,
    .bBitVec_32 .GICC_CTLR, .bVector_Bool_32 .SPESampleCounterPending,
    .bVector_Bool_32 .SPESampleCounterValid, .bOption_InterruptID .__GIC_Active,
    .bOption_InterruptID .__GIC_Pending, .bSignal .DBGEN, .bSignal .SPIDEN, .bSignal .RLPIDEN,
    .bSignal .RTPIDEN, .bBool .__apply_effective_shareability]

theorem wLocs_free : ∀ l ∈ wLocs, BookFree l = true := by decide +kernel

theorem rebuildLocs_free : ∀ l ∈ rebuildLocs, BookFree l = true := by decide +kernel

theorem agree_of_free {ls : List Loc} {s t : State} (hf : ∀ l ∈ ls, BookFree l = true)
    (hk : ObsKeep s t) : Agree ls s.regs t.regs := fun l hl => hk.out l (hf l hl)

/-- `walkNonPubPS` from agreement on the kept `PSTATE` fields. -/
theorem walkNonPubPS_of_agree {r r' : Regs} (h : Agree wLocs r r') :
    CT0LdpCard.walkNonPubPS r.PSTATE = CT0LdpCard.walkNonPubPS r'.PSTATE := by
  have gD := IsaWitness.Release.Export.TwoRunCycleKeep.agree_pstate h .D (by decide +kernel)
  have gA := IsaWitness.Release.Export.TwoRunCycleKeep.agree_pstate h .A (by decide +kernel)
  have gI := IsaWitness.Release.Export.TwoRunCycleKeep.agree_pstate h .I (by decide +kernel)
  have gF := IsaWitness.Release.Export.TwoRunCycleKeep.agree_pstate h .F (by decide +kernel)
  have gEXLOCK := IsaWitness.Release.Export.TwoRunCycleKeep.agree_pstate h .EXLOCK (by decide +kernel)
  have gPAN := IsaWitness.Release.Export.TwoRunCycleKeep.agree_pstate h .PAN (by decide +kernel)
  have gUAO := IsaWitness.Release.Export.TwoRunCycleKeep.agree_pstate h .UAO (by decide +kernel)
  have gDIT := IsaWitness.Release.Export.TwoRunCycleKeep.agree_pstate h .DIT (by decide +kernel)
  have gTCO := IsaWitness.Release.Export.TwoRunCycleKeep.agree_pstate h .TCO (by decide +kernel)
  have gPM := IsaWitness.Release.Export.TwoRunCycleKeep.agree_pstate h .PM (by decide +kernel)
  have gPPEND := IsaWitness.Release.Export.TwoRunCycleKeep.agree_pstate h .PPEND (by decide +kernel)
  have gZA := IsaWitness.Release.Export.TwoRunCycleKeep.agree_pstate h .ZA (by decide +kernel)
  have gSM := IsaWitness.Release.Export.TwoRunCycleKeep.agree_pstate h .SM (by decide +kernel)
  have gALLINT := IsaWitness.Release.Export.TwoRunCycleKeep.agree_pstate h .ALLINT (by decide +kernel)
  have gIL := IsaWitness.Release.Export.TwoRunCycleKeep.agree_pstate h .IL (by decide +kernel)
  have gSP := IsaWitness.Release.Export.TwoRunCycleKeep.agree_pstate h .SP (by decide +kernel)
  have gQ := IsaWitness.Release.Export.TwoRunCycleKeep.agree_pstate h .Q (by decide +kernel)
  have gGE := IsaWitness.Release.Export.TwoRunCycleKeep.agree_pstate h .GE (by decide +kernel)
  have gSSBS := IsaWitness.Release.Export.TwoRunCycleKeep.agree_pstate h .SSBS (by decide +kernel)
  have gJ := IsaWitness.Release.Export.TwoRunCycleKeep.agree_pstate h .J (by decide +kernel)
  have gT := IsaWitness.Release.Export.TwoRunCycleKeep.agree_pstate h .T (by decide +kernel)
  have gE := IsaWitness.Release.Export.TwoRunCycleKeep.agree_pstate h .E (by decide +kernel)
  have gM := IsaWitness.Release.Export.TwoRunCycleKeep.agree_pstate h .M (by decide +kernel)
  unfold CT0LdpCard.walkNonPubPS CertiFFI.Card.Rules.Release.TwoRun.walkNonPubPS
  revert gD gA gI gF gEXLOCK gPAN gUAO gDIT gTCO gPM gPPEND gZA gSM gALLINT gIL gSP gQ gGE
    gSSBS gJ gT gE gM
  cases r.PSTATE
  cases r'.PSTATE
  simp only [PField.get]
  intros
  simp_all

/-- `WalkNonPubEq` from agreement on `wLocs`. -/
theorem walkNonPubEq_of_agree {r r' : Regs} (h : Agree wLocs r r') :
    CT0LdpCard.WalkNonPubEq r r' := by
  have e := fun (l : Loc) (hl : l ∈ wLocs) => h l hl
  refine ⟨fun reg hr => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    walkNonPubPS_of_agree h⟩
  · have hm : Loc.bBitVec_64 reg ∈ wLocs :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (mem_wl64 reg hr)))
    simpa [Loc.copy] using (congrArg (fun q : Regs => q.bank_BitVec_64 reg) (e _ hm))
  · simpa [Loc.copy] using (congrArg (fun q : Regs => q.bank_BitVec_128 ._VTTBR_EL2)
      (e (.bBitVec_128 ._VTTBR_EL2) (by decide +kernel)))
  · simpa [Loc.copy] using (congrArg (fun q : Regs => q.bank_BitVec_32 ._DBGPRCR)
      (e (.bBitVec_32 ._DBGPRCR) (by decide +kernel)))
  · simpa [Loc.copy] using (congrArg (fun q : Regs => q.bank_BitVec_32 ._DBGOSDLR)
      (e (.bBitVec_32 ._DBGOSDLR) (by decide +kernel)))
  · simpa [Loc.copy] using (congrArg (fun q : Regs => q.bank_BitVec_32 .GICC_CTLR)
      (e (.bBitVec_32 .GICC_CTLR) (by decide +kernel)))
  · simpa [Loc.copy] using (congrArg
      (fun q : Regs => q.bank_Vector_Bool_32 .SPESampleCounterPending)
      (e (.bVector_Bool_32 .SPESampleCounterPending) (by decide +kernel)))
  · simpa [Loc.copy] using (congrArg
      (fun q : Regs => q.bank_Vector_Bool_32 .SPESampleCounterValid)
      (e (.bVector_Bool_32 .SPESampleCounterValid) (by decide +kernel)))
  · simpa [Loc.copy] using (congrArg (fun q : Regs => q.bank_Option_InterruptID .__GIC_Active)
      (e (.bOption_InterruptID .__GIC_Active) (by decide +kernel)))
  · simpa [Loc.copy] using (congrArg (fun q : Regs => q.bank_Option_InterruptID .__GIC_Pending)
      (e (.bOption_InterruptID .__GIC_Pending) (by decide +kernel)))
  · simpa [Loc.copy] using (congrArg (fun q : Regs => q.bank_Signal .DBGEN)
      (e (.bSignal .DBGEN) (by decide +kernel)))
  · simpa [Loc.copy] using (congrArg (fun q : Regs => q.bank_Signal .SPIDEN)
      (e (.bSignal .SPIDEN) (by decide +kernel)))
  · simpa [Loc.copy] using (congrArg (fun q : Regs => q.bank_Signal .RLPIDEN)
      (e (.bSignal .RLPIDEN) (by decide +kernel)))
  · simpa [Loc.copy] using (congrArg (fun q : Regs => q.bank_Signal .RTPIDEN)
      (e (.bSignal .RTPIDEN) (by decide +kernel)))
  · simpa [Loc.copy] using (congrArg (fun q : Regs => q.bank_Bool .__apply_effective_shareability)
      (e (.bBool .__apply_effective_shareability) (by decide +kernel)))

/-- `WalkNonPubEq` composes. -/
theorem walkNonPubEq_trans {a b c : Regs} (h1 : CT0LdpCard.WalkNonPubEq a b)
    (h2 : CT0LdpCard.WalkNonPubEq b c) : CT0LdpCard.WalkNonPubEq a c := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩ := h2
  exact ⟨fun reg hr => (a1 reg hr).trans (b1 reg hr), a2.trans b2, a3.trans b3, a4.trans b4,
    a5.trans b5, a6.trans b6, a7.trans b7, a8.trans b8, a9.trans b9, a10.trans b10,
    a11.trans b11, a12.trans b12, a13.trans b13, a14.trans b14, a15.trans b15⟩

/-- **The `JX` frame**: `JX` survives an `ObsKeep` step into a state with the word's core
facts. -/
theorem jX_obsKeep {s t : State} (h : JX s) (hk : ObsKeep s t) (hc : WordCore wW t) :
    JX t := by
  obtain ⟨⟨-, hw, -, hp, hcen⟩, -⟩ := h
  have hR : Agree rebuildLocs s.regs t.regs := agree_of_free rebuildLocs_free hk
  have hW : Agree wLocs s.regs t.regs := agree_of_free wLocs_free hk
  refine ⟨⟨⟨hc.off, hc.user, ⟨hc.emu, hc.edesr⟩, hc.btt⟩, walkNonPubEq_trans hw
    (walkNonPubEq_of_agree hW), hc.btype, ?_, ?_⟩, hc.icntr, hc.ns⟩
  · exact IsaWitness.Std.Cycle.InstrFrame.params_of_agree hR (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hp
  · exact IsaWitness.Release.Export.CycleKeepsUser.census_of_agree
      (fun l hl => hR l (IsaWitness.Release.Export.S3RebuildCfg.keepLocs_sub l hl)) hcen

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6W2J
