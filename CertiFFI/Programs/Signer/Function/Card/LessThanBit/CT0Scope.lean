module
public import CertiFFI.Card.Walk.Table
public import CertiFFI.Card.Walk.Table
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Oblig
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Card
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CenLocs
public import CertiFFI.Card.Bridge.ModelIface.Arch.Export.QuietPoll
public import CertiFFI.Card.Rules.Release.Export.S3Rebuild

/-! # CT0 O13a: the walk baseline across one card cycle

`walkBase_keep`: `WalkBase r0` survives a cycle whose end state agrees with its start on the
census locations (`CT0CenLocs.walkLocs`, the `Cen` decides), keeps `_EDSCR` and the four GIC/SPE
locations of `Mem_read`'s OK frame (`GICC_CTLR`, `SPESampleCounterPending/Valid`,
`__GIC_Active`), and leaves `__GIC_Pending` unchanged or `none` from a `QuietPend` start
(`GicPendingMono`). -/

open IsaWitness.Release.Export.TwoRunRegAgree (agree_bank128 agree_bank32 agree_bank64 agree_bankBool agree_bankOptIrq agree_bankSignal agree_bankVecBool32)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (avoidLocs userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.S3Rebuild (Start)
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0Scope
open IsaWitness.Release.Export.TwoRunRegAgree (agree_bank64 agree_bank128 agree_bank32 agree_bankSignal agree_bankBool agree_bankVecBool32 agree_bankOptIrq)
open Sail ArmFull IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Std.Cycle.InstrFrame
open CertiFFI.Programs.Signer.Function.Card.LessThanBit CT0CenLocs
set_option autoImplicit false

theorem walk64_of {reg : Bank_BitVec_64} (h : walkOff64 reg = true) : reg ∈ walk64 := by
  cases reg <;> first | decide | (simp [walkOff64] at h)

private theorem agree_get {ls : List Loc} {r r' : Regs} (h : Agree ls r r') {l : Loc}
    (hm : l ∈ ls) : l.copy r r' = r' := h l hm

theorem pinPS_of_agree {r r' : Regs} (h : Agree walkLocs r r') :
    pinPS r'.PSTATE = pinPS r.PSTATE := by
  have hf : ∀ f ∈ walkPS, PField.get f r'.PSTATE = PField.get f r.PSTATE := by
    intro f hf
    have hm : Loc.pstate f ∈ walkLocs := by
      simp only [walkLocs, List.mem_append, List.mem_map]
      exact .inr ⟨f, hf, rfl⟩
    exact (IsaWitness.Release.Export.TwoRunCycleKeep.agree_pstate h f hm).symm
  generalize r.PSTATE = p at hf ⊢
  generalize r'.PSTATE = p' at hf ⊢
  cases p
  cases p'
  simp only [pinPS, ProcState.mk.injEq, true_and]
  exact ⟨hf .D (by decide), hf .A (by decide), hf .I (by decide), hf .F (by decide),
    hf .EXLOCK (by decide), hf .PAN (by decide), hf .UAO (by decide), hf .DIT (by decide),
    hf .TCO (by decide), hf .PM (by decide), hf .PPEND (by decide), hf .ZA (by decide),
    hf .SM (by decide), hf .ALLINT (by decide), hf .IL (by decide), hf .SP (by decide),
    hf .Q (by decide), hf .GE (by decide), hf .SSBS (by decide), hf .J (by decide),
    hf .T (by decide), hf .E (by decide), hf .M (by decide)⟩

/-- `__GIC_Pending` across a cycle from a `QuietPend` start: unchanged or `none` (`GicPendingMono`)
leaves it `none`, i.e. unchanged. -/
theorem pending_keep {s t : State}
    (hq : IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend s.regs)
    (hm : Register.__GIC_Pending.get t.regs = none ∨
      Register.__GIC_Pending.get t.regs = Register.__GIC_Pending.get s.regs) :
    t.regs.bank_Option_InterruptID .__GIC_Pending =
      s.regs.bank_Option_InterruptID .__GIC_Pending := by
  have h1 : Register.__GIC_Pending.get s.regs = none := hq.1
  have e : Register.__GIC_Pending.get t.regs = Register.__GIC_Pending.get s.regs := by
    rcases hm with h | h
    · rw [h, h1]
    · exact h
  exact e

/-- **The walk baseline across a cycle.** -/
theorem walkBase_keep {r0 : Regs} {s t : State} (hW : WalkBase r0 s)
    (hag : Agree walkLocs s.regs t.regs)
    (hEd : t.regs.bank_BitVec_32 ._EDSCR = s.regs.bank_BitVec_32 ._EDSCR)
    (hGc : t.regs.bank_BitVec_32 .GICC_CTLR = s.regs.bank_BitVec_32 .GICC_CTLR)
    (hSp : t.regs.bank_Vector_Bool_32 .SPESampleCounterPending =
      s.regs.bank_Vector_Bool_32 .SPESampleCounterPending)
    (hSv : t.regs.bank_Vector_Bool_32 .SPESampleCounterValid =
      s.regs.bank_Vector_Bool_32 .SPESampleCounterValid)
    (hGa : t.regs.bank_Option_InterruptID .__GIC_Active =
      s.regs.bank_Option_InterruptID .__GIC_Active)
    (hGp : t.regs.bank_Option_InterruptID .__GIC_Pending =
      s.regs.bank_Option_InterruptID .__GIC_Pending) :
    WalkBase r0 t := by
  obtain ⟨h64, h128, hed, hdp, hdo, hgc, hsp, hsv, hga, hgp, hdb, hsi, hrl, hrt, hsh, hps⟩ := hW
  have hm : ∀ reg, walkOff64 reg = true → Loc.bBitVec_64 reg ∈ walkLocs := fun reg hr => by
    simp only [walkLocs, List.mem_append, List.mem_map]
    exact .inl (.inl ⟨reg, walk64_of hr, rfl⟩)
  exact ⟨fun reg hr => (agree_bank64 hag (hm reg hr)).symm.trans (h64 reg hr),
    (agree_bank128 hag (by decide)).symm.trans h128, hEd.trans hed,
    (agree_bank32 hag (by decide)).symm.trans hdp,
    (agree_bank32 hag (by decide)).symm.trans hdo, hGc.trans hgc, hSp.trans hsp,
    hSv.trans hsv, hGa.trans hga, hGp.trans hgp,
    (agree_bankSignal hag (by decide)).symm.trans hdb,
    (agree_bankSignal hag (by decide)).symm.trans hsi,
    (agree_bankSignal hag (by decide)).symm.trans hrl,
    (agree_bankSignal hag (by decide)).symm.trans hrt,
    (agree_bankBool hag (by decide)).symm.trans hsh,
    (pinPS_of_agree hag).trans hps⟩


/-- `walkBase_keep` for `WalkBaseM` (no `EDSCR`, rev 6.1). -/
theorem walkBaseM_keep {r0 : Regs} {s t : State} (hW : WalkBaseM r0 s)
    (hag : Agree walkLocs s.regs t.regs)
    (hGc : t.regs.bank_BitVec_32 .GICC_CTLR = s.regs.bank_BitVec_32 .GICC_CTLR)
    (hSp : t.regs.bank_Vector_Bool_32 .SPESampleCounterPending =
      s.regs.bank_Vector_Bool_32 .SPESampleCounterPending)
    (hSv : t.regs.bank_Vector_Bool_32 .SPESampleCounterValid =
      s.regs.bank_Vector_Bool_32 .SPESampleCounterValid)
    (hGa : t.regs.bank_Option_InterruptID .__GIC_Active =
      s.regs.bank_Option_InterruptID .__GIC_Active)
    (hGp : t.regs.bank_Option_InterruptID .__GIC_Pending =
      s.regs.bank_Option_InterruptID .__GIC_Pending) :
    WalkBaseM r0 t := by
  obtain ⟨h64, h128, hdp, hdo, hgc, hsp, hsv, hga, hgp, hdb, hsi, hrl, hrt, hsh, hps⟩ := hW
  have hm : ∀ reg, walkOff64 reg = true → Loc.bBitVec_64 reg ∈ walkLocs := fun reg hr => by
    simp only [walkLocs, List.mem_append, List.mem_map]
    exact .inl (.inl ⟨reg, walk64_of hr, rfl⟩)
  exact ⟨fun reg hr => (agree_bank64 hag (hm reg hr)).symm.trans (h64 reg hr),
    (agree_bank128 hag (by decide)).symm.trans h128, (agree_bank32 hag (by decide)).symm.trans hdp,
    (agree_bank32 hag (by decide)).symm.trans hdo, hGc.trans hgc, hSp.trans hsp,
    hSv.trans hsv, hGa.trans hga, hGp.trans hgp,
    (agree_bankSignal hag (by decide)).symm.trans hdb,
    (agree_bankSignal hag (by decide)).symm.trans hsi,
    (agree_bankSignal hag (by decide)).symm.trans hrl,
    (agree_bankSignal hag (by decide)).symm.trans hrt,
    (agree_bankBool hag (by decide)).symm.trans hsh,
    (pinPS_of_agree hag).trans hps⟩

section Census
open Sail.ConcurrencyInterfaceV1 ArmFull.Functions
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Regime IsaWitness.Release
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg CertiFFI.Card.Rules.Release.Export.S3Rebuild
open IsaWitness.Std.Release IsaWitness.Release.Export.CodeFetchView

/-- The census frame for `walkLocs`. -/
theorem walk_agree {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32} {sF : State}
    {als : List Loc} (B : Start real inv s c acc w sF)
    (hsubA : ∀ l ∈ avoidLocs, l ∈ als) (hsubW : ∀ l ∈ walkLocs, l ∈ als)
    (hav : FormAvoidsOkPL @scallPT userPcall inv als w) (hcyc : UserCycle real inv s t) :
    Agree walkLocs (seeReset s).regs t.regs :=
  IsaWitness.Release.Export.TwoRunCycleKeep.cycle_keeps_outside
      walkLocs_reach walkLocs_end B hsubA hsubW hav hcyc

end Census

end CT0Scope
