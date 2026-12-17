module
public import IsaWitness.Release.Export.TwoRunCycleKeep
public import CertiFFI.Generic.Card.LessThanBit.CT0Oblig
public import CertiFFI.Generic.Card.LessThanBit.CT0Card
public import CertiFFI.Generic.Card.LessThanBit.CT0CenLocs
public import IsaWitness.ModelIface.Arch.Export.QuietPoll
public import IsaWitness.Release.Export.S3Rebuild

/-! # CT0 O13a: the walk baseline across one card cycle

`walkBase_keep`: `WalkBase r0` survives a cycle whose end state agrees with its start on the
census locations (`CT0CenLocs.walkLocs`, the `Cen` decides), keeps `_EDSCR` and the four GIC/SPE
locations of `Mem_read`'s OK frame (`GICC_CTLR`, `SPESampleCounterPending/Valid`,
`__GIC_Active`), and leaves `__GIC_Pending` unchanged or `none` from a `QuietPend` start
(`GicPendingMono`). -/

@[expose] public section
namespace CertiFFI.Generic.Card.LessThanBit.CT0Scope
open Sail ArmFull IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Std.Cycle.InstrFrame
open CertiFFI.Generic.Card.LessThanBit CT0CenLocs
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
    exact (IsaWitness.Std.SimdAccess.agree_pstateField h f hm).symm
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
  have g : ∀ l ∈ walkLocs, l.copy s.regs t.regs = t.regs := fun l hl => hag l hl
  refine ⟨fun reg hr => ?_, ?_, hEd.trans hed, ?_, ?_, hGc.trans hgc, hSp.trans hsp,
    hSv.trans hsv, hGa.trans hga, hGp.trans hgp, ?_, ?_, ?_, ?_, ?_,
    (pinPS_of_agree hag).trans hps⟩
  · have hm : Loc.bBitVec_64 reg ∈ walkLocs := by
      simp only [walkLocs, List.mem_append, List.mem_map]
      exact .inl (.inl ⟨reg, walk64_of hr, rfl⟩)
    have := congrArg (fun q : Regs => q.bank_BitVec_64 reg) (g _ hm)
    simp only [Loc.copy] at this
    rw [← h64 reg hr]; simpa using this.symm
  all_goals first
    | (have := congrArg (fun q : Regs => q.bank_BitVec_128 ._VTTBR_EL2)
          (g (.bBitVec_128 ._VTTBR_EL2) (by decide))
       simp only [Loc.copy] at this; rw [← h128]; simpa using this.symm)
    | (have := congrArg (fun q : Regs => q.bank_BitVec_32 ._DBGPRCR)
          (g (.bBitVec_32 ._DBGPRCR) (by decide))
       simp only [Loc.copy] at this; rw [← hdp]; simpa using this.symm)
    | (have := congrArg (fun q : Regs => q.bank_BitVec_32 ._DBGOSDLR)
          (g (.bBitVec_32 ._DBGOSDLR) (by decide))
       simp only [Loc.copy] at this; rw [← hdo]; simpa using this.symm)
    | (have := congrArg (fun q : Regs => q.bank_Signal .DBGEN) (g (.bSignal .DBGEN) (by decide))
       simp only [Loc.copy] at this; rw [← hdb]; simpa using this.symm)
    | (have := congrArg (fun q : Regs => q.bank_Signal .SPIDEN)
          (g (.bSignal .SPIDEN) (by decide))
       simp only [Loc.copy] at this; rw [← hsi]; simpa using this.symm)
    | (have := congrArg (fun q : Regs => q.bank_Signal .RLPIDEN)
          (g (.bSignal .RLPIDEN) (by decide))
       simp only [Loc.copy] at this; rw [← hrl]; simpa using this.symm)
    | (have := congrArg (fun q : Regs => q.bank_Signal .RTPIDEN)
          (g (.bSignal .RTPIDEN) (by decide))
       simp only [Loc.copy] at this; rw [← hrt]; simpa using this.symm)
    | (have := congrArg (fun q : Regs => q.bank_Bool .__apply_effective_shareability)
          (g (.bBool .__apply_effective_shareability) (by decide))
       simp only [Loc.copy] at this; rw [← hsh]; simpa using this.symm)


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
  have g : ∀ l ∈ walkLocs, l.copy s.regs t.regs = t.regs := fun l hl => hag l hl
  refine ⟨fun reg hr => ?_, ?_, ?_, ?_, hGc.trans hgc, hSp.trans hsp,
    hSv.trans hsv, hGa.trans hga, hGp.trans hgp, ?_, ?_, ?_, ?_, ?_,
    (pinPS_of_agree hag).trans hps⟩
  · have hm : Loc.bBitVec_64 reg ∈ walkLocs := by
      simp only [walkLocs, List.mem_append, List.mem_map]
      exact .inl (.inl ⟨reg, walk64_of hr, rfl⟩)
    have := congrArg (fun q : Regs => q.bank_BitVec_64 reg) (g _ hm)
    simp only [Loc.copy] at this
    rw [← h64 reg hr]; simpa using this.symm
  all_goals first
    | (have := congrArg (fun q : Regs => q.bank_BitVec_128 ._VTTBR_EL2)
          (g (.bBitVec_128 ._VTTBR_EL2) (by decide))
       simp only [Loc.copy] at this; rw [← h128]; simpa using this.symm)
    | (have := congrArg (fun q : Regs => q.bank_BitVec_32 ._DBGPRCR)
          (g (.bBitVec_32 ._DBGPRCR) (by decide))
       simp only [Loc.copy] at this; rw [← hdp]; simpa using this.symm)
    | (have := congrArg (fun q : Regs => q.bank_BitVec_32 ._DBGOSDLR)
          (g (.bBitVec_32 ._DBGOSDLR) (by decide))
       simp only [Loc.copy] at this; rw [← hdo]; simpa using this.symm)
    | (have := congrArg (fun q : Regs => q.bank_Signal .DBGEN) (g (.bSignal .DBGEN) (by decide))
       simp only [Loc.copy] at this; rw [← hdb]; simpa using this.symm)
    | (have := congrArg (fun q : Regs => q.bank_Signal .SPIDEN)
          (g (.bSignal .SPIDEN) (by decide))
       simp only [Loc.copy] at this; rw [← hsi]; simpa using this.symm)
    | (have := congrArg (fun q : Regs => q.bank_Signal .RLPIDEN)
          (g (.bSignal .RLPIDEN) (by decide))
       simp only [Loc.copy] at this; rw [← hrl]; simpa using this.symm)
    | (have := congrArg (fun q : Regs => q.bank_Signal .RTPIDEN)
          (g (.bSignal .RTPIDEN) (by decide))
       simp only [Loc.copy] at this; rw [← hrt]; simpa using this.symm)
    | (have := congrArg (fun q : Regs => q.bank_Bool .__apply_effective_shareability)
          (g (.bBool .__apply_effective_shareability) (by decide))
       simp only [Loc.copy] at this; rw [← hsh]; simpa using this.symm)

section Census
open Sail.ConcurrencyInterfaceV1 ArmFull.Functions
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Regime IsaWitness.Release
open IsaWitness.Release.Export.CycleKeepsUser IsaWitness.Release.Export.CycleKeepsUserOk
open IsaWitness.Release.Export.CycleKeepsUserSplitPL IsaWitness.Release.Export.CycleKeepsUserSplitPT
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3Rebuild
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
