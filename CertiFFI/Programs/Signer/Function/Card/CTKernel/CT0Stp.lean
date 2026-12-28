/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.StpFacts
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScIsZeroDecode

/-! Private store facts across the register and fetch frames of a CT0 word. -/
open IsaWitness.Release.Export.KitLdpPost (baseVal_see)
open IsaWitness.Release.Export.KitStpExact (before)
open IsaWitness.Release.TwoRun.LdpReadFacts (bigEndPre_of_userCtx)
open IsaWitness.Release.TwoRun.StpWord (Facts WriteEvents addr seen start)
open IsaWitness.Release.Export.KitLdpPost (baseVal)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Stp
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Mem.Store
open IsaWitness.Release.TwoRun IsaWitness.ModelIface.Step.TwoRun
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0AsmFrame
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.LdpReadFactsAgree
open StpWord LdpReadFacts
set_option autoImplicit false
set_option maxHeartbeats 1600000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads

variable {allow : Nat → Prop}
variable {s t : State} {w : BitVec 32} {pub : Nat → Prop} {va : BitVec 64}

private theorem free : ∀ l ∈ IsaWitness.Release.Export.S3RebuildCfg.rebuildLocs, BookFree l = true := by decide +kernel

theorem move (hag : Agree IsaWitness.Release.Export.S3RebuildCfg.rebuildLocs s.regs t.regs)
    (hm : t.mem = s.mem) (hv : ViewKeep.ViewKeep s t)
    (wc : WordCore w t) (enc : t.regs.«__ThisInstrEnc» ≠ .__T16)
    (h : Facts pub va s allow) : Facts pub va t allow := by
  have step : StepReady t := ⟨wc.off,wc.user,⟨wc.emu,wc.edesr⟩,wc.btt⟩
  have hle := IsaWitness.Release.Export.S3RebuildMem.littleEndian_of_agree hag
    (bigEndPre_of_userCtx h.scope.1.abortReady.phase.1.user) (bigEndPre_of_userCtx wc.user)
    h.backed.littleEndian
  exact ⟨ldpScope_of_agree hag hm hv step wc.ns enc
    (IsaWitness.Std.Leak.FetchND.V3.hde_of_off wc.off) h.scope,
    IsaWitness.Release.TwoRun.DataBackedFrame.dataMemoryBacked_of_cfg_mem hv.cfg hm hle h.backed,
    h.dest.regs hv.cfg hm, h.low, fun i hi => hv.leaf _ (h.normal i hi), h.align⟩

theorem reg (h : Facts pub va s allow) (hk : ObsKeep s t) (hm : t.mem = s.mem)
    (wc : WordCore w t) (enc : t.regs.«__ThisInstrEnc» ≠ .__T16) :
    Facts pub va t allow :=
  move (fun l hl => hk.out l (free l hl)) hm hk.view wc enc h

theorem fetch {c : Cfg} {pa : Nat} {upd : Option LeafUpdate}
    (h : Facts pub va s allow) (hk : ObsKeep s t)
    (hc : cfgAt { s with regs := fetchInstrRegs s.regs none } s.regs._PC = some c)
    (ok : okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,upd))
    (hm : t.mem = applyUpdate c.ee s.mem upd)
    (old : WordCore w s) (wc : WordCore w t) (enc : t.regs.«__ThisInstrEnc» ≠ .__T16) :
    Facts pub va t allow := by
  rw [LineCert.FetchReadyOfReady.cfgAt_fetchInstrRegs_none] at hc
  let u := {s with mem := applyUpdate c.ee s.mem upd}
  have eq : t.mem = u.mem := hm
  exact move (s := u) (fun l hl => hk.out l (free l hl)) eq
    (ViewKeep.viewKeep_of_cfg_mem (fun y => (hk.view.cfg y).trans
      (cfgAt_with_mem s _ y).symm) eq) wc enc (CertiFFI.Card.Rules.Release.TwoRun.StpWord.Facts.update h hc ok old.sep)

open IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset
open IsaWitness.Release.Export.KitLdpPost IsaWitness.Release.Export.KitStpExact KitTwoRunStep CT0KernelEnv
open Sail.ConcurrencyInterfaceV1

theorem agreeSeen {pub : List Loc} (h : Agree pub s.regs t.regs) :
    Agree pub (seen s).regs (seen t).regs := by
  intro l hl
  have e := h l hl
  change l.copy { s.regs with bank_Int := s.regs.bank_Int.set .SEE form.seeIndex }
    { t.regs with bank_Int := t.regs.bank_Int.set .SEE form.seeIndex } =
    { t.regs with bank_Int := t.regs.bank_Int.set .SEE form.seeIndex }
  have r := congrArg (fun q : Regs => {q with bank_Int := q.bank_Int.set .SEE form.seeIndex}) e
  cases l with
  | bInt k =>
    have eq := congrArg (fun q : Regs => q.bank_Int k) e
    simp only [Loc.copy, RegMap.set, ↓reduceIte] at eq
    simp only [Loc.copy]
    congr 1
    funext i
    simp only [RegMap.set]
    by_cases hi : i = k
    · subst i
      split <;> simp_all
    simp [hi]
  | field f => cases f <;> simpa [Loc.copy] using r
  | _ => simpa [Loc.copy] using r

theorem walkStart (x : Fields) (h : WalkCongr.WalkRegsEqHDE s.regs t.regs) :
    WalkCongr.WalkRegsEqHDE (start x s).regs (start x t).regs := by
  unfold start before
  rw [IsaWitness.Release.Export.KitTwoRunStep.skipState_regs,IsaWitness.Release.Export.KitTwoRunStep.skipState_regs]
  obtain ⟨a,b,c⟩ := h
  refine ⟨⟨a.pstate,a.feat,a.variant,a.tstate,a.b64,a.b128,a.b32,a.b2,?_,a.bBool,
    a.bVecBool32,a.bOptIrq,a.bSignal⟩,b,c⟩
  intro k hk
  change (s.regs.bank_Int.set .SEE form.seeIndex) k = (t.regs.bank_Int.set .SEE form.seeIndex) k
  simp only [RegMap.set]
  split
  · rfl
  exact a.bInt k hk

theorem postEq (x : Fields) (h : Debug.Off s) : IsaWitness.Release.TwoRun.StpWord.postRegs x s = (seen s).regs := by
  have off : Register.SPESampleInFlight.get (seen s).regs = false := h.speIdle
  simp only [IsaWitness.Release.TwoRun.StpWord.postRegs,IsaWitness.Release.Export.KitStp.stpRegs,Bool.false_eq_true,↓reduceIte,off]

theorem sysNs : ∀ l ∈ sysReadsNs, l ∈ cyclePubE ∧ ∀ i, l ≠ Loc.gpr i := by
  intro l hl
  exact ⟨by revert l hl; decide +kernel,by revert l hl; decide +kernel⟩

theorem addrSame (x : Fields) (rn : x.Rn.toNat ≠ 31)
    (h : ∀ i : x.Rn.toNat < 31, s.regs.gpr[x.Rn.toNat]'i = t.regs.gpr[x.Rn.toNat]'i) :
    addr x s = addr x t := by
  have lt : x.Rn.toNat < 31 := by have := x.Rn.isLt; omega
  simp only [addr,baseVal,rn,↓reduceIte,IsaWitness.Forms.Impl.Forms.AddSubShift.rd64]
  rw [show (seen s).regs.gpr = s.regs.gpr from rfl, show (seen t).regs.gpr = t.regs.gpr from rfl]
  simp [lt,h lt]

open CT0ScIsZero IsaWitness.Forms.Impl IsaWitness.Forms
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open CertiFFI.Card.Rules.Release.Export.SvebM1b
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
local notation "I₀" => (IsaWitness.Forms.Export.instance
  (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))

theorem pairedAtBase (events : WriteEvents) (x : Fields) (sf : x.sf = 1#1)
    (good : ovST x = false) (f : Nat → Bool)
    (sec : Nat → Prop) (r0 : Regs) (X : State → Prop)
    (a : ∀ s, X s → AluExtra s) (facts : ∀ s, X s → Facts (fun p => ¬ sec p) (addr x s) s)
    (sp : ∀ s, X s → x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (seen s).regs = false)
    (same : ∀ s t, SLow (kernelDLab f sec (data.encode x) r0 X) s t → addr x s = addr x t) :
    let D := kernelDLab f sec (data.encode x) r0 X
    SPairM eraseValue D D (kernelELab f sec (fun _ => True)) Eq
      (__DecodeExecute (real := Rat) .__A64 (data.encode x) : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 (data.encode x)) ∧
      ∀ s, D.sinv s → ∃ u, (__DecodeExecute (real := Rat) .__A64 (data.encode x) :
        SailM Unit) s = .ok () u := by
  intro D
  have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid form data rfl
  letI := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch.Kit_LoadStore_Reads
  refine IsaWitness.Release.TwoRun.StpWord.decode (L := kernelLab f sec) (I := D.sinv) (J := fun s => EndCore s ∧ True)
    events hv sf good (fun s h => sp s h.2.2) ?_ ?_ ?_ ?_ ?_ (fun _ _ => trivial) ?_
  · intro s hs
    have u := hs.1.user
    obtain ⟨_,see,impl,census⟩ := a _ hs.2.2
    exact CertiFFI.Card.Rules.Release.TwoRun.StpWord.Facts.ready (facts s hs.2.2)
      ⟨u.el0,u.aarch64,u.aa64el0,see ▸ (by decide),(fun k hk => nomatch hk),
        u.noAArch32Above,impl,u.securityEncoding,census⟩
      hs.1.off (btiFault_of_btype hs.1.btype _ rfl)
  · intro s hs
    exact (CertiFFI.Card.Rules.Release.TwoRun.StpWord.Facts.starting x (facts s hs.2.2)).scope.1
  · intro s hs
    have h := (CertiFFI.Card.Rules.Release.TwoRun.StpWord.Facts.starting x (facts s hs.2.2))
    exact h.dest.privatePlan h.normal
  · intro s t h
    have ag := agreeSeen (s := s) (t := t) h.1.regs
    refine ⟨⟨ag,h.1.choice,h.1.occ,h.1.mem,trivial,trivial⟩,
      fun l hl => ag l (kernelPub_of_cyclePubE f (sysNs l hl).1 (sysNs l hl).2),
      walkStart x (kernelD_walk (secGpr := f) (sec := sec) (r0 := r0) (w := data.encode x)
        (DExtra := X) h),same s t h⟩
  · intro s t h
    rw [postEq x h.2.1.1.off,postEq x h.2.2.1.off]
    exact agreeSeen h.1.regs
  · intro s u h eq
    rw [postEq x h.1.off] at eq
    have l := load_of_core h.1 h.2.1 (a s h.2.2)
    have hs := (loadInv_core r0).2.2.2.2 form.seeIndex s l
    exact ⟨end_of_load_regs hs eq,trivial⟩

theorem pairedAt (events : WriteEvents) (x : Fields) (sf : x.sf = 1#1)
    (good : ovST x = false) (rn : x.Rn.toNat ≠ 31) (f : Nat → Bool)
    (sec : Nat → Prop) (r0 : Regs) (X : State → Prop)
    (a : ∀ s, X s → AluExtra s) (facts : ∀ s, X s → Facts (fun p => ¬ sec p) (addr x s) s)
    (same : ∀ s t, SLow (kernelDLab f sec (data.encode x) r0 X) s t → addr x s = addr x t) :
    let D := kernelDLab f sec (data.encode x) r0 X
    SPairM eraseValue D D (kernelELab f sec (fun _ => True)) Eq
      (__DecodeExecute (real := Rat) .__A64 (data.encode x) : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 (data.encode x)) ∧
      ∀ s, D.sinv s → ∃ u, (__DecodeExecute (real := Rat) .__A64 (data.encode x) :
        SailM Unit) s = .ok () u := by
  exact pairedAtBase events x sf good f sec r0 X a facts
    (fun _ _ e => False.elim (rn e)) same

theorem pairedWord (events : WriteEvents) (x : Fields) (sf : x.sf = 1#1)
    (good : ovST x = false) (rn : x.Rn.toNat ≠ 31) (f : Nat → Bool)
    (src : ∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat,hn⟩ ∈ kernelPub f)
    (sec : Nat → Prop) (r0 : Regs) (X : State → Prop)
    (a : ∀ s, X s → AluExtra s) (facts : ∀ s, X s → Facts (fun p => ¬ sec p) (addr x s) s) :
    let D := kernelDLab f sec (data.encode x) r0 X
    SPairM eraseValue D D (kernelELab f sec (fun _ => True)) Eq
      (__DecodeExecute (real := Rat) .__A64 (data.encode x) : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 (data.encode x)) ∧
      ∀ s, D.sinv s → ∃ u, (__DecodeExecute (real := Rat) .__A64 (data.encode x) :
        SailM Unit) s = .ok () u := by
  refine pairedAt events x sf good rn f sec r0 X a facts ?_
  intro s t h
  exact addrSame x rn (fun i => IsaWitness.Std.agree_gpr h.1.regs _ (src i))

theorem addrObs (x : Fields) (rn : x.Rn.toNat ≠ 31) (hk : ObsKeep s t) :
    addr x t = addr x s :=
  addrSame x rn (by intro i; rw [gpr_eq hk])

theorem addrReset (x : Fields) (s : State) :
    addr x (seeReset s) = baseVal x.Rn s.regs + offset x := by
  unfold addr seen seeReset
  rw [baseVal_see,baseVal_see]

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Stp
end
