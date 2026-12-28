/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.ScalarStoreFacts
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScIsZeroDecode

/-! Private store facts across the register and fetch frames of a CT0 word. -/
open IsaWitness.Release.Export.KitStoreExact (before)
open IsaWitness.Release.Export.KitTwoRunStep (skipState_choiceOcc_congr)
open IsaWitness.Release.TwoRun.LdpReadFacts (bigEndPre_of_userCtx)
open IsaWitness.Release.TwoRun.ScalarStore (Facts Op WriteEvents addr n seen start word)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Scalar
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Mem.Store
open IsaWitness.Release.TwoRun IsaWitness.ModelIface.Step.TwoRun
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0AsmFrame
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.LdpReadFactsAgree
open ScalarStore LdpReadFacts
set_option autoImplicit false
set_option maxHeartbeats 1600000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads

variable {allow : Nat → Prop}
variable {len alignment : Nat} {s t : State} {w : BitVec 32} {pub : Nat → Prop} {va : BitVec 64}

private theorem free : ∀ l ∈ IsaWitness.Release.Export.S3RebuildCfg.rebuildLocs, BookFree l = true := by decide +kernel

theorem move (hag : Agree IsaWitness.Release.Export.S3RebuildCfg.rebuildLocs s.regs t.regs)
    (hm : t.mem = s.mem) (hv : ViewKeep.ViewKeep s t)
    (wc : WordCore w t) (enc : t.regs.«__ThisInstrEnc» ≠ .__T16)
    (h : Facts pub va len s alignment allow) : Facts pub va len t alignment allow := by
  have step : StepReady t := ⟨wc.off,wc.user,⟨wc.emu,wc.edesr⟩,wc.btt⟩
  have hle := IsaWitness.Release.Export.S3RebuildMem.littleEndian_of_agree hag
    (bigEndPre_of_userCtx h.scope.1.abortReady.phase.1.user) (bigEndPre_of_userCtx wc.user)
    h.backed.littleEndian
  exact ⟨ldpScope_of_agree hag hm hv step wc.ns enc
    (IsaWitness.Std.Leak.FetchND.V3.hde_of_off wc.off) h.scope,
    IsaWitness.Release.TwoRun.DataBackedFrame.dataMemoryBacked_of_cfg_mem hv.cfg hm hle h.backed,
    h.dest.regs hv.cfg hm, h.low, fun i hi => hv.leaf _ (h.normal i hi), h.size, h.align⟩

theorem reg (h : Facts pub va len s alignment allow) (hk : ObsKeep s t) (hm : t.mem = s.mem)
    (wc : WordCore w t) (enc : t.regs.«__ThisInstrEnc» ≠ .__T16) :
    Facts pub va len t alignment allow :=
  move (fun l hl => hk.out l (free l hl)) hm hk.view wc enc h

theorem fetch {c : Cfg} {pa : Nat} {upd : Option LeafUpdate}
    (h : Facts pub va len s alignment allow) (hk : ObsKeep s t)
    (hc : cfgAt { s with regs := fetchInstrRegs s.regs none } s.regs._PC = some c)
    (ok : okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa,upd))
    (hm : t.mem = applyUpdate c.ee s.mem upd)
    (old : WordCore w s) (wc : WordCore w t) (enc : t.regs.«__ThisInstrEnc» ≠ .__T16) :
    Facts pub va len t alignment allow := by
  rw [LineCert.FetchReadyOfReady.cfgAt_fetchInstrRegs_none] at hc
  let u := {s with mem := applyUpdate c.ee s.mem upd}
  have eq : t.mem = u.mem := hm
  exact move (s := u) (fun l hl => hk.out l (free l hl)) eq
    (ViewKeep.viewKeep_of_cfg_mem (fun y => (hk.view.cfg y).trans
      (cfgAt_with_mem s _ y).symm) eq) wc enc (CertiFFI.Card.Rules.Release.TwoRun.ScalarStore.Facts.update h hc ok old.sep)

open IsaWitness.Forms.TwoRun
open IsaWitness.Release.Export.KitStore IsaWitness.Release.Export.KitStoreExact KitTwoRunStep CT0KernelEnv
open Sail.ConcurrencyInterfaceV1

theorem agreeSeen (x : Op) {pub : List Loc} (h : Agree pub s.regs t.regs) :
    Agree pub (seen x s).regs (seen x t).regs := by
  intro l hl
  have e := h l hl
  change l.copy { s.regs with bank_Int := s.regs.bank_Int.set .SEE x.form.seeIndex }
    { t.regs with bank_Int := t.regs.bank_Int.set .SEE x.form.seeIndex } =
    { t.regs with bank_Int := t.regs.bank_Int.set .SEE x.form.seeIndex }
  have r := congrArg (fun q : Regs => {q with bank_Int := q.bank_Int.set .SEE x.form.seeIndex}) e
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

theorem walkStart (x : Op) (h : WalkCongr.WalkRegsEqHDE s.regs t.regs) :
    WalkCongr.WalkRegsEqHDE (start x s).regs (start x t).regs := by
  unfold start before
  rw [IsaWitness.Release.Export.KitTwoRunStep.skipState_regs,IsaWitness.Release.Export.KitTwoRunStep.skipState_regs]
  obtain ⟨a,b,c⟩ := h
  refine ⟨⟨a.pstate,a.feat,a.variant,a.tstate,a.b64,a.b128,a.b32,a.b2,?_,a.bBool,
    a.bVecBool32,a.bOptIrq,a.bSignal⟩,b,c⟩
  intro k hk
  change (s.regs.bank_Int.set .SEE x.form.seeIndex) k = (t.regs.bank_Int.set .SEE x.form.seeIndex) k
  simp only [RegMap.set]
  split
  · rfl
  exact a.bInt k hk

theorem postEq (x : Op) (h : Debug.Off s) : IsaWitness.Release.TwoRun.ScalarStore.postRegs x s = (seen x s).regs := by
  have off : Register.SPESampleInFlight.get (seen x s).regs = false := h.speIdle
  simp only [IsaWitness.Release.TwoRun.ScalarStore.postRegs,IsaWitness.Release.Export.KitStore.storeRegs,Bool.false_eq_true,↓reduceIte,off]

theorem sysNs : ∀ l ∈ sysReadsNs, l ∈ cyclePubE ∧ ∀ i, l ≠ Loc.gpr i := by
  intro l hl
  exact ⟨by revert l hl; decide +kernel,by revert l hl; decide +kernel⟩

theorem addrSame (x : Op) (rn : x.rn.toNat ≠ 31)
    (h : ∀ i : x.rn.toNat < 31, s.regs.gpr[x.rn.toNat]'i = t.regs.gpr[x.rn.toNat]'i) :
    addr x s = addr x t := by
  have lt : x.rn.toNat < 31 := by have := x.rn.isLt; omega
  simp only [addr,IsaWitness.Forms.Impl.Forms.AddSubShift.rd64]
  rw [show (seen x s).regs.gpr = s.regs.gpr from rfl, show (seen x t).regs.gpr = t.regs.gpr from rfl]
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

theorem pairedAt (events : WriteEvents) (x : Op)
    {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (hv : FormValid x.data Q V) (lt : -1 < x.form.seeIndex) (floor : x.form.seeFloor = none)
    (f : Nat → Bool)
    (sec : Nat → Prop) (r0 : Regs) (X : State → Prop)
    (a : ∀ s, X s → AluExtra s) (facts : ∀ s, X s → Facts (fun p => ¬ sec p) (addr x s) (n x) s)
    (same : ∀ s t, SLow (kernelDLab f sec (word x) r0 X) s t → addr x s = addr x t) :
    let D := kernelDLab f sec (word x) r0 X
    SPairM eraseValue D D (kernelELab f sec (fun _ => True)) Eq
      (__DecodeExecute (real := Rat) .__A64 (word x) : SailM Unit)
      (__DecodeExecute (real := Rat) .__A64 (word x)) ∧
      ∀ s, D.sinv s → ∃ u, (__DecodeExecute (real := Rat) .__A64 (word x) :
        SailM Unit) s = .ok () u := by
  intro D
  letI := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch.Kit_LoadStore_Reads
  refine IsaWitness.Release.TwoRun.ScalarStore.decode (L := kernelLab f sec) (I := D.sinv) (J := fun s => EndCore s ∧ True)
    events hv ?_ ?_ ?_ ?_ ?_ (fun _ _ => trivial) ?_
  · intro s hs
    have u := hs.1.user
    obtain ⟨_,see,impl,census⟩ := a _ hs.2.2
    exact CertiFFI.Card.Rules.Release.TwoRun.ScalarStore.Facts.ready (facts s hs.2.2)
      ⟨u.el0,u.aarch64,u.aa64el0,see ▸ lt,(fun k hk => by simp [floor] at hk),
        u.noAArch32Above,impl,u.securityEncoding,census⟩
      hs.1.off (btiFault_of_btype hs.1.btype _ rfl)
  · intro s hs
    exact (CertiFFI.Card.Rules.Release.TwoRun.ScalarStore.Facts.starting x (facts s hs.2.2)).scope.1
  · intro s hs
    have h := (CertiFFI.Card.Rules.Release.TwoRun.ScalarStore.Facts.starting x (facts s hs.2.2))
    exact h.dest.privatePlan h.normal
  · intro s t h
    have ag := agreeSeen x (s := s) (t := t) h.1.regs
    refine ⟨⟨ag,h.1.choice,skipState_choiceOcc_congr [x.k1,x.k2,x.k3] h.1.occ,h.1.mem,trivial,trivial⟩,
      fun l hl => ag l (kernelPub_of_cyclePubE f (sysNs l hl).1 (sysNs l hl).2),
      walkStart x (kernelD_walk (secGpr := f) (sec := sec) (r0 := r0) (w := word x)
        (DExtra := X) h),same s t h⟩
  · intro s t h
    rw [postEq x h.2.1.1.off,postEq x h.2.2.1.off]
    exact agreeSeen x h.1.regs
  · intro s u h eq
    rw [postEq x h.1.off] at eq
    have l := load_of_core h.1 h.2.1 (a s h.2.2)
    have hs := (loadInv_core r0).2.2.2.2 x.form.seeIndex s l
    exact ⟨end_of_load_regs hs eq,trivial⟩


theorem addrObs (x : Op) (hk : ObsKeep s t) : addr x t = addr x s :=
  addrSame x x.base (by intro i; rw [gpr_eq hk])

open IsaWitness.Forms.Impl.Forms.LoadStore

def str (x : StrImmU.Fields) (rn : x.Rn.toNat ≠ 31) : Op :=
  ⟨StrImmU.form,StrImmU.data,x,StrImmU.execSpec,StrImmU.dsz x,x.Rn,x.Rt,
    StrImmU.offset x,rn,4525,4526,4527,rfl,rfl⟩

def strb (x : StrbImmU.Fields) (rn : x.Rn.toNat ≠ 31) : Op :=
  ⟨StrbImmU.form,StrbImmU.data,x,StrbImmU.execSpec,StrbImmU.dsz x,x.Rn,x.Rt,
    StrbImmU.offset x,rn,4534,4535,4536,rfl,rfl⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Scalar
end
