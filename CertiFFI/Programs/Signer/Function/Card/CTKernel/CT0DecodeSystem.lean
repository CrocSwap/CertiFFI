/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0DecodeCore
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Indexed
public import CertiFFI.Card.Rules.Release.TwoRun.Dit.Execute
public import CertiFFI.Card.Rules.Release.Export.KitEnvelopeSys

/-! Two-run decode for user-mode system operations. -/
open IsaWitness.Release.Export.KitTwoRunStep (agree_of_frames sameObs_of_events_eq sameObs_of_events_push)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Decode
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open IsaWitness.Release.TwoRun
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Listing CertiFFI.Card.Walk.Region
open CertiFFI.Card.Walk.OpStep (stackOK WriteNormalOK)
open StoreFrame IsaWitness.Std.Mem.Store
open CT0Route CT0KernelEnv CT0ScIsZero CT0Caller
open IsaWitness.Forms.Impl.Forms.LoadStore
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore

open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6
open IsaWitness.Forms.System.Missing11
open IsaWitness.Forms.Impl.Forms.AddSubShift (rd64)
open IsaWitness.ModelIface.Step IsaWitness.ModelIface.Step.TwoRun
open KitEnvelopeSys
namespace Sys
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0T6 (pubBound)
open IsaWitness.Forms
open IsaWitness.Forms.Impl.Forms.System
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard
open SvebM1b KitTwoRunStep
open IsaWitness.ModelIface.Decode.MissingSys
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Config
local notation "I₀" => (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))

inductive Kind where
  | save (d : BitVec 5)
  | restore (d : BitVec 5)
  | dit (b : BitVec 1)
  | ssbs (b : BitVec 1)
  | barrier

def Kind.word : Kind → BitVec 32
  | .save d => (IsaWitness.Release.TwoRun.Dit.Op.save d).word
  | .restore d => (IsaWitness.Release.TwoRun.Dit.Op.restore d).word
  | .dit b => (IsaWitness.Release.TwoRun.Dit.Op.setBit b).word
  | .ssbs b => MsrImmediate.rawEncode ⟨3,b.zeroExtend 4,1⟩
  | .barrier => 0xd50330ff#32

def Kind.feature : Kind → Feature
  | .barrier => .FEAT_SB
  | .ssbs _ => .FEAT_SSBS
  | _ => .FEAT_DIT

def Kind.result (k : Kind) (s : State) : State :=
  match k with
  | .save d => (IsaWitness.Release.TwoRun.Dit.Op.save d).result s
  | .restore d => (IsaWitness.Release.TwoRun.Dit.Op.restore d).result s
  | .dit b => (IsaWitness.Release.TwoRun.Dit.Op.setBit b).result s
  | .ssbs b =>
    let v := IsaWitness.Release.TwoRun.Dit.start 703 s
    { skipState [4662,4663] v with regs := {v.regs with PSTATE := {v.regs.PSTATE with SSBS := BitVec.access (b.zeroExtend 4) 0}} }
  | .barrier => { IsaWitness.Release.TwoRun.Dit.start 768 s with events := s.events.push (.barrier (.Barrier_SB ())) }

variable {c : Context} {s t : State} {f : Mask} {k : Kind}

def Extra (k : Kind) (c : Context) (s : State) := Core c s ∧ featureAt s.regs k.feature = true

theorem run (k : Kind) (w : WordCore k.word s) (a : AluExtra s) (feat : featureAt s.regs k.feature = true) :
    (__DecodeExecute (real := Rat) .__A64 k.word : SailM Unit) s = .ok () (k.result s) := by
  have ready (j : Form) (lo : -1 < j.seeIndex) (fl : j.seeFloor = none) : UserReady j s :=
    ⟨w.user.el0,w.user.aarch64,w.user.aa64el0,by rw [a.2.1]; exact lo,
      (fun _ h => by rw [fl] at h; cases h),w.user.noAArch32Above,a.2.2.1,w.user.securityEncoding,a.2.2.2⟩
  cases k with
  | save d => exact IsaWitness.Release.TwoRun.Dit.execute (.save d) s ⟨w.user,w.off,ready Mrs.form (by decide) rfl,w.btype,w.tme,feat⟩
  | restore d => exact IsaWitness.Release.TwoRun.Dit.execute (.restore d) s ⟨w.user,w.off,ready Msr.form (by decide) rfl,w.btype,w.tme,feat⟩
  | dit b => exact IsaWitness.Release.TwoRun.Dit.execute (.setBit b) s ⟨w.user,w.off,ready MsrImmediate.form (by decide) rfl,w.btype,w.tme,feat⟩
  | ssbs b =>
    have valid : ∀ x : BitVec 1,
        MsrImmediate.rawEncode ⟨3,x.zeroExtend 4,1⟩ ≠ 0xD500405F#32 ∧
        MsrImmediate.rawEncode ⟨3,x.zeroExtend 4,1⟩ ≠ 0xD500401F#32 := by decide
    let x : MsrImmediate.Fields := ⟨⟨3,b.zeroExtend 4,1⟩,valid b⟩
    have hd := MsrImm.step_msr_imm (real := Rat) 3 (b.zeroExtend 4) 1 s.regs._PC.toNat s _
      (ready MsrImmediate.form (by decide) rfl) rfl (MsrImmediate.extra_ok.encode_mask x) x.property.1 x.property.2
    have ex := msr_imm_ssbs_run (b.zeroExtend 4) (valid b) (featureAt s.regs .FEAT_BTI) s
      (btiFault_of_btype (see := 703) w.btype _ rfl) w.tme feat
    have eq : (__DecodeA64 (real := Rat) s.regs._PC.toNat (Kind.ssbs b).word : SailM Unit) s =
        .ok () ((Kind.ssbs b).result s) := hd.trans ex
    rw [Decode.decodeExecute_eq_of_noSee _ s w.off (by rw [eq]; trivial)]
    exact eq
  | barrier =>
    have hv := (IsaWitness.Forms.Export.Inventory.fullInstance I₀ rfl).valid Sb.form Sb.data rfl
    obtain ⟨j,hj,ctx⟩ := hv.covers s (ready Sb.form (by decide) rfl)
    have st := hv.step
    unfold FormData.Step at st
    have hd : (__DecodeA64 (real := Rat) s.regs._PC.toNat Kind.barrier.word : SailM Unit) s =
        (j.prog Rat ()).run s := by
      split at st <;> exact st j hj Rat () _ s (ready Sb.form (by decide) rfl) ctx
    have ex : (j.prog Rat ()).run s = .ok () (Kind.barrier.result s) := by
      rcases List.mem_cons.mp hj with rfl | hj
      · exact sb_run false s (btiFault_of_btype (see := 768) w.btype _ rfl) feat
      rcases List.mem_cons.mp hj with rfl | hj
      · exact sb_run true s (btiFault_of_btype (see := 768) w.btype _ rfl) feat
      cases hj
    rw [Decode.decodeExecute_eq_of_noSee _ s w.off (by rw [hd,ex]; trivial)]
    exact hd.trans ex

theorem ditEnd {r0 : Regs} (h : LoadInv r0 s) (b : BitVec 1)
    (eq : t.regs = {s.regs with PSTATE := {s.regs.PSTATE with DIT := b}}) : EndCore t := by
  have ag : Agree DebugOffAgree.debugOffLocs s.regs t.regs := by
    rw [eq]
    intro l hl
    have safe : ∀ q ∈ DebugOffAgree.debugOffLocs, (Loc.pstate .DIT).overlaps q = false := by decide +kernel
    exact agree_of_frames (dit_frame_regs b) s.regs (l := l)
      (by intro w hw; obtain rfl := List.mem_singleton.mp hw; exact safe l hl) l (List.mem_singleton_self l)
  have z : StepReady {s with regs := t.regs} := by
    rw [eq] at ag ⊢
    have u := h.ready.user
    exact ⟨DebugOffAgree.debugOff_of_agree h.ready.off rfl rfl rfl ag rfl rfl rfl,
      ⟨u.el0,u.aarch64,u.noAArch32Above,u.securityEncoding,u.aa64el0,u.pmuCounters⟩,
      ⟨h.ready.cycle.emulatorOff,h.ready.cycle.edesrZero⟩,h.ready.btt⟩
  have y := stepReady_same_regs (t := t) (s := {s with regs := t.regs}) rfl z
  exact ⟨y.off,y.user,by rw [eq]; exact h.icntr,by rw [eq]; exact h.ns⟩

theorem ssbsEnd {r0 : Regs} (h : LoadInv r0 s) (b : BitVec 1)
    (eq : t.regs = {s.regs with PSTATE := {s.regs.PSTATE with SSBS := b}}) : EndCore t := by
  have ag : Agree DebugOffAgree.debugOffLocs s.regs t.regs := by
    rw [eq]
    intro l hl
    have safe : ∀ q ∈ DebugOffAgree.debugOffLocs, (Loc.pstate .SSBS).overlaps q = false := by decide +kernel
    exact agree_of_frames (ssbs_frame_regs b) s.regs (l := l)
      (by intro w hw; obtain rfl := List.mem_singleton.mp hw; exact safe l hl) l (List.mem_singleton_self l)
  have z : StepReady {s with regs := t.regs} := by
    rw [eq] at ag ⊢
    have u := h.ready.user
    exact ⟨DebugOffAgree.debugOff_of_agree h.ready.off rfl rfl rfl ag rfl rfl rfl,
      ⟨u.el0,u.aarch64,u.noAArch32Above,u.securityEncoding,u.aa64el0,u.pmuCounters⟩,
      ⟨h.ready.cycle.emulatorOff,h.ready.cycle.edesrZero⟩,h.ready.btt⟩
  have y := stepReady_same_regs (t := t) (s := {s with regs := t.regs}) rfl z
  exact ⟨y.off,y.user,by rw [eq]; exact h.icntr,by rw [eq]; exact h.ns⟩

theorem endCore {r0 : Regs} (h : LoadInv r0 s) (k : Kind) : EndCore (k.result s) := by
  have a := (loadInv_core r0).2.2.2.2
  cases k with
  | save d => exact end_of_load_regs (loadInv_write d (0#39 +++ s.regs.PSTATE.DIT +++ 0#24) _ (a 701 s h)) rfl
  | restore d =>
    apply ditEnd (a 702 s h) (IsaWitness.Release.TwoRun.Dit.bit24 (rd64 d (IsaWitness.Release.TwoRun.Dit.start 702 s).regs))
    simp only [Kind.result,IsaWitness.Release.TwoRun.Dit.Op.result,IsaWitness.Release.TwoRun.Dit.setDit,IsaWitness.Release.TwoRun.Dit.writes,SysTable.Dit.skip_regs]
    rfl
  | dit b => exact ditEnd (a 703 s h) b rfl
  | ssbs b => exact ssbsEnd (a 703 s h) _ rfl
  | barrier => exact end_of_load_regs (a 768 s h) rfl

theorem pmu {r u : Regs} (h : Agree (kernelPub f) r u) :
    SysTable.pmuMaskSites r = SysTable.pmuMaskSites u := by
  have a : r.FeatureImpl = u.FeatureImpl := by
    have e := congrArg Regs.FeatureImpl (h (.field .FeatureImpl) (List.mem_filter.mpr ⟨by decide +kernel,rfl⟩))
    exact e
  have b : Register.SCR_EL3.get r = Register.SCR_EL3.get u := by
    have e := congrArg (fun q : Regs => q.bank_BitVec_64 .SCR_EL3)
      (h (.bBitVec_64 .SCR_EL3) (List.mem_filter.mpr ⟨by decide +kernel,rfl⟩))
    simpa [Loc.copy,Sail.ConcurrencyInterfaceV1.RegMap.set] using e
  have d : Register.MDCR_EL2.get r = Register.MDCR_EL2.get u := by
    have e := congrArg (fun q : Regs => q.bank_BitVec_64 .MDCR_EL2)
      (h (.bBitVec_64 .MDCR_EL2) (List.mem_filter.mpr ⟨by decide +kernel,rfl⟩))
    simpa [Loc.copy,Sail.ConcurrencyInterfaceV1.RegMap.set] using e
  have n : Register.NUM_PMU_COUNTERS.get r = Register.NUM_PMU_COUNTERS.get u := by
    have e := congrArg (fun q : Regs => q.bank_Int .NUM_PMU_COUNTERS)
      (h (.bInt .NUM_PMU_COUNTERS) (List.mem_filter.mpr ⟨by decide +kernel,rfl⟩))
    simpa [Loc.copy,Sail.ConcurrencyInterfaceV1.RegMap.set] using e
  -- Only these public controls select the site's sequence of draws.
  let controls (q : Regs) : Regs :=
    { u with FeatureImpl := q.FeatureImpl
             bank_BitVec_64 := (u.bank_BitVec_64.set .SCR_EL3 (Register.SCR_EL3.get q)).set
               .MDCR_EL2 (Register.MDCR_EL2.get q)
             bank_Int := u.bank_Int.set .NUM_PMU_COUNTERS (Register.NUM_PMU_COUNTERS.get q) }
  have same : controls r = controls u := by unfold controls; rw [a,b,d,n]
  calc
    _ = SysTable.pmuMaskSites (controls r) := by rfl
    _ = SysTable.pmuMaskSites (controls u) := congrArg _ same
    _ = _ := by rfl

open CT0Indexed (agreeSee)

theorem agreeDIT {r u : Regs} (h : Agree (kernelPub f) r u) (b : BitVec 1) :
    Agree (kernelPub f) {r with PSTATE := {r.PSTATE with DIT := b}}
      {u with PSTATE := {u.PSTATE with DIT := b}} := by
  intro l hl
  have e := congrArg (fun q : Regs => {q with PSTATE := {q.PSTATE with DIT := b}}) (h l hl)
  cases l with
  | pstate i => cases i <;> exact e
  | field i => cases i <;> simpa [Loc.copy] using e
  | _ => simpa [Loc.copy] using e

theorem agreeSSBS {r u : Regs} (h : Agree (kernelPub f) r u) (b : BitVec 1) :
    Agree (kernelPub f) {r with PSTATE := {r.PSTATE with SSBS := b}}
      {u with PSTATE := {u.PSTATE with SSBS := b}} := by
  intro l hl
  have e := congrArg (fun q : Regs => {q with PSTATE := {q.PSTATE with SSBS := b}}) (h l hl)
  cases l with
  | pstate i => cases i <;> exact e
  | field i => cases i <;> simpa [Loc.copy] using e
  | _ => simpa [Loc.copy] using e

def Kind.check (f : Mask) : Kind → Bool
  | .save d => f d.toNat
  | .restore d => visible f d
  | _ => true

theorem agree (h : Agree (kernelPub f) s.regs t.regs) (ok : k.check f = true) :
    Agree (kernelPub f) (k.result s).regs (k.result t).regs := by
  cases k with
  | save d => exact CT0Load.secretAgree (agreeSee 701 h) d ok _ _
  | dit b => exact agreeDIT (agreeSee 703 h) b
  | ssbs b => exact agreeSSBS (agreeSee 703 h) _
  | barrier => exact agreeSee 768 h
  | restore d =>
    have vis : d.toNat < 31 → f d.toNat = false := visibleBase ok
    have eq := (CT0StackReg.readAgree d vis (agreeSee 702 h)).1
    simp only [Kind.result,IsaWitness.Release.TwoRun.Dit.Op.result,IsaWitness.Release.TwoRun.Dit.setDit,IsaWitness.Release.TwoRun.Dit.writes,SysTable.Dit.skip_regs,IsaWitness.Release.TwoRun.Dit.start]
    have e : Forms.AddSubShift.rd64 d (Register.SEE.set 702 s.regs) =
        Forms.AddSubShift.rd64 d (Register.SEE.set 702 t.regs) := eq
    rw [e]
    exact agreeDIT (agreeSee 702 h) _

theorem skipped (ks : List Nat) (a b : State) (x : a.choiceState = b.choiceState) (y : a.choiceOcc = b.choiceOcc) :
    (skipState ks a).choiceState = (skipState ks b).choiceState ∧
    (skipState ks a).choiceOcc = (skipState ks b).choiceOcc := by
  induction ks generalizing a b with
  | nil => exact ⟨x,y⟩
  | cons i ks ih => exact ih (bumpState i a) (bumpState i b) x (by simp [bumpState,y])

theorem dec (k : Kind) (c : Context) (f : Mask) (ok : k.check f = true) :
    Dec c f f k.word (Extra k c) := by
  constructor
  · intro s t h
    obtain ⟨lo,⟨w,_,a,fs⟩,v,_,b,ft⟩ := h
    unfold SPairAt
    rw [run k w a.2.1 fs,run k v b.2.1 ft]
    have skip (j : Int) (ks : List Nat) :=
      skipped ks (IsaWitness.Release.TwoRun.Dit.start j s) (IsaWitness.Release.TwoRun.Dit.start j t) lo.choice lo.occ
    have occ : (k.result s).choiceState = (k.result t).choiceState ∧
        (k.result s).choiceOcc = (k.result t).choiceOcc := by
      cases k with
      | save _ => exact skip 701 [2895,2896]
      | restore _ =>
        simp only [Kind.result,IsaWitness.Release.TwoRun.Dit.Op.result,IsaWitness.Release.TwoRun.Dit.setDit,IsaWitness.Release.TwoRun.Dit.writes]
        have pe := pmu (f := f) (agreeSee 702 lo.regs)
        change SysTable.pmuMaskSites (IsaWitness.Release.TwoRun.Dit.start 702 s).regs = SysTable.pmuMaskSites (IsaWitness.Release.TwoRun.Dit.start 702 t).regs at pe
        rw [pe]
        exact skip 702 _
      | dit _ | ssbs _ => exact skip 703 [4662,4663]
      | barrier => exact ⟨lo.choice,lo.occ⟩
    refine ⟨rfl,?_,⟨agree lo.regs ok,occ.1,occ.2,?_,trivial,trivial⟩,
      ⟨endCore a.1 k,trivial⟩,endCore b.1 k,trivial⟩
    · cases k with
      | barrier => exact sameObs_of_events_push (e := .barrier (.Barrier_SB ())) rfl rfl
      | restore d => exact sameObs_of_events_eq (IsaWitness.Release.TwoRun.Dit.quiet (.restore d) s).1 (IsaWitness.Release.TwoRun.Dit.quiet (.restore d) t).1
      | _ => exact sameObs_of_events_eq rfl rfl
    intro i hi
    cases k with
    | restore d =>
      change ((IsaWitness.Release.TwoRun.Dit.Op.restore d).result s).mem.get? i = ((IsaWitness.Release.TwoRun.Dit.Op.restore d).result t).mem.get? i
      rw [(IsaWitness.Release.TwoRun.Dit.quiet (.restore d) s).2.1,(IsaWitness.Release.TwoRun.Dit.quiet (.restore d) t).2.1]
      exact lo.mem i hi
    | _ => exact lo.mem i hi
  intro s h
  exact ⟨_,run k h.1 h.2.2.1.2.1 h.2.2.2⟩

def checkedWord (w : BitVec 32) (k : Kind) : Rule w where
  check := fun f => w == k.word && k.check f
  view := fun _ _ s => featureAt s.regs k.feature = true
  extra := Extra k
  dec := by
    intro _ _ c _ f mono _ ok
    obtain ⟨eq,h⟩ := Bool.and_eq_true_iff.mp ok
    rw [eq_of_beq eq]
    exact weaken mono (dec k c f h)
  frame := by
    intro c
    constructor
    · intro s t h o m e wc
      refine ⟨wc,extra_reg h.2.1 o m e wc,?_⟩
      unfold featureAt
      rw [o.feat]
      exact h.2.2
    intro s t _ _ _ h o a b r m wc
    refine ⟨wc,extra_fetch h.2.1 o a b r m wc,?_⟩
    unfold featureAt
    rw [o.feat]
    exact h.2.2
  auth := by
    intro c f E s pc cur phys v
    obtain ⟨⟨wc,wb,ex⟩,fr⟩ := coreAuth (c := c) f cur phys
    exact ⟨⟨wc,wb,ex,v⟩,fr⟩

def imm (x : MsrImmediate.RawFields) : Rule (Op.msrImm x).encode :=
  let b := BitVec.access x.crm 0
  checkedWord _ (if x.op2 == 2 then .dit b else .ssbs b)

def mrs (x : Mrs.Fields) : Rule (Op.mrs x).encode := checkedWord _ (.save x.rt)
def msr (x : Msr.Fields) : Rule (Op.msr x).encode := checkedWord _ (.restore x.rt)

end Sys

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Decode
end
