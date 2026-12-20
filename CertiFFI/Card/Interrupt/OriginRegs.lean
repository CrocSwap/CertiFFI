/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.OriginConfig
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Export
public import IsaWitness.ModelIface.Step.Export.C2
public import IsaWitness.ModelIface.Step.Export.HalfA2

/-! Register-only consequences of the finite origin register agreement. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt.Origin
open IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
open IsaWitness.Std.ArchFacts (translationControlLocs implementedLocs)
open IsaWitness.ModelIface.Model
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open CertiFFI.Card.Rules.Release.Export
attribute [local instance] SveV1Closed.modelFacts_ForArch SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

/-- What a debug query leaves in place. -/
def readFrame (s : State) := (s.regs, s.mem, s.tags, s.events)
source_success_projection_frame haltingFrame :
  (fun (_ : Unit) => HaltingAllowed ()) using readFrame

/-- The translation-control locations that the origin banks list. -/
def listed : Loc → Bool
  | .pstate .EL | .pstate .nRW => true
  | .field .FeatureImpl | .field .VariantImplemented => true
  | .bBitVec_64 k => inOriginBank64 k
  | .bBitVec_128 k => inOriginBank128 k
  | .bBitVec_32 k => inOriginBank32 k
  | .bBitVec_2 k => inOriginBank2 k
  | .bInt k => inOriginBankInt k
  | .bBool k => inOriginBankBool k
  | _ => false

theorem controlListed : ∀ l ∈ translationControlLocs, listed l = true := by
  decide +kernel

variable {r1 r2 : Regs}

theorem listedAgree (h : OriginRegsEq r1 r2) {l : Loc} (ok : listed l = true) :
    l.copy r1 r2 = r2 := by
  have self := IsaWitness.Std.UserView.LocAlg.copy_self l r2
  cases l with
  | pstate f =>
    cases f <;> first
      | (simp [listed] at ok; done)
      | (simp only [Loc.copy, PField.get, PField.set] at self ⊢
         first | rw [h.el] | rw [h.nrw]
         try exact self)
  | field f =>
    cases f <;> first
      | (simp [listed] at ok; done)
      | (simp only [Loc.copy] at self ⊢
         first | rw [h.feat] | rw [h.variant]
         try exact self)
  | bBitVec_64 k => simp only [Loc.copy] at self ⊢; rw [h.b64 k ok]; exact self
  | bBitVec_128 k => simp only [Loc.copy] at self ⊢; rw [h.b128 k ok]; exact self
  | bBitVec_32 k => simp only [Loc.copy] at self ⊢; rw [h.b32 k ok]; exact self
  | bBitVec_2 k => simp only [Loc.copy] at self ⊢; rw [h.b2 k ok]; exact self
  | bInt k => simp only [Loc.copy] at self ⊢; rw [h.bInt k ok]; exact self
  | bBool k => simp only [Loc.copy] at self ⊢; rw [h.bBool k ok]; exact self
  | _ => simp [listed] at ok

/-- Origin agreement is agreement on every translation-control location. -/
theorem control (h : OriginRegsEq r1 r2) : Agree translationControlLocs r1 r2 :=
  fun l hl => listedAgree h (controlListed l hl)

theorem cfgSame {s u : State} (h : OriginRegsEq s.regs u.regs) (va : BitVec 64) :
    cfgAt u va = cfgAt s va :=
  IsaWitness.Export.C2.cfgAtControlLocal s u va (control h)

/-- The halting-debug enable seen through the debug view is the raw bit. -/
theorem haltBit (h : OriginRegsEq r1 r2) :
    _get_EDSCR_Type_HDE (Exception.edscrB r2) = _get_EDSCR_Type_HDE (Exception.edscrB r1) := by
  have raw (x : Regs) := (_root_.IsaWitness.Std.Debug.edscrHaltFields (Register._EDSCR.get x)
    (BitVec.slice (Register.MDCCSR_EL0.get x) 29 2)).1
  exact (raw r2).trans (h.edscr_hde.symm.trans (raw r1).symm)

/-- The EL0 facts at the reference state that the register agreement carries. -/
structure Base (s : State) : Prop where
  user : Debug.UserCtx s
  secure : UserView.NonSecureCycle s.regs
  mde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1
  hde : _get_EDSCR_Type_HDE (Exception.edscrB s.regs) = 0#1
  idle : Register.SPESampleInFlight.get s.regs = false

theorem Base.ofOff {s : State} (user : Debug.UserCtx s) (off : Debug.Off s)
    (secure : UserView.NonSecureCycle s.regs) : Base s := by
  obtain ⟨w,answer,hde,_,_⟩ := off.noHalt.edscr
  obtain ⟨_,read,_⟩ := answer s ⟨rfl,rfl,rfl,rfl⟩
  rw [_root_.IsaWitness.Std.Exception.edscr_read_run] at read
  cases read
  exact ⟨user,secure,off.mdscr.2,hde,off.speIdle⟩

variable {s u : State}

theorem feature (h : OriginRegsEq s.regs u.regs) (f : Feature) :
    featureAt u.regs f = featureAt s.regs f := by
  unfold featureAt
  rw [h.feat]

theorem nonSecure (h : OriginRegsEq s.regs u.regs) (b : Base s) :
    Mem.security0 u.regs = .SS_NonSecure := by
  obtain ⟨rme,el3,ns⟩ := b.secure
  have scr : _get_SCR_EL3_Type_NS (u.regs.bank_BitVec_64 .SCR_EL3) = 1#1 := by
    rw [← h.b64 .SCR_EL3 rfl]; exact ns
  have top : Regime.haveEL u.regs EL3 = true := by
    rw [← el3]
    unfold Regime.haveEL
    simp only [feature h]
  unfold Mem.security0
  simp [feature h, rme, top, scr]

theorem userAt (h : OriginRegsEq s.regs u.regs) (b : Base s) :
    u.regs.PSTATE.EL = 0#2 ∧ Regime.noAArch32Above u.regs ∧ SecurityEncodingValid u.regs ∧
      featureAt u.regs .FEAT_RME = false := by
  refine ⟨h.el.symm.trans b.user.el0,?_,?_,(feature h _).trans b.secure.1⟩
  · unfold Regime.noAArch32Above
    simp only [feature h]
    exact b.user.noAArch32Above
  · intro rme
    rw [feature h, b.secure.1] at rme
    cases rme

/-- `SecurityStateAtEL EL0` answers non-secure at every state that agrees
on the origin registers. -/
theorem secState (h : OriginRegsEq s.regs u.regs) (b : Base s) {a : SecurityState} {t : State}
    (run : SecurityStateAtEL EL0 u = .ok a t) : a = .SS_NonSecure := by
  obtain ⟨_,no32,valid,_⟩ := userAt h b
  rw [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts.securityStateAtEL0_run
    u no32 valid] at run
  cases run
  exact nonSecure h b

theorem curSS (h : OriginRegsEq s.regs u.regs) (b : Base s) :
    runVal (CurrentSecurityState ()) u = some .SS_NonSecure := by
  obtain ⟨el,no32,valid,_⟩ := userAt h b
  have cur := IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts.securityStateAtEL0_run
    u no32 valid
  have el' : u.regs.PSTATE.EL = EL0 := el
  unfold runVal CurrentSecurityState
  simp only [bind, EStateM.bind, PreSail.readReg_apply, Register.PSTATE, el', cur, nonSecure h b]

theorem noSPE (h : OriginRegsEq s.regs u.regs) (b : Base s) :
    Register.SPESampleInFlight.get u.regs = false :=
  (h.bBool .SPESampleInFlight rfl).symm.trans b.idle

theorem debugQuiet (h : OriginRegsEq s.regs u.regs) (b : Base s) :
    (∃ g, runVal (AArch64_GenerateDebugExceptions ()) u = some g ∧
        (g = false ∨ _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get u.regs) = 0#1)) ∧
      runVal (HaltOnBreakpointOrWatchpoint ()) u = some false := by
  obtain ⟨el,no32,valid,rme⟩ := userAt h b
  have mdscr : Register.MDSCR_EL1.get u.regs = Register.MDSCR_EL1.get s.regs :=
    (h.b64 .MDSCR_EL1 rfl).symm
  obtain ⟨g,_,generated,_⟩ := IsaWitness.Std.UserView.generateNS u el no32 valid (nonSecure h b)
  refine ⟨⟨g,by simp only [runVal, generated],.inr (mdscr ▸ b.mde)⟩,?_⟩
  obtain ⟨c,t,allowed⟩ := _root_.IsaWitness.Std.Exception.haltingAllowed_ok u rme no32
    (fun e => absurd (el.symm.trans e) (by decide))
  have regs : u.regs = t.regs := (congrArg Prod.fst (haltingFrame () u c t allowed)).symm
  have read := _root_.IsaWitness.Std.Exception.edscr_read_run t
  have hde : _get_EDSCR_Type_HDE (Exception.edscrB t.regs) = 0#1 := by
    rw [← regs, haltBit h]; exact b.hde
  cases c <;> simp
    [HaltOnBreakpointOrWatchpoint, runVal, bind, EStateM.bind, allowed, read, hde, pure,
      EStateM.pure]

end CertiFFI.Card.Interrupt.Origin
end
