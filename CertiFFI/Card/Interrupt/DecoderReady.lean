/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunReachExec
import CertiFFI.Card.Rules.Release.Export.HostRegime

@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.Std.Cycle IsaWitness.Std.SveV1 IsaWitness.Std.Cycle.InstrFrame
open IsaWitness.ModelIface.Model IsaWitness.Release.Export.TwoRunReachExec
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

/-- A reached decoder inherits the cycle readiness checks for every
form with a positive SEE index and no lower bound. -/
theorem decoderReady {s f m : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {d : __InstrEnc × BitVec 32} {w : BitVec 32}
    (h : FetchHyp s c acc) (reach : ReachExec s f m d w)
    (form : IsaWitness.Std.Form) (floor : form.seeFloor = none)
    (pos : 0 < form.seeIndex) : UserReady form m := by
  have frame := reachFrame h reach
  have u := frame.ready.1.user
  have feat : m.regs.FeatureImpl = s.regs.FeatureImpl :=
    (congrArg Regs.FeatureImpl (frame.agree (ls := [.field .FeatureImpl])
      (by decide +kernel) _ (.head _))).symm
  have features (x : Feature) : featureAt m.regs x = featureAt s.regs x := by
    unfold featureAt
    rw [feat]
  have intEq (i : Bank_Int) (dis : ∀ x ∈ reachFp, x.overlaps (.bInt i) = false) :
      m.regs.bank_Int i = s.regs.bank_Int i := by
    have e := frame.agree (ls := [.bInt i]) (by simpa) _ (.head _)
    simpa [Loc.copy,RegMap.set] using (congrArg (fun r : Regs => r.bank_Int i) e).symm
  have bitEq (i : Bank_BitVec_64) (dis : ∀ x ∈ reachFp, x.overlaps (.bBitVec_64 i) = false) :
      m.regs.bank_BitVec_64 i = s.regs.bank_BitVec_64 i := by
    have e := frame.agree (ls := [.bBitVec_64 i]) (by simpa) _ (.head _)
    simpa [Loc.copy,RegMap.set] using (congrArg (fun r : Regs => r.bank_BitVec_64 i) e).symm
  have e0 : Register.SEE.get m.regs = Register.SEE.get s.regs :=
    intEq .SEE (by decide +kernel)
  have e1 : Register.__max_implemented_sveveclen.get m.regs = Register.__max_implemented_sveveclen.get s.regs :=
    intEq .__max_implemented_sveveclen (by decide +kernel)
  have e2 : Register.__max_implemented_smeveclen.get m.regs = Register.__max_implemented_smeveclen.get s.regs :=
    intEq .__max_implemented_smeveclen (by decide +kernel)
  have e3 : Register.NUM_BREAKPOINTS.get m.regs = Register.NUM_BREAKPOINTS.get s.regs :=
    intEq .NUM_BREAKPOINTS (by decide +kernel)
  have e4 : Register.NUM_WATCHPOINTS.get m.regs = Register.NUM_WATCHPOINTS.get s.regs :=
    intEq .NUM_WATCHPOINTS (by decide +kernel)
  have e5 : Register.__num_ctx_breakpoints.get m.regs = Register.__num_ctx_breakpoints.get s.regs :=
    intEq .__num_ctx_breakpoints (by decide +kernel)
  have e6 : Register.__supported_pa_size.get m.regs = Register.__supported_pa_size.get s.regs :=
    intEq .__supported_pa_size (by decide +kernel)
  have e7 : Register.DCZID_EL0.get m.regs = Register.DCZID_EL0.get s.regs :=
    bitEq .DCZID_EL0 (by decide +kernel)
  have e8 : Register.BRBIDR0_EL1.get m.regs = Register.BRBIDR0_EL1.get s.regs :=
    bitEq .BRBIDR0_EL1 (by decide +kernel)
  have e9 : Register.MAIR_EL1.get m.regs = Register.MAIR_EL1.get s.regs :=
    bitEq .MAIR_EL1 (by decide +kernel)
  have e10 : Register.MAIR_EL2.get m.regs = Register.MAIR_EL2.get s.regs :=
    bitEq .MAIR_EL2 (by decide +kernel)
  have scr : m.regs.bank_BitVec_32 .SCR = s.regs.bank_BitVec_32 .SCR :=
    (agree_b32' (frame.agree (ls := [.bBitVec_32 .SCR]) (by decide +kernel)) .SCR (.head _)).symm
  refine ⟨u.el0,u.aarch64,u.aa64el0,?_,?_,u.noAArch32Above,?_,u.securityEncoding,?_⟩
  · rw [e0]
    exact Int.lt_trans h.ready.seeClean pos
  · intro k bad
    simp [floor] at bad
  · simpa only [ImplementationParametersWellFormed,maximumNonStreamingVectorLength,
      features,e1,e2] using h.ready.implementationParameters
  have old := h.ready.census
  refine ⟨?_,u.pmuCounters,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [DebugResourcesWellFormed,debugCountLimit,features,e3,e4,e5] using old.debugResources
  · simpa only [PAMaxWellFormed,e6] using old.paMax
  · simpa only [ZeroBlockWellFormed,e7,features] using old.zeroBlock
  · simpa only [BrbeRecordsWellFormed,e8,features] using old.brbeRecords
  · simpa only [RmeDependencies,features] using old.rmeDependencies
  · simpa only [Res0WalkWellFormed,features] using old.encoding.res0Walk
  · exact CertiFFI.Card.Rules.Release.Export.HostRegime.mair_congr old.encoding.mairEncodings feat
      (bitEq .SCR_EL3 (by decide +kernel)) (bitEq .HCR_EL2 (by decide +kernel)) scr e9 e10
  · simp [GptConfigWellFormed,frame.ready.2.1]
  · simpa only [RealmEL2,features] using old.encoding.realmEL2

end CertiFFI.Card.Interrupt
end
