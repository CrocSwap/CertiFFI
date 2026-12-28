/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CyclePrologue
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CycleFrame
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CycleBody
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CyclePubOK
public import IsaWitness.Release.Export.TwoRunWord
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CyclePubEnd
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CycleDecRet
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CycleInstr
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CycleFetchAt
public import IsaWitness.Release.Export.TwoRunCycleLdpX
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.DecodeNoErr
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.CycleFetchPair
public import CertiFFI.Card.Rules.Release.TwoRun.Observation
public import CertiFFI.Card.Rules.Release.TwoRun.RunPair
public import CertiFFI.Card.Rules.Release.TwoRun.CycleTop
public import IsaWitness.Release.Export.TwoRunCycleTopNS
public import CertiFFI.Card.Rules.Release.TwoRun.CT0
public import CertiFFI.Card.Rules.Release.TwoRun.CT0V
public import CertiFFI.Card.Rules.Release.TwoRun.CT0VR
public import CertiFFI.Card.Rules.Release.TwoRun.StepUpgrade

/-! Paired instruction and composition rules. -/

open IsaWitness.Release.TwoRun (StepKeeps StepPairR hpoll_of_quiet topHandler_spair topHandler_spair_ns topLevel_spair topLevel_spair_ns userBody_eq)
public section
namespace CertiFFI.Card.Rules.Release.Export.TwoRunCycle
export IsaWitness.Release.TwoRun (cycleDraws_spair resetCheck_spair TpiChoicePair
  takePending_spair_instr userPrefix_spair userFetchAddr_spair reachFetch_spair QuietChoicePair
  quiet_spair userMid_spair cyclePub cyclePub_edscr cyclePub_fetch cyclePub_amb cyclePub_cond
  cyclePub_mid cyclePub_vlow subclass_not_cyclePub cyclePub_joint agree_of_sub_pub
  tpiChoicePair_discharged
  EdscrFixed pipeReg_preserves_edscr_low pipeReg_preserves_hde
  pipeReg_preserves_tda pipeReg_preserves_status pipeReg_id_of_edscr_fixed loadTableInv_pipeReg
  cycleFrameWrites CycleSysBaseline cycleSysBaseline_refl cycleSysBaseline_pipeReg
  cycleSysBaseline_fetchAddr cycleSysBaseline_midRest cycleSysBaseline_condSet
  cycleSysBaseline_see cycleSysBaseline_writeX64 userEnd_spair
  userEnd_quietChoicePair_discharged userEnd_spair_discharged cyclePubE cyclePub_sub_E
  cyclePubE_joint CodePublicAt el0FetchByte_pair fetchWord_pair decodeBody_run decodeBody_spair
  decodeBody_spair_of_form retired_spair SFetchPair body_spair
  instructionExecute_spair instructionExecute_spair_at instructionExecute_spair_pubE
  cyclePubE_pc SFetchPairAt fetchAt_spair
  decodeExecute_spair_of_rule add_decodeExecute_spair
  adds_decodeExecute_spair sub_decodeExecute_spair subs_decodeExecute_spair
  decodeExecute_spair_of_srule SLab.le_invSwap prof_le_aluLab aluLab_le_prof gcs_le_aluLab
  aluLab_le_gcs SPairAtE.toSPairAt_noerr SPairAt.strengthen_ok CyclePubOK cyclePubOK_cyclePubE
  CyclePubOK.drop_xFp CyclePubOK.slab_drop PmuOff pmuEvent_pmuOff quietChoicePair_of_id
  pmuEvent_quietChoicePair SPairAt.reErr decodeExecute_spair_of_srule_R
  addShift_decodeExecute_spairR subShift_decodeExecute_spairR andShift_decodeExecute_spairR
  bicShift_decodeExecute_spairR ornShift_decodeExecute_spairR orrShift_decodeExecute_spairR
  ubfmShift_decodeExecute_spairR)
export CertiFFI.Card.Rules.Release.TwoRun (gradeEraseValue_eq StepPair stepPair_of_spairM StepPair.mono runG_pair_from runG_pair runG_pair_const stepPair_instrCycle stepPair_userCycle CT0Claim Lockstep ct0_of_stepPair ct0_chain CT0ClaimV LockstepV ct0V_from ct0V_of_stepPairs ct0V_chain PairKeeps stepPairR_of CT0ClaimVR LockstepVR ct0VR_from ct0VR_of_stepPairs SLow.upgrade StepPair.upgrade StepPair.weaken)
export IsaWitness.Release.TwoRun (SPairAt.bind_ok SPairAt.tryCatch_ns)
export IsaWitness.Release.TwoRun (userBody_eq topHandler_spair topLevel_spair topHandler_spair_ns topLevel_spair_ns hpoll_of_quiet StepPairR StepKeeps)
export IsaWitness.ModelIface.Step.TwoRun (cycleReq cycleDraws_run resetCheck_run
  takePending_false_same prefixDrawn userPrefix_run pipe_frames
  fetchAddrSet fetchAddrFp userFetchAddr_run' fetchAddr_frames fetchAddr_agree
  condVal defaultCond_run emulator_run userMid_run userMid_run' midRest midRestFp midRest_frames
  midRest_agree condSet condFp cond_frames midState midCond midState_events recordInstr_eq
  pollLocs midLocs choiceAgree_of_query_requires takePending_false_choice_agree
  pmuInstSpec_choice_agree spePre_choice_agree itAdv endCoreFn userEndCore_run' endFp endFp_eq
  endCore_frames endReads endCore_agree nonOcc userEnd_run query_ssAdvance userEnd_occ
  userEnd_choice_agree ssReads ssAdvance_requires)
end CertiFFI.Card.Rules.Release.Export.TwoRunCycle
