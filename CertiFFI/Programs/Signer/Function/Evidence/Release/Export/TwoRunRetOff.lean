/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.WalkCensusDefs
public import CertiFFI.Card.Rules.Release.TwoRun.RetFrameKeep
public import CertiFFI.Card.Rules.Release.TwoRun.RetFrameKeep
public import CertiFFI.Card.Rules.Release.TwoRun.FetchReadyPre
public import CertiFFI.Card.Bridge.Release.TwoRun.RetOff
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.RetOffLtb
public import CertiFFI.Card.Rules.Release.TwoRun.CT0VNS
public import CertiFFI.Card.Rules.Release.TwoRun.CT0VNS
public import CertiFFI.Card.Rules.Release.TwoRun.CycleFetchP
public import CertiFFI.Card.Rules.Release.TwoRun.CT0VL
public import CertiFFI.Card.Bridge.Release.TwoRun.RetWord
public import CertiFFI.Card.Rules.Release.TwoRun.WalkCensus
public import CertiFFI.Card.Bridge.Release.TwoRun.DecodeNoErrAlu
public import CertiFFI.Card.Rules.Release.TwoRun.RetFrameKeep
public import CertiFFI.Card.Rules.Release.TwoRun.CoreFrameOff
public import CertiFFI.Card.Bridge.Release.TwoRun.FetchReadyFrame
public import CertiFFI.Card.Rules.Release.TwoRun.CycleFetchP
public import CertiFFI.Card.Bridge.Release.TwoRun.ReadyCfgFrame

/-! Paired instruction and composition rules. -/

open IsaWitness.Release.TwoRun (atom_holds_gprSet atom_holds_seeSet btiStep_decode_ok_at btiStep_decode_run_at debugOff_seeSet debugOff_transport debugOff_writeX64 execHandler_spair_nu hnsR_of_cycleResult innerNS_of_reach instructionExecute_spairAt_nu instructionExecute_spair_fetchAt_nu instructionExecute_spair_fetchedW_nu instructionExecute_spair_fetchedW_nu₀ kmcAtoms_noSee kmc_gprSet kmc_seeSet pinFields ret_decode_ok ret_decode_ok_ready ret_decode_run sFetchPairAt_walkPair₀ sFetchPairAt_weak₀ topLevel_spair_nsR walk64 walkLocs walkLocs_end walkLocs_reach walkLocs_see walk_memRead walk_next walk_profile)
open IsaWitness.Release.TwoRun.FetchPre (fetchReady_fetchAddrSet fetchReady_pipeReg)
public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.TwoRunRetOff
export IsaWitness.Release.TwoRun (isBranchProf BranchProf BranchProfilePair QuietPB ProfOffInv
  profPubLocs cyclePubP retWritesP pair_quietPB quietPBForm_decode_pair retWritesP_ok
  agree_of_restoreAmb profOffInv_amb quiet_pairM branchProfilePair_profOff profOffInv_frames
  profOffInv_of_off profOff_le_aluLab aluLab_le_profOff cyclePubP_joint
  cyclePub_sub_P isGprLoc cyclePubP_filter brbeLocs brbeOffR_agreeB brbeOffR_frames addWritesB
  subWritesB andWritesB bicWritesB ornWritesB orrWritesB ubfmWritesB addWritesB_ok subWritesB_ok
  andWritesB_ok bicWritesB_ok ornWritesB_ok orrWritesB_ok ubfmWritesB_ok
  retX retX_encode NoFailProg NoFailProg.run_ok
  decode_ok_of_step decode_noerr_of_step btiStep_decode_ok guardedBtiStep_decode_ok
  btiFault_of_btype addShift_decode_ok subShift_decode_ok andShift_decode_ok bicShift_decode_ok
  ornShift_decode_ok orrShift_decode_ok ubfm_decode_ok el0ReadByte?_congr el0FetchPA?_congr
  normalLeaf_congr codeAtPC_congr cfgAt_seeSet cfgAt_writeX64' cfgAt_sameRegs writeX64_eq
  featureAt_seeSet featureAt_writeX64 bttNotReset_seeSet bttNotReset_writeX64 edesrZero_seeSet
  edesrZero_writeX64 quietPend_seeSet quietPend_writeX64 profInv_seeSet profInv_writeX64
  userCtx_seeSet userCtx_writeX64 gprOf writeX64_gprOf writeX64_W debugOff_seeSet'
  debugOff_writeX64' fetchReady_seeSet fetchReady_writeX64 implParams_seeSet census_seeSet
  implParams_writeX64 census_writeX64)
export CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun (card_writes_avoid_brbe)
export CertiFFI.Card.Rules.Release.TwoRun (ct0V_chain_R ct0V_chain_CR lockstepV_of_top ct0V_chain_RL walkGicSpe)
export IsaWitness.Release.TwoRun (innerNS_of_reach hnsR_of_cycleResult topLevel_spair_nsR execHandler_spair_nu instructionExecute_spairAt_nu instructionExecute_spair_fetchAt_nu instructionExecute_spair_fetchedW_nu walk64 pinFields walkLocs walkLocs_reach walkLocs_end walkLocs_see walk_profile walk_memRead walk_next btiStep_decode_ok_at ret_decode_ok atom_holds_seeSet atom_holds_gprSet kmcAtoms_noSee kmc_seeSet kmc_gprSet debugOff_transport debugOff_seeSet debugOff_writeX64 ret_decode_ok_ready sFetchPairAt_walkPair₀ sFetchPairAt_weak₀ instructionExecute_spair_fetchedW_nu₀ btiStep_decode_run_at ret_decode_run)
export IsaWitness.Release.TwoRun.GprScope (gprAll ifetchAcc_gpr inScope_gpr debugOff_gpr)
export IsaWitness.Release.TwoRun.FetchPre (fetchReady_pipeReg fetchReady_fetchAddrSet)
export IsaWitness.ModelIface.Step.TwoRun.ProfileOff (SpeOffR BrbeOffR ProfOffR brbeState
  speOffR_of_answers profOffR_of_off profOffR_agree speBranch_quietR brbeBranch_quietR
  speBranch_occ brbeBranch_run)
end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.TwoRunRetOff
