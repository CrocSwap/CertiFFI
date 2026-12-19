/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.Form

@[expose] public noncomputable section
open IsaWitness.Std
namespace CertiFFI.Card.Execution.Release.Export.SystemCases
set_option autoImplicit false

def systemCensusCandidates : List Form :=
  [.«autia_aarch64_instrs_integer_pac_autia_hint»,
   .«autib_aarch64_instrs_integer_pac_autib_hint»,
   .«brk_aarch64_instrs_system_exceptions_debug_breakpoint»,
   .«clrbhb_aarch64_instrs_system_hints»,
   .«dgh_aarch64_instrs_system_hints»,
   .«nop_aarch64_instrs_system_hints»,
   .«psb_aarch64_instrs_system_hints»,
   .«sev_aarch64_instrs_system_hints»,
   .«tsb_aarch64_instrs_system_hints»,
   .«yield_aarch64_instrs_system_hints»,
   .«dcps1_aarch64_instrs_system_exceptions_debug_exception»,
   .«dcps2_aarch64_instrs_system_exceptions_debug_exception»,
   .«dcps3_aarch64_instrs_system_exceptions_debug_exception»,
   .«dmb_aarch64_instrs_system_barriers_dmb»,
   .«dsb_aarch64_instrs_system_barriers_dsb»,
   .«dsb_aarch64_instrs_system_barriers_dsb_nxs»,
   .«hlt_aarch64_instrs_system_exceptions_debug_halt»,
   .«hvc_aarch64_instrs_system_exceptions_runtime_hvc»,
   .«isb_aarch64_instrs_system_barriers_isb»,
   .«pacia_aarch64_instrs_integer_pac_pacia_hint»,
   .«pacib_aarch64_instrs_integer_pac_pacib_hint»,
   .«sb_aarch64_instrs_system_barriers_sb»,
   .«smc_aarch64_instrs_system_exceptions_runtime_smc»,
   .«udf_perm_undef_aarch64_instrs_udf»,
   .«xpac_aarch64_instrs_integer_pac_strip_hint»]

def systemUserSys : List Form :=
  [.«chkfeat_aarch64_instrs_system_hints»,
   .«csdb_aarch64_instrs_system_hints»,
   .«esb_aarch64_instrs_system_hints»,
   .«hint_aarch64_instrs_system_hints»,
   .«sevl_aarch64_instrs_system_hints»,
   .«wfe_aarch64_instrs_system_hints»,
   .«wfi_aarch64_instrs_system_hints»]

def systemSupervisor : List Form :=
  [.«svc_aarch64_instrs_system_exceptions_runtime_svc»]

def systemTimedWait : List Form :=
  [.«wfet_aarch64_instrs_system_sysinstwithreg_wfet»,
   .«wfit_aarch64_instrs_system_sysinstwithreg_wfit»]

end CertiFFI.Card.Execution.Release.Export.SystemCases
