/- SPDX-License-Identifier: Apache-2.0 -/
module
import OSWitness.Linux.LaunchWitness
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.CloneNext
public import CertiFFI.Card.Rules.Release.TwoRun.StoreFrame
public import OSWitness.Standard.V1SingleThreadCycle
public import OSWitness.Standard.V1RowPolicy
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.SignerProcessFrame
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.UserSvc
public import CertiFFI.Card.Bridge.ModelIface.Step.Export.UserSyncEnd
public import CertiFFI.Card.Bridge.ModelIface.Arch.Export.ReceiptTransport

public noncomputable section
open OSWitness.Linux.Seccomp (seccompFa)
namespace CertiFFI.Programs.Signer.Runtime.Clone
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.ModelIface.Model
open IsaWitness.Std.Cycle IsaWitness.Std.UserView
open Sail ArmFull ArmFull.Functions
open OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux
open OSWitness.Standard.V1ProcessFrame
open OSWitness.Linux.Seccomp
open IsaWitness.Release.Export.CodeFetchView
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecSet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecChain
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Fetch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_UserEndFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3Undef
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid
/-- The closed `S3V2Top.Facts` at `fullInventory` (`SveV1Closed.s3V2Top_Facts`, `canon_eq_full`). -/
local instance s3V2Facts_full :
    IsaWitness.Cycle.Proof.S3V2Top.Facts IsaWitness.Release.Export.FormInventory.fullInventory := by
  rw [← IsaWitness.Release.Export.SvebM1b.canon_eq_full IsaWitness.Release.Export.SveV1Closed.I0 rfl]
  exact IsaWitness.Release.Export.SveV1Closed.s3V2Top_Facts


/-- Same two adjacent instructions, from a synthetic EL0 state. The
second cycle's entry, including the syscall register, is the Sail result. -/
theorem cyclesAtFork (real : Type) [SailReal real] [SailReal.Laws real] :
    ∃ s1 t : State, SailCycleV42 real stP s1 ∧ s1.regs.PSTATE.EL = 0#2 ∧
      s1.regs._PC = stP.regs._PC + 4#64 ∧ s1.regs.gpr[8] = 220#64 ∧
      CodeAtPC stP stP.regs._PC (pageByte 0) (pageByte 1) (pageByte 2) (pageByte 3) ∧
      codeWord (pageByte 0) (pageByte 1) (pageByte 2) (pageByte 3) = codeW 0 ∧
      el0FetchPA? stP stP.regs._PC = some (0x20000 + pc0 % 4096) ∧
      CodeAtPC (seeReset s1) (seeReset s1).regs._PC (pageByte 4) (pageByte 5) (pageByte 6) (pageByte 7) ∧
      codeWord (pageByte 4) (pageByte 5) (pageByte 6) (pageByte 7) = codeW 1 ∧
      EntryStep real s1 t ∧ (entryOf s1 t).kind = .sync ∧ (entryOf s1 t).ec = 0x15#6 ∧
      callNr (userSide t) = 220 := by
  obtain ⟨c, acc, f, B⟩ := start_stP real
  rw [mov_word] at B
  obtain ⟨s1, cyc⟩ := movCycle real
  obtain ⟨hp, hx, _⟩ := step B cyc
  obtain ⟨host, bt, reg, q, N⟩ := second B cyc
  have av := IsaWitness.Release.Export.SvebM1b.formAvoidsOkPL_append_left avoids
  obtain ⟨c1, a1, f1, C⟩ := S3RebuildMem.s3RebuildFull B av cyc N
  have H := C.H
  have ready := H.ready
  have user : Debug.UserCtx (seeReset s1) :=
    ⟨ready.el0, ready.aarch64, ready.noAArch32Above, ready.securityEncoding,
      ready.aa64el0, ready.census.pmuCounters⟩
  have FH : IsaWitness.Std.SveV1.FetchHyp (seeReset s1) c1 a1 :=
    ⟨H.ready, H.hacc, H.tr, H.noResidual, H.noStep, H.hnoReset, H.hnoIllegal, H.syncCfg,
      H.nonSecure, H.hdataBacked⟩
  obtain ⟨req, p, draw, poll, _⟩ :=
    IsaWitness.Release.Export.CardProgress.quiet_cycleTakePending user (IsaWitness.Release.Export.CardProgress.noNmi_of_intCfg H.intCfg) q
  have installed := IsaWitness.Release.Export.CodeFetchView.fetchWord_of_code N.hcode
  have obs := (IsaWitness.Std.SveV1.observedView FH draw poll N.hal).mpr installed
  have svc : Boundary.cycleSvcWord (seeReset s1) ≠ none := by
    unfold Boundary.cycleSvcWord
    rw [obs]
    intro h
    cases h
  obtain ⟨t, top, lev, sync, regs, ec, _⟩ :=
    IsaWitness.Release.Export.SvcCycle.svcCycle_af (real := real)
      IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr
      H C.hcs C.hRS host svc bt reg
  have el1 : s1.regs.PSTATE.EL = 0#2 := ready.el0
  refine ⟨s1, t, cyc.1, el1, hp, hx, code_stP, mov_word, by unfold el0FetchPA?; rw [mem]; decide +kernel, N.hcode, by decide, ⟨top, el1, ?_⟩, ?_, ?_, ?_⟩
  · rcases lev with h|h <;> rw [h] <;> decide
  · change entryKindOf t.regs._PC = _
    unfold entryKindOf
    rw [sync]
    rfl
  · change (Boundary.entryEsr t).extractLsb' 26 6 = _
    exact BitVec.eq_of_toNat_eq ec
  · change ((projRegs t).gpr 8).toNat % 2 ^ 32 = _
    rw [regs]
    change s1.regs.gpr[8].toNat % 2 ^ 32 = _
    rw [hx]
    rfl


/-- Synthetic EL0 execution of the adjacent image instructions at zero load bias on a synthetic physical page with the signer
filter installed on a synthetic singleton kernel record. KillEffects describes a synthetic no-write stop. Neither
physical execution nor reachability from a sealed launch is asserted. -/
theorem cloneStop (vvar vdso : VA) (real : Type) [SailReal real] [SailReal.Laws real]
    (D : DeploymentConstraints (linuxOS vvar vdso seccompFa)) (atomicOK : Nat → RunStep → Prop) :
    ∃ (k : LinuxK) (s1 t : State), k.threads = [0] ∧ k.seccompFilters = [SignerV1Filter.v2Prog] ∧
      k.seccompStrict = false ∧ stP.regs._PC = BitVec.ofNat 64 pc0 ∧ stP.regs.PSTATE.EL = 0#2 ∧
      SailCycleV42 real stP s1 ∧ s1.regs.PSTATE.EL = 0#2 ∧
      s1.regs._PC = stP.regs._PC + 4#64 ∧ s1.regs.gpr[8] = 220#64 ∧
      CodeAtPC stP stP.regs._PC (pageByte 0) (pageByte 1) (pageByte 2) (pageByte 3) ∧
      codeWord (pageByte 0) (pageByte 1) (pageByte 2) (pageByte 3) = codeW 0 ∧
      el0FetchPA? stP stP.regs._PC = some (0x20000 + pc0 % 4096) ∧
      CodeAtPC (seeReset s1) (seeReset s1).regs._PC (pageByte 4) (pageByte 5) (pageByte 6) (pageByte 7) ∧
      codeWord (pageByte 4) (pageByte 5) (pageByte 6) (pageByte 7) = codeW 1 ∧
      EntryStep real s1 t ∧ (entryOf s1 t).kind = .sync ∧ (entryOf s1 t).ec = 0x15#6 ∧
      callNr (userSide t) = 220 ∧
      linuxSeccomp seccompFa k (callNr (userSide t)) (callArgs (userSide t)) = .killProcess ∧
    ∃ (x : RealRun) (h : History) (z : Stop),
      x = cycleRun (linuxOS vvar vdso seccompFa) stP s1 k ∧ h.seq = [⟨0, false, .cycle, stP, s1⟩] ∧
      z.pre = s1 ∧ z.reason = .killed (linuxOS vvar vdso seccompFa).calls.sigsys true ∧
      z.cause = .seccompKill ∧ z.termOut = ([], []) ∧
      (linuxOS vvar vdso seccompFa).SvcEvent (userSide t) k (0 : Nat) (.terminal z.reason) ∧
      Cut id 0 [SignerV1Filter.v2Prog] x k h.seq ∧
      Observed real atomicOK stP k 0 x h ∧ Ystep vvar vdso seccompFa real D id h ∧
      h.seq.length = 1 ∧ (∀ (i : Nat) (a : RunStep), h.seq[i]? = some a → a.kind = .cycle) ∧
      SingleThread 0 x ∧ (∀ i m, ¬ h.birth i m) ∧ h.ks[h.seq.length]? = some k ∧
      Endpoint (linuxOS vvar vdso seccompFa) real (0 : Nat) (KillEffects (linuxOS vvar vdso seccompFa)) k s1 x (some z) ∧ z.via = .entry t ∧
      Narrow (linuxOS vvar vdso seccompFa) k (0 : Nat) z t .seccompKill ∧
      OSWitness.Standard.Call.CallStep (linuxOS vvar vdso seccompFa) real D (0 : Nat) (.running k stP) (.running k s1) ∧
      OSWitness.Standard.Call.CallStep (linuxOS vvar vdso seccompFa) real D (0 : Nat) (.running k s1) (.ended .seccompKill) := by
  obtain ⟨_, l, _, _⟩ := B5Witness.linuxLaunch_init_admits
  let k := { l with threads := [0], seccompFilters := [SignerV1Filter.v2Prog], seccompStrict := false }
  have pol : Policy seccompFa [SignerV1Filter.v2Prog] := fourRows SignerProcessFrame.policy
  obtain ⟨s1,t,cyc,el1,hp,hx,movAt,movW,pa,svcAt,svcW,entry,sync,ec,nr⟩ := cyclesAtFork real
  have kill : linuxSeccomp seccompFa k (callNr (userSide t)) (callArgs (userSide t)) = .killProcess := by
    rw [nr]
    exact denied (fa := seccompFa) (prog := SignerV1Filter.v2Prog) SignerProcessFrame.denied k rfl _ 220 (.inl rfl)
  exact ⟨k,s1,t,rfl,rfl,rfl,pc,el,cyc,el1,hp,hx,movAt,movW,pa,svcAt,svcW,entry,sync,ec,nr,kill,
    oneCycleSvcStop vvar vdso seccompFa real D [SignerV1Filter.v2Prog] pol atomicOK k
      rfl rfl rfl cyc el el1 entry sync ec (.inr kill)⟩

end CertiFFI.Programs.Signer.Runtime.Clone
end
