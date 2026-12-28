/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.S3RebuildMemFacts
public import IsaWitness.Release.Export.S3RebuildMem
public import IsaWitness.Release.Interface.InstructionBytes
public import CertiFFI.Card.Rules.Release.Export.S3Rebuild
import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.ModelIface.Step.Export.S3Straddle
public import IsaWitness.Release.Export.SveV1.V.Fetch
/-!
# S3Rebuild R3: `DataMemoryBacked` at the next cycle start (Doug D1746)

`dataBacked_of_taken` (R3a): data-memory backing moves along `TakenInv` (memory changes only at
store-target pages and as translation-descriptor flag steps) when the translation configuration is
kept, given the endianness at the new state. It is `L3A.backed_at_call`'s argument without
`ExecInvW`. `TakenInv` admits stores, so the transport is not store-specific.

`littleEndian_of_agree` (R3b) moves the endianness field along the rebuild frame; the NV2 access
type needs `runVal_bigEndian_nv2` (`SCTLR_EL2.EE` under `FEAT_NV2`).

`next_dataBacked` (R3c): `DataMemoryBacked (seeReset t)` for every in-scope user cycle, so
`s3RebuildFull` is `s3Rebuild` without its `hdb` hypothesis (R3 CLOSED).

OPEN after this module: the first cycle's `Start` (M1a OPEN (e)); the joint witness (a `UserCycle`
from a `Start` state), pending the D2 progress fix (reviewer-2 R5 LOW-1).
-/
open IsaWitness.Release.Export.S3Rebuild (NextWordFacts next_agree)
open IsaWitness.Release.Export.S3RebuildCfg (cfgAt_of_agree rebuildAvoid rebuildLocs_reach tc_sub)
open IsaWitness.Release.Export.S3RebuildMem (dataBacked_of_taken littleEndian_of_agree)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.S3Rebuild (Start)
@[expose] public noncomputable section
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.S3Rebuild
open IsaWitness.Release.Export.S3Rebuild.Start
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
namespace CertiFFI.Card.Rules.Release.Export.S3RebuildMem
open IsaWitness.Release.Export.CodeFetchView
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open ArmFull ArmFull.Functions IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Cycle.Proof.S3V2Surge
set_option autoImplicit false

/-! ### R3b: endianness at the next state -/

section Endian
open Sail Sail.ConcurrencyInterfaceV1 IsaWitness.Std.LdstKit.BigEnd
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.BtiStep IsaWitness.Std.MemStep
  IsaWitness.Std.Mem IsaWitness.Std.LdstKit IsaWitness.Std.LdstKit.AtomicReads
open _root_.IsaWitness.Std.Regime renaming bind_okS → bokS
open _root_.IsaWitness.Std renaming feature_run → featRun, occLabel_run → occRun
open _root_.IsaWitness.Std.LdstKit renaming sctlr1_run → sctlrRun
open _root_.IsaWitness.Std.LdstKit.BigEnd renaming bigEndian_run' → beRun

end Endian

/-! ### R3c: the cycle composition -/

section Cycle
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle.InstrFrame IsaWitness.Release
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL IsaWitness.Std.Cycle.Proof
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg CertiFFI.Card.Rules.Release.Export.S3Rebuild
open IsaWitness.Release.Export.CodeFetchView

/-- **R3.** `DataMemoryBacked` at the next cycle start, for every in-scope user cycle (stores
included: `TakenInv` admits store-target pages). Prefix: SveV1 `fetchFrame`; execution: S3's
`ExecW sX sMid` (`TakenInv`, configuration kept); end: `EndOfInstructionPost` keeps memory and
tags; configuration by the prefix and rebuild frames (C2a); endianness by `littleEndian_of_agree`.
-/
theorem next_dataBacked {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {w : BitVec 32} {sF : State} (B : Start real inv s c acc w sF)
    (hav : FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w)
    (hcyc : UserCycle real inv s t) : DataMemoryBacked (seeReset t) := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := s3V2Leaves_of_remaining
  haveI : IsaWitness.Cycle.Proof.S3V2Top.Facts IsaWitness.Release.Export.FormInventory.fullInventory :=
    s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl
  have hAg := next_agree B hav hcyc
  obtain ⟨hK, -⟩ := next_kept B hav hcyc
  have hle : ∀ k : AccessType, runVal (BigEndian k) (seeReset t) = some false :=
    littleEndian_of_agree hAg
      ⟨B.H.ready.el0, B.H.ready.aarch64, B.H.ready.noAArch32Above, B.H.ready.aa64el0⟩
      ⟨hK.ready.el0, hK.ready.aarch64, hK.ready.noAArch32Above, hK.ready.aa64el0⟩
      B.H.hdataBacked.littleEndian
  obtain ⟨hrun, hout, hnoexc, _⟩ := hcyc
  cases hout with
  | exc cls h => exact absurd h (hnoexc cls)
  | instr w' sFetch sX sExec sMid d cs hform _ hexec hmid hend _ =>
    obtain ⟨sF', drawn, hreach⟩ := hexec
    have hFH := fetchHyp_of_s3 B.H
    have hBX : DataMemoryBacked sX :=
      (IsaWitness.Std.SveV1.sveFetchFrame hFH hreach B.H.memCfg).2.1
    have hW : ExecW sX sMid := by
      rcases hmid with h | ⟨h, hel⟩
      · exact (instrOk_phases B.H B.hcs B.hWR B.hRS hrun hreach hform h).1
      · exact (instrTaken_phases B.H B.hcs B.hWR B.hRS hrun hreach hform h hel).1
    have aX : Agree ArchFacts.translationControlLocs (seeReset s).regs sX.regs :=
      reachExec_agree (fun l hl => rebuildLocs_reach l (tc_sub l hl))
        IsaWitness.Export.S4.s4_fetchInstr hFH hreach
    have hcfg : ∀ va, cfgAt (seeReset t) va = cfgAt sX va := fun va =>
      (cfgAt_of_agree hAg va).trans
        (IsaWitness.Export.C2.cfgAtControlLocal (seeReset s) sX va aX).symm
    have hTI : TakenInv sX (seeReset t) :=
      takenInv_congr' hend.memPreserved hend.tagsPreserved hW.2.2.2.2.2
    exact dataBacked_of_taken hBX hcfg hTI hle

/-- **S3Rebuild without the R3 hypothesis.** One in-scope user cycle from a `Start` (plus the
per-word obligation) gives a `Start` at the next cycle, whose fetch reads the next code word. -/
theorem s3RebuildFull {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {w : BitVec 32} {sF : State} {b0 b1 b2 b3 : BitVec 8} (B : Start real inv s c acc w sF)
    (hav : FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w)
    (hcyc : UserCycle real inv s t) (N : NextWordFacts inv (seeReset t) b0 b1 b2 b3) :
    ∃ (c' : Translate.Cfg) (acc' : AccessDescriptor) (sF' : State),
      Start real inv t c' acc' (codeWord b0 b1 b2 b3) sF' :=
  s3Rebuild B hav hcyc (next_dataBacked B hav hcyc) N

/-- `s3RebuildFull` applied twice. -/
theorem s3RebuildFull_twice {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t t' : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {w : BitVec 32} {sF : State} {b0 b1 b2 b3 e0 e1 e2 e3 : BitVec 8}
    (B : Start real inv s c acc w sF) (hav : FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid w)
    (hcyc : UserCycle real inv s t) (N : NextWordFacts inv (seeReset t) b0 b1 b2 b3)
    (hav' : FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid (codeWord b0 b1 b2 b3))
    (hcyc' : UserCycle real inv t t') (N' : NextWordFacts inv (seeReset t') e0 e1 e2 e3) :
    ∃ (c'' : Translate.Cfg) (acc'' : AccessDescriptor) (sF'' : State),
      Start real inv t' c'' acc'' (codeWord e0 e1 e2 e3) sF'' := by
  obtain ⟨c', acc', sF', B'⟩ := s3RebuildFull B hav hcyc N
  exact s3RebuildFull B' hav' hcyc' N'

end Cycle

end CertiFFI.Card.Rules.Release.Export.S3RebuildMem
