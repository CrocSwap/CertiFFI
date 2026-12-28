/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.CardP1RrvDefs
public import CertiFFI.Card.Rules.Release.Export.KitMem
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
public import CertiFFI.Card.Rules.Release.Export.S3Rebuild
public import CertiFFI.Card.Rules.Release.Export.SvebAbiView
public import CertiFFI.Card.Walk.Table
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessSys
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessStart
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0FetchWord
public import CertiFFI.Card.Interrupt.FetchAt
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0LdpScope
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Entry
public import CertiFFI.Card.Rules.Release.Export.TwoRunLdpScope
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.S3HypFullGBundles
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CycleRegFrame
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0EpilogueCard
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.DecodeNoErrRetWitness

/-!
# D2049 witnesses: phasec card-interface debt, `ReadReadyView` / `CycleKeepsUser` /
`CodeFetchView` (Priority 1, surge)

One joint witness per baseline claim. Each is the claim's generated joint type (the D2049
checker's telescope: Prop hypotheses as `∧`, data binders and dependent instances as `∃`),
satisfied at a real state:
* `IscSealWitness.stS` (the ISC seal card's start: Normal, readable code page at `0..0x180`,
  `ReadDescDisjoint`, `DataMemoryBacked`, the kernel-maintained configuration);
* `LtbCt0Witness.stK true` (the CT0 card's start; its code word at PC `0x80` is fetched by S4's
  mapped fetch, as in `CT0FetchWord`).
Register-agreement rows use a real non-identity pair: `stS` and its fetch-address bookkeeping
write (`sB`, `CycleRegFrame.bookKeep_fetchAddr`; `sB_moves`: `ShouldAdvanceSS` flips), agreeing on
every list disjoint from the bookkeeping footprint (decided).
-/

open IsaWitness.Release.Export.CodeFetchView (fetchWord_of_code)
open IsaWitness.Release.Export.ReadReadyView (accScope_accGPR0 dataLoadAcc_accGPR0)
open IsaWitness.Std.UserView.Abi (CodeAt)
open IsaWitness.Release.Export.ReadReadyView (AccScope MachineScope UnalignedReadOk readReady_of_view unalignedReadOk_of_normal viewPlan)
open IsaWitness.Std.UserView.Abi (Image)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.CardP1Rrv
open CertiFFI.Card.Tests.State
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.CodeFetchView
open IsaWitness.Release.Export.ReadReadyView
open IsaWitness.Release.Export.CodeFetchView IsaWitness.Release.Export.ReadReadyView
set_option autoImplicit false

local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier

/-! ## `CycleKeepsUser`: register agreement and register-file facts -/

section Regs
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitness
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CycleRegFrame (BookKeep bookFp Disj bookKeep_fetchAddr
  bookKeep_pipeReg)
open IsaWitness.ModelIface.Arch.S3Fetch (pipeReg setReg)
set_option maxRecDepth 30000

local instance : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts :=
  IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Config

private theorem nonSecure_stS : NonSecureCycle stS.regs := by unfold NonSecureCycle; decide +kernel

/-- The write is real: it sets `ShouldAdvanceSS`, which is clear at `stS`. -/
theorem sB_moves : sB.regs.ShouldAdvanceSS ≠ stS.regs.ShouldAdvanceSS := by decide +kernel

/-- `stS` and its fetch-address write agree on every list disjoint from the bookkeeping
footprint (`CycleRegFrame.bookKeep_fetchAddr`). -/
private theorem agreeB {ls : List Loc} (h : Disj bookFp ls) : Agree ls stS.regs sB.regs :=
  fun l hl => (bookKeep_fetchAddr stS).out l (h l hl)

/-- `agree_emu`: `stS` and its fetch-address write, on `[emulator_termination_opcode]`. -/
theorem agree_emu_witness :
    ∃ (ls : List Loc) (r r' : Regs), Agree ls r r' ∧
      Loc.field RField.__emulator_termination_opcode ∈ ls :=
  ⟨[_], stS.regs, sB.regs, agreeB (by decide), List.mem_singleton_self _⟩

/-- `agree_nRW`: the same pair, on `[PSTATE.nRW]`. -/
theorem agree_nRW_witness :
    ∃ (ls : List Loc) (r r' : Regs), Agree ls r r' ∧ Loc.pstate PField.nRW ∈ ls :=
  ⟨[_], stS.regs, sB.regs, agreeB (by decide), List.mem_singleton_self _⟩

/-- `agree_tstate`: the same pair, on `[TSTATE]`. -/
theorem agree_tstate_witness :
    ∃ (ls : List Loc) (r r' : Regs), Agree ls r r' ∧ Loc.field RField.TSTATE ∈ ls :=
  ⟨[_], stS.regs, sB.regs, agreeB (by decide), List.mem_singleton_self _⟩

/-- `agree_comp`: `stS`, its fetch-address write, then the prefix's `pipeReg` write, on
`cfgLocs`. -/
theorem agree_comp_witness :
    IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts ∧
      ∃ (ls : List Loc) (a b c : Regs), Agree ls a b ∧ Agree ls b c := by
  have hd : Disj bookFp InstrFrame.cfgLocs := by decide
  exact ⟨inferInstance, InstrFrame.cfgLocs, stS.regs, sB.regs, (setReg pipeReg () sB).regs,
    agreeB hd, fun l hl => (bookKeep_pipeReg sB).out l (hd l hl)⟩

/-- `agree_seeReset`: a location list disjoint from `SEE` (`PSTATE.nRW`). -/
theorem agree_seeReset_witness :
    IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts ∧
      ∃ (ls : List Loc), ∀ l ∈ ls, (Loc.bInt Bank_Int.SEE).overlaps l = false :=
  ⟨inferInstance, [Loc.pstate PField.nRW], by decide⟩

/-- `answers_unique`: `pure ()` answers `()` at `stS`. -/
theorem answers_unique_witness :
    ∃ (α : Type) (p : SailM α) (s : State) (v v' : α),
      IsaWitness.Std.Debug.Answers p s v ∧ IsaWitness.Std.Debug.Answers p s v' :=
  ⟨Unit, pure (), stS, (), (), fun t _ => ⟨t, rfl, rfl, rfl, rfl, rfl⟩,
    fun t _ => ⟨t, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- `census_of_agree`: `stS` (census-ready) and its fetch-address write, on `keepLocs`. -/
theorem census_of_agree_witness :
    ∃ (r r' : Regs), Agree IsaWitness.Release.Export.CycleKeepsUser.keepLocs r r' ∧ CensusReady r :=
  ⟨stS.regs, sB.regs, agreeB (by decide), census⟩

private theorem mairB : MairEncodingsWellFormed sB.regs := by
  have h : ∀ i : Fin 8, MairByteOk sB.regs
      (IsaWitness.Std.mairByte (if IsaWitness.Std.Leak.WalkRegime.host0R sB.regs then
        Register.MAIR_EL2.get sB.regs else Register.MAIR_EL1.get sB.regs) i.val) := by
    unfold MairByteOk
    decide +kernel
  exact fun i hi => h ⟨i, hi⟩

/-- `kmc_of_agree`: `stS` (kernel-maintained) and its fetch-address write (well-formed MAIR
encodings; `EDSCR` untouched), on `midLocs`. -/
theorem kmc_of_agree_witness :
    ∃ (r r' : Regs), Agree IsaWitness.Release.Export.CycleKeepsUser.midLocs r r' ∧
      r.bank_BitVec_32 Bank_BitVec_32._EDSCR = r'.bank_BitVec_32 Bank_BitVec_32._EDSCR ∧
      KernelMaintainedCfg r ∧ MairEncodingsWellFormed r' :=
  ⟨stS.regs, sB.regs, agreeB (by decide), rfl, software, mairB⟩

/-- `midLocs_end`: a location of `midLocs` and one of `endFp` (their heads). -/
theorem midLocs_end_witness :
    ∃ (l : Loc), l ∈ IsaWitness.Release.Export.CycleKeepsUser.midLocs ∧
      ∃ (x : Loc), x ∈ InstrFrame.endFp :=
  ⟨_, List.head_mem (by decide), _, List.head_mem (by decide)⟩

/-- `nonSecure_of_agree`: `stS` (a Non-secure cycle) and its fetch-address write, on `midLocs`. -/
theorem nonSecure_of_agree_witness :
    ∃ (r r' : Regs), Agree IsaWitness.Release.Export.CycleKeepsUser.midLocs r r' ∧
      NonSecureCycle r :=
  ⟨stS.regs, sB.regs, agreeB (by decide), nonSecure_stS⟩

/-- `secEnc_of_agree`: `stS` (valid security encoding) and its fetch-address write. -/
theorem secEnc_of_agree_witness :
    ∃ (r r' : Regs), Agree IsaWitness.Release.Export.CycleKeepsUser.midLocs r r' ∧
      SecurityEncodingValid r :=
  ⟨stS.regs, sB.regs, agreeB (by decide), by unfold SecurityEncodingValid; decide +kernel⟩

end Regs

theorem bumpC_regs (s : State) : (bumpC s).regs = s.regs := rfl
theorem bumpC_mem (s : State) : (bumpC s).mem = s.mem := rfl
theorem bumpC_ne (s : State) : bumpC s ≠ s := fun h => by
  have := congrArg (fun x : State => x.cycleCount) h; simp [bumpC] at this

/-! ## `ReadReadyView`: arithmetic and access-descriptor rows -/

section Acc
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitness

/-- `bit55_of`: VA 8 is below `2 ^ 55`. -/
theorem bit55_of_witness : ∃ (x : BitVec 64), x.toNat < 2 ^ 55 := ⟨8#64, by decide⟩

/-- `byte_toNat`: the 16 bytes at VA 8 (the ISC `ldp`'s read), byte 0. -/
theorem byte_toNat_witness :
    ∃ (va : BitVec 64) (n i : Nat), va.toNat + n ≤ 2 ^ 55 ∧ i < n :=
  ⟨8#64, 16, 0, by decide, by decide⟩

private theorem security0_stS : Mem.security0 stS.regs = SecurityState.SS_NonSecure := by
  obtain ⟨h1, h2, h3⟩ := nonSecure_stS
  simp [Mem.security0, h1, h2]
  exact h3

private theorem tmeFlag_stS : Mem.tmeFlag stS.regs = false := by
  unfold Mem.tmeFlag; decide +kernel

/-- `accScope_accGPR0`: `stS`'s registers are Non-secure without TME. -/
theorem accScope_accGPR0_witness :
    ∃ (D : AccessDescriptor) (r : Regs), Mem.security0 r = SecurityState.SS_NonSecure ∧
      Mem.tmeFlag r = false :=
  ⟨default, stS.regs, security0_stS, tmeFlag_stS⟩

/-- The EL0 GPR load descriptor at `stS` is in scope. -/
private theorem accScope_stS (D : AccessDescriptor) :
    AccScope (Mem.accGPR0 .MemOp_LOAD false false true D stS.regs) :=
  accScope_accGPR0 D stS.regs security0_stS tmeFlag_stS

/-- `AccScope.el0` / `.kind` / `.nonsecure` / `.plain`: the EL0 GPR load at `stS`. -/
theorem accScope_witness : ∃ (acc : AccessDescriptor), AccScope acc :=
  ⟨_, accScope_stS default⟩

/-- `AccScope.mk._flat_ctor`: the fields of the same descriptor. -/
theorem accScope_flat_witness :
    ∃ (acc : AccessDescriptor), acc.el = EL0 ∧ acc.ss = SecurityState.SS_NonSecure ∧
      (acc.acctype = AccessType.AccessType_GPR ∨ acc.acctype = AccessType.AccessType_ASIMD) ∧
      acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false :=
  let S := accScope_stS default
  ⟨_, S.el0, S.nonsecure, S.kind, S.plain⟩

/-! ## `ReadReadyView`: the readable, Normal code page of `stS` -/

private theorem va_i (i : Nat) : 8#64 + BitVec.ofNat 64 i = BitVec.ofNat 64 (8 + i) := by
  apply BitVec.eq_of_toNat_eq; simp; all_goals omega

private theorem read16 : ∀ i < 16, (el0ReadByte? stS (8#64 + BitVec.ofNat 64 i)).isSome = true :=
  fun i hi => by rw [va_i, (readByte (8 + i) (by omega)).1]; rfl

private theorem normal16 : ∀ i < 16, NormalLeaf stS (8#64 + BitVec.ofNat 64 i) :=
  fun i hi => by rw [va_i]; exact normalLeaf (8 + i) (by omega)

private theorem unaligned16 :
    Mem.Store.isAligned 8#64 16 = false →
      ∀ i < 16, UnalignedReadOk stS (8#64 + BitVec.ofNat 64 i) :=
  fun _ i hi => unalignedReadOk_of_normal (read16 i hi) (normal16 i hi)

/-- `unalignedReadOk_of_normal`: VA 8 at `stS`. -/
theorem unalignedReadOk_of_normal_witness :
    ∃ (s : State) (x : BitVec 64), (el0ReadByte? s x).isSome = true ∧ NormalLeaf s x :=
  ⟨stS, _, read16 0 (by decide), normal16 0 (by decide)⟩

/-- `translate_unaligned_eq`: `stS`'s configuration at VA 8 and its memory (a Normal leaf). -/
theorem translate_unaligned_eq_witness :
    ∃ (c : Cfg) (m : PhysMem) (x : BitVec 64),
      ∀ (level a : Nat) (d : BitVec 64) (t : TablePerms),
        (translate c m ⟨false, true, false, true⟩ x).leaf = some (level, a, d, t) →
          (c.attrs ⟨false, true, false, true⟩ d.toNat).device = false := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp
    (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitness.total (8#64 + BitVec.ofNat 64 0))
  exact ⟨c, memOf stS, _, normal16 0 (by decide) c hc⟩

/-- `readDescDisjoint_congr`: `stS` and `bumpC stS` (`regs` and `mem` equal, as the claim's
hypotheses require; `bumpC_ne`). -/
theorem readDescDisjoint_congr_witness :
    ∃ (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
      IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts ∧
      ∃ (s t : State), t.regs = s.regs ∧ t.mem = s.mem ∧
        IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s :=
  ⟨inferInstance, inferInstance, stS, bumpC stS, bumpC_regs stS, bumpC_mem stS,
    readDescDisjoint⟩

end Acc

/-! ## `ReadReadyView` at the CT0 start `stK true`: the EL0 GPR load's machine scope, and the
readable Normal code page at VA `0x80` -/

section K
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness

private theorem accScopeK : AccScope accK :=
  accScope_accGPR0 default _ (accRegsOk_stK true).1 (accRegsOk_stK true).2

/-- The load's machine scope at `stK true` (from its `FetchReady`, `machineScope_of_ready`). -/
private theorem machineK : MachineScope (stK true) accK :=
  IsaWitness.Release.Export.TwoRunLdpScope.machineScope_of_ready
    (fetchReady_stK true fetchedPA (fun _ h => h)) true default _
    (accRegsOk_stK true)

/-- `MachineScope.{aa64el0, aarch64, curSS, debugQuiet, execEL0, noA32, noSPE}`: the EL0 GPR
load at `stK true`. -/
theorem machineScope_witness : ∃ (s : State) (acc : AccessDescriptor), MachineScope s acc :=
  ⟨_, _, machineK⟩

/-- `MachineScope.s1on`: with `stK true`'s configuration at its PC. -/
theorem machineScope_s1on_witness :
    ∃ (s : State) (acc : AccessDescriptor), MachineScope s acc ∧
      ∃ (va : BitVec 64) (c : Cfg), cfgAt s va = some c := by
  obtain ⟨c, acc, -, hin, -⟩ := cfg0_stK true
  exact ⟨_, _, machineK, _, c, hin.1⟩

/-- `MachineScope.mk._flat_ctor`: the fields of the same scope. -/
theorem machineScope_flat_witness :
    ∃ (s : State) (acc : AccessDescriptor),
      (∀ (va : BitVec 64) (c : Cfg), cfgAt s va = some c →
        runVal (AArch64_S1Enabled c.regime acc.acctype) s = some true) ∧
      s.regs.PSTATE.EL = 0#2 ∧ s.regs.PSTATE.nRW = 0#1 ∧
      featureAt s.regs .FEAT_AA64EL0 = true ∧
      (featureAt s.regs .FEAT_AA32EL1 = false ∧ featureAt s.regs .FEAT_AA32EL2 = false ∧
        featureAt s.regs .FEAT_AA32EL3 = false) ∧
      runVal (CurrentSecurityState ()) s = some acc.ss ∧
      Register.SPESampleInFlight.get s.regs = false ∧
      ((∃ (g : Bool), runVal (AArch64_GenerateDebugExceptions ()) s = some g ∧
          (g = false ∨ _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1)) ∧
        runVal (HaltOnBreakpointOrWatchpoint ()) s = some false) :=
  let M := machineK
  ⟨_, _, M.s1on, M.execEL0, M.aarch64, M.aa64el0, M.noA32, M.curSS, M.noSPE, M.debugQuiet⟩

private theorem va80 (i : Nat) : 0x80#64 + BitVec.ofNat 64 i = BitVec.ofNat 64 (0x80 + i) := by
  apply BitVec.eq_of_toNat_eq; simp; all_goals omega

private theorem read8 : ∀ i < 8, (el0ReadByte? (stK true) (0x80#64 + BitVec.ofNat 64 i)).isSome :=
  fun i hi => by rw [va80, (codeByte_stK true (0x80 + i) (by omega) (by omega)).1]; rfl

private theorem normal8 : ∀ i < 8, NormalLeaf (stK true) (0x80#64 + BitVec.ofNat 64 i) :=
  fun i hi => by rw [va80]; exact normalLeaf_stK true (0x80 + i) (by omega)

private theorem unaligned8 : Mem.Store.isAligned 0x80#64 8 = false →
    ∀ i < 8, UnalignedReadOk (stK true) (0x80#64 + BitVec.ofNat 64 i) :=
  fun _ i hi => unalignedReadOk_of_normal (read8 i hi) (normal8 i hi)

/-- `inScope_of_view`: the load at `stK true` over the 8 bytes at VA `0x80`. -/
theorem inScope_of_view_witness :
    IsaWitness.ModelIface.ModelFacts.ForArch ∧
      ∃ (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat) (c : Cfg),
        DataMemoryBacked s ∧ AccScope acc ∧ MachineScope s acc ∧ Mem.Store.DataLoadAcc acc ∧
          cfgAt s va = some c ∧ va.toNat + n ≤ 2 ^ 55 ∧ ∃ (i : Nat), i < n := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp
    (show (cfgAt (stK true) 0x80#64).isSome from by
      have h := (codeByte_stK true 0x80 (by decide) (by decide)).2
      unfold el0FetchPA? at h
      cases hcf : cfgAt (stK true) (BitVec.ofNat 64 0x80) with
      | none => simp [hcf] at h
      | some _ => exact rfl)
  exact ⟨inferInstance, _, _, _, 8, c, dataBacked true, accScopeK, machineK,
    dataLoadAcc_accGPR0 _ _, hc, by decide, 0, by decide⟩

/-- `readAt_of_view`: byte 0 of the code page at `stK true`, read unaligned (Normal leaf). -/
theorem readAt_of_view_witness :
    ∃ (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
      IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts ∧
      ∃ (s : State) (x : BitVec 64) (al : Bool), (el0ReadByte? s x).isSome = true ∧
        (al = false → UnalignedReadOk s x) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, stK true, _, false, read8 0 (by decide),
    fun _ => unalignedReadOk_of_normal (read8 0 (by decide)) (normal8 0 (by decide))⟩

/-- `readPlan_of_view`: the 8 bytes at VA `0x80` of `stK true`. -/
theorem readPlan_of_view_witness :
    ∃ (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
      IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts ∧
      ∃ (s : State) (va : BitVec 64) (n : Nat),
        (∀ i < n, (el0ReadByte? s (va + BitVec.ofNat 64 i)).isSome = true) ∧
        (Mem.Store.isAligned va n = false →
          ∀ i < n, UnalignedReadOk s (va + BitVec.ofNat 64 i)) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, stK true, 0x80#64, 8, read8, unaligned8⟩

/-- `planOk_of_view`: the GPR load of the 8 bytes at VA `0x80` of `stK true`. -/
theorem planOk_of_view_witness :
    ∃ (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
      IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts ∧
      ∃ (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat),
        DataMemoryBacked s ∧ IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s ∧
        Mem.Store.DataLoadAcc acc ∧
        (∀ i < n, (el0ReadByte? s (va + BitVec.ofNat 64 i)).isSome = true) ∧
        (Mem.Store.isAligned va n = false →
          ∀ i < n, UnalignedReadOk s (va + BitVec.ofNat 64 i)) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, stK true, 0x80#64, accK, 8, dataBacked true,
    readDescDisjoint_stK true, dataLoadAcc_accGPR0 _ _, read8, unaligned8⟩

private theorem readPA_of_readByte {s : State} {x : BitVec 64}
    (h : (el0ReadByte? s x).isSome = true) : ∃ pa, el0ReadPA? s x = some pa := by
  cases hc : cfgAt s x with
  | none => simp [el0ReadByte?, hc] at h
  | some c =>
    cases ho : okResult (translate c (memOf s) ⟨false, true, false, true⟩ x) with
    | none => simp [el0ReadByte?, hc, ho] at h
    | some p => exact ⟨p.1, by simp [el0ReadPA?, hc, ho]⟩

/-- `viewPlan_outside`: VA `0x80` of `stK true` and its plan's first entry. -/
theorem viewPlan_outside_witness :
    ∃ (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
      IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts ∧
      ∃ (s : State) (va : BitVec 64) (n : Nat),
        IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s ∧
        (∀ i < n, (el0ReadByte? s (va + BitVec.ofNat 64 i)).isSome = true) ∧
        (Mem.Store.isAligned va n = false →
          ∀ i < n, UnalignedReadOk s (va + BitVec.ofNat 64 i)) ∧
        ∃ (x : BitVec 64) (pa : Nat), el0ReadPA? s x = some pa ∧
          ∃ (q : Nat × Option LeafUpdate), q ∈ viewPlan s va n := by
  obtain ⟨pa, hpa⟩ := readPA_of_readByte (read8 0 (by decide))
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, stK true, 0x80#64, 8, readDescDisjoint_stK true,
    read8, unaligned8, _, pa, hpa, _,
    List.mem_map.mpr ⟨0, List.mem_range.mpr (by decide), rfl⟩⟩

/-- `readReady_of_view`: its class hypotheses (all closed). -/
theorem readReady_of_view_witness : ∃ (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
      IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance⟩

set_option maxRecDepth 20000 in
/-- `readReady_congr`: the GPR load of the 8 bytes at VA `0x80` is `ReadReady` at `stK true`
(`readReady_of_view`), and `stK true` one cycle count later has its `regs` and `mem`. -/
theorem readReady_congr_witness :
    ∃ (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
      IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts ∧
      ∃ (s t : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat) (pair : Bool),
        t.regs = s.regs ∧ t.mem = s.mem ∧ Leak.ReadReady s va acc n pair := by
  have R := readReady_of_view (stK true) 0x80#64 accK 8 false (dataBacked true) ⟨rfl, rfl, rfl⟩
    (readDescDisjoint_stK true) (dataLoadAcc_accGPR0 _ _) accScopeK machineK read8 unaligned8
    (by decide) (by decide) (by intro h; simp [Mem.accGPR0, Mem.accGPR] at h) (by decide)
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    bumpC (stK true), _, _, _, _, bumpC_regs _, bumpC_mem _, R⟩

end K

/-! ## `CodeFetchView` at `stK true`: the code word at PC `0x80` and S4's fetch of it -/

section Code
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
set_option maxRecDepth 20000
open IsaWitness.Std.UserView.Abi (View addr)
open IsaWitness.Std.UserView.Abi (CodeAt)
open IsaWitness.Std.UserView.Abi (Image)

private theorem codeK : CodeAtPC (stK true) (stK true).regs._PC (LtbWitness.pageByte 0x80)
    (LtbWitness.pageByte 0x81) (LtbWitness.pageByte 0x82) (LtbWitness.pageByte 0x83) := by
  have h0 := codeByte_stK true 0x80 (by decide) (by decide)
  have h1 := codeByte_stK true 0x81 (by decide) (by decide)
  have h2 := codeByte_stK true 0x82 (by decide) (by decide)
  have h3 := codeByte_stK true 0x83 (by decide) (by decide)
  rw [regs_stK, pc]
  exact ⟨h0.1, h1.1, h2.1, h3.1, h0.2, h1.2, h2.2, h3.2⟩

private theorem scopeK : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF (stK true) := by
  have hr := fetchReady_stK true fetchedPA (fun _ h => h)
  obtain ⟨c, acc, hacc, hin, -⟩ := cfg0_stK true
  exact ⟨hr.el0, hr.a64, hr.legal, hr.aligned, hr.ssOff, acc, c, hacc, hin⟩

private theorem fetchK : ∃ (w' : BitVec 32) (sF : State),
    (__FetchInstr (stK true).regs._PC : SailM (__InstrEnc × BitVec 32)) (stK true) =
      .ok (.__A64, w') sF :=
  let ⟨t, ht⟩ := IsaWitness.ModelIface.Arch.S3Fetch.Facts.s4_fetchInstr_mapped
    (self := IsaWitness.Release.Export.SveV1Closed.arch_S3Fetch) (stK true) scopeK _
    (fetchWord_of_code codeK)
  ⟨_, t, ht⟩

private theorem addrK (k : Nat) (hk : k < 4) :
    addr (imgK.start 0#64) k = BitVec.ofNat 64 (0x80 + k) := by
  simp only [IsaWitness.Std.UserView.Abi.Image.start, addr, imgK]
  apply BitVec.eq_of_toNat_eq; simp; all_goals omega

private theorem codeAtK :
    CodeAt (IsaWitness.Release.Export.SvebAbiView.abiView (stK true)) 0#64 imgK := by
  refine ⟨rfl, fun k hk => ?_⟩
  have hk4 : k < 4 := hk
  rw [addrK k hk4]
  have hb := codeByte_stK true (0x80 + k) (by omega) (by omega)
  refine ⟨?_, hb.2⟩
  show el0ReadByte? (stK true) _ = _
  rw [hb.1]
  match k, hk4 with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

/-- `fetchByte_of_read`: the first code byte of `stK true`. -/
theorem fetchByte_of_read_witness :
    ∃ (s : State) (x : BitVec 64) (b : BitVec 8), el0ReadByte? s x = some b ∧
      (el0FetchPA? s x).isSome = true :=
  let h := codeByte_stK true 0x80 (by decide) (by decide)
  ⟨_, _, _, h.1, h.2⟩

/-- `fetchWord_of_code`: the code word at `stK true`'s PC. -/
theorem fetchWord_of_code_witness :
    ∃ (s : State) (pc : BitVec 64) (b0 b1 b2 b3 : BitVec 8), CodeAtPC s pc b0 b1 b2 b3 :=
  ⟨_, _, _, _, _, _, codeK⟩

/-- `codeAtPC_of_codeAt`: the EL0 view of `stK true` with the CT0 image at load base 0. -/
theorem codeAtPC_of_codeAt_witness :
    ∃ (s : State) (v : View), (∀ va, v.mem va = el0ReadByte? s va) ∧
      (∀ va, v.exec va = (el0FetchPA? s va).isSome) ∧
      ∃ (base : BitVec 64) (img : Image), CodeAt v base img ∧
        ∃ (k : Nat), k + 3 < img.code.length :=
  ⟨stK true, _, fun _ => rfl, fun _ => rfl, _, _, codeAtK, 0, by decide⟩

/-- `hfw_of_code`: S4's mapped fetch of the code word at `stK true`. -/
theorem hfw_of_code_witness :
    IsaWitness.ModelIface.Arch.S3Fetch.Facts ∧
      ∃ (s : State) (b0 b1 b2 b3 : BitVec 8), IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF s ∧
        CodeAtPC s s.regs._PC b0 b1 b2 b3 ∧
        ∃ (w' : BitVec 32) (sF : State),
          (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, w') sF :=
  ⟨IsaWitness.Release.Export.SveV1Closed.arch_S3Fetch, _, _, _, _, _, scopeK, codeK, fetchK⟩

/-- `hfw_of_codeAt`: the same fetch, with the code word given by the view's image. -/
theorem hfw_of_codeAt_witness :
    IsaWitness.ModelIface.Arch.S3Fetch.Facts ∧
      ∃ (s : State) (v : View), (∀ va, v.mem va = el0ReadByte? s va) ∧
        (∀ va, v.exec va = (el0FetchPA? s va).isSome) ∧
        IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF s ∧
        ∃ (base : BitVec 64) (img : Image), CodeAt v base img ∧
          ∃ (k : Nat), k + 3 < img.code.length ∧ s.regs._PC = addr (img.start base) k ∧
            ∃ (w' : BitVec 32) (sF : State),
              (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
                .ok (.__A64, w') sF := by
  have hpc : (stK true).regs._PC = addr (imgK.start 0#64) 0 := by
    rw [addrK 0 (by decide), regs_stK, pc]
  exact ⟨IsaWitness.Release.Export.SveV1Closed.arch_S3Fetch, stK true, _, fun _ => rfl,
    fun _ => rfl, scopeK, _, _, codeAtK, 0, by decide, hpc, fetchK⟩

end Code

/-! ## `CycleKeepsUser`: the cycle rows, at the W11 start (`S3HypFullGBundles.w11Bundle`) -/

section Cycle
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.S3HypFullGBundles

local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves :=
  IsaWitness.Release.s3V2Leaves_of_remaining

/-- The closed S3 V2 top facts at the full inventory. -/
theorem s3V2Facts_full :
    IsaWitness.Cycle.Proof.S3V2Top.Facts IsaWitness.Release.Export.FormInventory.fullInventory :=
  IsaWitness.Release.s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl

/-- `cycleKeeps_gen`: its class hypotheses at the full inventory (all closed) and S4's
`s4_fetchInstr`. -/
theorem cycleKeeps_gen_witness :
    IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts ∧
      IsaWitness.ModelIface.Step.UserEndFrame.Facts ∧
      IsaWitness.ModelIface.Step.S3SyncEnd.Facts ∧
      ∃ (canon : InventoryWitnesses), IsaWitness.Cycle.Proof.S3V2Top.Facts canon ∧
        IsaWitness.Cycle.Proof.S3V2Top.Leaves ∧
        ∃ (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
          IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts ∧
          IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts ∧
          IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts ∧
          IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts ∧
          IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts ∧
          IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts ∧
          IsaWitness.ModelIface.Arch.S3Fetch.Facts ∧
          IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts ∧
          IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts ∧
          IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts ∧
          IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts ∧
          IsaWitness.ModelIface.Step.S3ExecSet.Facts ∧
          IsaWitness.ModelIface.Step.S3ExecChain.Facts ∧
          IsaWitness.ModelIface.Step.S3MemHelpers.Facts ∧ IsaWitness.ModelIface.Step.StepFacts ∧
          IsaWitness.Std.Cycle.s4_fetchInstr_stmt :=
  ⟨inferInstance, inferInstance, inferInstance, _, s3V2Facts_full, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    IsaWitness.Release.Export.SveV1Closed.arch_S3Fetch, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    IsaWitness.Export.S4.s4_fetchInstr⟩

/-- `mid_facts`: for every real carrier, the W11 start's S3 bundle (`Start` of `w11Bundle`) and
its user cycle (`InstrCycle` at `seeReset W11.st`), at the full inventory. -/
theorem mid_facts_witness :
    ∀ {real : Type} [SailReal real] [SailReal.Laws real],
      IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts ∧
      IsaWitness.ModelIface.Step.UserEndFrame.Facts ∧
      IsaWitness.ModelIface.Step.S3SyncEnd.Facts ∧
      ∃ (canon : InventoryWitnesses), IsaWitness.Cycle.Proof.S3V2Top.Facts canon ∧
        IsaWitness.Cycle.Proof.S3V2Top.Leaves ∧
        ∃ (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
          IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts ∧
          IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts ∧
          IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts ∧
          IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts ∧
          IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts ∧
          ∃ (inv : InventoryWitnesses) (s : State) (c : Cfg) (acc : AccessDescriptor),
            IsaWitness.Std.Cycle.Proof.S3HypFullG canon inv s c acc ∧
            IsaWitness.Std.Cycle.Proof.CfgScope s ∧
            IsaWitness.Std.Cycle.Proof.WitnessedRetry inv s c acc ∧
            IsaWitness.Std.Cycle.Proof.S3RunScope real
              (@IsaWitness.Std.Cycle.Proof.LandScopeQ357S) inv s ∧
            ∃ (t : State), (__TopLevel (real := real) () : SailM Unit) s = .ok () t ∧
              CycleOutcome real inv s t ∧ ∀ cls, ¬ CycleExc real inv s t cls := by
  intro real _ _
  obtain ⟨c, acc, sF, t, sF', sX, drawn, B, -, hcyc, -, -⟩ := w11Bundle real
  obtain ⟨run, out, noExc, -⟩ := hcyc
  exact ⟨inferInstance, inferInstance, inferInstance, _, s3V2Facts_full, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    _, c, acc, B.H, B.hcs, B.hWR, B.hRS, t, run, out, noExc⟩

end Cycle

/-! ## `CycleKeepsUser.retire_edscr`: the retirement event and the epilogue at `stK true` -/

section Retire
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
open IsaWitness.Std.UserView.CycleExecuteFrames (pmu_ready_config cycleConfig_eq)

/-- `NonSecureCycle` reads only `FeatureImpl` and `SCR_EL3`, which `cycleConfig` collects. -/
private theorem nonSecure_of_config {r q : Regs}
    (h : IsaWitness.Std.UserView.CycleExecuteFrames.cycleConfig q =
      IsaWitness.Std.UserView.CycleExecuteFrames.cycleConfig r)
    (ns : NonSecureCycle r) : NonSecureCycle q := by
  rw [cycleConfig_eq, cycleConfig_eq] at h
  obtain ⟨hF, hS⟩ := Prod.mk.inj h
  refine ⟨?_, ?_, ?_⟩
  · unfold featureAt; rw [hF]; exact ns.1
  · unfold IsaWitness.Std.Regime.haveEL featureAt; rw [hF]; exact ns.2.1
  · rw [hS]; exact ns.2.2

/-- `retire_edscr`: at `stK true` (step-ready, Non-secure, EL0) the retirement PMU event succeeds
(`pmu_ready_config`, keeping step readiness and the cycle configuration), and the epilogue then
succeeds (`CT0EpilogueCard.epilogueReady_of_off`, `userEnd_ok_of_ready`), at the closed
`SveV1Closed` instances. -/
theorem retire_edscr_witness :
    IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts ∧
      IsaWitness.ModelIface.Step.UserEndFrame.Facts ∧
      IsaWitness.ModelIface.Step.S3SyncEnd.Facts ∧
      ∃ (sR sP t : State), StepReady sR ∧ NonSecureCycle sR.regs ∧ sR.regs.PSTATE.EL = 0#2 ∧
        (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit) sR = .ok () sP ∧
        userEnd sP = .ok () t := by
  obtain ⟨-, hready, -, -⟩ := CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.retDecodeNoErr_nonvacuous true
  obtain ⟨sP, hP, hRP, hcfg⟩ := pmu_ready_config _ hready PMU_EVENT_INST_RETIRED
  have nsP := nonSecure_of_config hcfg (chip true).nonSecure
  obtain ⟨t, hU⟩ := IsaWitness.Std.UserView.userEnd_ok_of_ready
    (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0EpilogueCard.epilogueReady_of_off hRP.off hRP.user nsP)
  exact ⟨IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Off_Pmu,
    IsaWitness.Release.Export.SveV1Closed.step_UserEndFrame,
    IsaWitness.Release.Export.SveV1Closed.step_S3SyncEnd, _, sP, t, hready, (chip true).nonSecure,
    el, hP, hU⟩

end Retire

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.CardP1Rrv
