/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.WriteUnscaled
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.VecCheck
public import CertiFFI.Card.Rules.Release.Export.WriteReadyNormalAF
public import CertiFFI.Card.Rules.Release.Export.SvebCodeLeaf
public import CertiFFI.Card.Rules.Release.Export.CycleKeepsUserOk
public import CertiFFI.Card.Rules.Release.Export.KitStoreVec

open IsaWitness.Release.Export.KitLdpPost (baseVal_congr)
open IsaWitness.Release.Export.KitStore (storeVAB)
open IsaWitness.Release.Export.KitStoreVec (Ok15Agree VecWriteCallPost ok15_branchTakenBit ok15_gpr ok15_pc ok15_userKeptV1 readV_eq_of_Z storeVectorRun sturVec_shape vecWriteCall_post)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (UserKeptV1 btiShape_run extraKept_see gpr_of_endAgree gpr_of_projRegs site_bti userKeptV1_trans userKept_see)
open IsaWitness.Release.Export.SvebM1b (BtiShape)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall userPcall_at_exec)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.KitMem (WriteNoAlias)
open IsaWitness.Release.Export.SvebM1b (canon_eq_full reachFetchHyp)
open IsaWitness.Release.Export.Walk (AtExec)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open Sail ArmFull ArmFull.Functions
open IsaWitness.Forms.Impl
open IsaWitness.Release.Export.FormInventory (fullInventory)
open OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
local notation "I₀" => (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Facts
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
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_EndOfDecode
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_UserEndFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3Undef
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3ProfileOff
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Interrupt
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3SyncEnd
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr
open IsaWitness.Release.Export.KitStore KitMem IsaWitness.Release.Export.KitLdpPost KitStoreVec
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step
open IsaWitness.ModelIface.ModelFacts
local instance : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts :=
  IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StoreLocal_Facts
local instance : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
  IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts

/-- Write readiness for an ASIMD store over Normal memory (no natural-alignment restriction,
covering 8-byte aligned 16-byte `STUR Q` as well as 16-byte aligned `STR Q` and `STP Q`). -/
structure VecWriteGuard (s : State) (w : BitVec 32) (rn : BitVec 5) (va : BitVec 64) (n : Nat) :
    Prop where
  nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true
  av : FormAvoidsOkPL @scallPT userPcall fullInventory rebuildAvoid w
  bt : s.regs.PSTATE.BTYPE = 0#2
  oa : ∀ c, cfgAt (seeReset s) s.regs._PC = some c → c.oaBits < 56
  sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)
  na : WriteNoAlias (seeReset s) va n
  sp : rn.toNat = 31 → (s.regs.SP_EL0 != Align_bits s.regs.SP_EL0 16) = false
  wr : ∀ i < n, (el0Write? (seeReset s) (va + BitVec.ofNat 64 i)).isSome
  normal : ∀ i < n, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s)
    (va + BitVec.ofNat 64 i)
  uniq : ∀ i < n, ∀ k < n, ∀ pa,
    el0ReadPA? (seeReset s) (va + BitVec.ofNat 64 i) = some pa →
    el0ReadPA? (seeReset s) (va + BitVec.ofNat 64 k) = some pa → i = k
  size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16
  low : va.toNat + n ≤ 2 ^ 55

def VecWritten (see : Int) (va : BitVec 64) (n : Nat) (v : BitVec (n * 8)) (a b : State) : Prop :=
  Ok15Agree (Register.SEE.set see a.regs) b.regs ∧
  b.regs.PSTATE = (Register.SEE.set see a.regs).PSTATE ∧
  ∃ st t1, st.regs = Register.SEE.set see a.regs ∧ st.mem = a.mem ∧
    VecWriteCallPost st va n v t1 ∧ b.mem = t1.mem

theorem finishVecWritten {s a b t : State} {pc : BitVec 64} {w : BitVec 32}
    {rn : BitVec 5} {va : BitVec 64} {n : Nat} {v : BitVec (n * 8)} {see : Int}
    (r : Ready s pc w) (g : VecWriteGuard s w rn va n) (f : Frame s t w a b)
    (cyc : UserCycle Rat fullInventory s t) (post : VecWritten see va n v a b) :
    WritePost s t va n v := by
  obtain ⟨_, _, _, B⟩ := r.start
  obtain ⟨sf, draw, reach⟩ := f.reach
  obtain ⟨hok15, hpstB, st, u, er, em, pw, mem⟩ := post
  have hCL := IsaWitness.Export.C2.cfgAtControlLocal
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  obtain ⟨call, rd, sepSt, wna, -⟩ := Step.st_view hCL hS4 B.H reach g.sep er em
  have tt : ∀ q, el0ReadByte? t q = el0ReadByte? u q := fun q =>
    IsaWitness.Cycle.Proof.User.Translation.el0ReadByte_of_cfg
      (fun x => (f.cfg x).trans ((call x).symm.trans (pw.2.2.1 x).symm)) (f.mem.trans mem) q
  obtain ⟨fr, rb⟩ := pw.2.2.2 sepSt (wna va n g.na)
  have kept : UserKeptV1 a.regs b.regs :=
    userKeptV1_trans ⟨userKept_see _ _, extraKept_see _ _⟩ (ok15_userKeptV1 hok15 hpstB)
  refine ⟨cyc, logged cyc.1, IsaWitness.Release.Export.KitBranch.userKeptV1_cycle f.proj f.ps r.el kept f.agree, f.pc,
    ?_, fun x hx hf => (tt x).trans ((fr x hx hf).trans (rd x)), fun j hj => (tt _).trans (rb j hj)⟩
  rw [gpr_of_endAgree f.agree, ok15_gpr hok15]
  exact gpr_of_projRegs f.proj

theorem writeVecSingle {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) {f : Form} (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (cf : classifyForm w = some f) (x : D.Fields) (enc : D.encode x = w)
    (see : Int) (b1 b2 : Nat) (sz : IsaWitness.Forms.Impl.LdstKit.VectorTransferSize)
    (rn : BitVec 5) (rt : Fin 32) (off : BitVec 64)
    (shape : ∀ k ∈ D.cases, BtiShape see []
      (IsaWitness.Forms.Impl.LdstKit.vectorImmediatePrefix b1 b2 .MemOp_STORE rn (rn.toNat != 31)
        fun acc base => IsaWitness.Forms.Impl.LdstKit.storeVectorThen sz rt (base + off) acc
          IsaWitness.Forms.Impl.LdstKit.speSIMDFPTail) (k.prog Rat x))
    (g : VecWriteGuard s w rn (storeVAB rn off s.regs) sz.bytes)
    (cfg : ∀ a, AtExec s w a → VecConfig a.regs) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      WritePost s t (storeVAB rn off s.regs) sz.bytes
        (Sail.BitVec.castWidth (IsaWitness.Forms.Impl.SimdReg.readV rt sz.bits s.regs)) := by
  obtain ⟨_, _, _, B⟩ := r.start
  have H := B.H
  have hCL := IsaWitness.Export.C2.cfgAtControlLocal
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  let eff := VecWritten see (storeVAB rn off s.regs) sz.bytes
    (Sail.BitVec.castWidth (IsaWitness.Forms.Impl.SimdReg.readV rt sz.bits s.regs))
  suffices h : ∃ t, UserCycle Rat fullInventory s t ∧ ∃ a b, Frame s t w a b ∧ eff a b by
    obtain ⟨t, cyc, a, b, fr, post⟩ := h
    exact ⟨t, cyc.1, cyc.2.2.2, finishVecWritten r g fr cyc post⟩
  apply straight r g.nr g.av D hdata cf x enc _ shape
  intro a hr p hp
  have gc := cfg a hr
  obtain ⟨sf, draw, reach⟩ := hr
  have hb := site_bti hS4 see H reach g.bt
  obtain ⟨z, hz, ez, mz⟩ := btiShape_run _ _ _ _ hp a (fun t e => by
    unfold btiFault at hb ⊢
    rw [e]; exact hb)
  have frameF := IsaWitness.Std.SveV1.sveFetchFrame (reachFetchHyp H) reach H.memCfg
  have idle : Register.SPESampleInFlight.get z.regs = false := by
    rw [ez]; exact frameF.1.1.off.speIdle
  have pv := IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp H) reach
  have spA : a.regs.SP_EL0 = (seeReset s).regs.SP_EL0 := pv.2.2.2.1
  have gprA : a.regs.gpr = (seeReset s).regs.gpr := pv.2.2.1
  have zA : a.regs._Z = (seeReset s).regs._Z := pv.2.2.2.2.1
  have hva : ∀ r0, r0 = Register.SEE.set see a.regs →
      storeVAB rn off r0 = storeVAB rn off s.regs := by
    intro r0 hr0
    rw [hr0]; unfold storeVAB
    exact congrArg (· + off) (baseVal_congr rn gprA spA)
  have hval : ∀ r0, r0 = Register.SEE.set see a.regs →
      IsaWitness.Forms.Impl.SimdReg.readV rt sz.bits r0 =
        IsaWitness.Forms.Impl.SimdReg.readV rt sz.bits s.regs := by
    intro r0 hr0
    rw [hr0]
    exact readV_eq_of_Z rt sz.bits (zA.trans rfl)
  have hspZ : rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad z.regs = false := by
    intro h
    have hsp0 := g.sp h
    simp only [bne_eq_false_iff_eq] at hsp0
    simp [IsaWitness.Forms.Impl.LdstKit.spBad, ez, spA]; intro _; exact hsp0
  obtain ⟨st, u, b, er, em, pw, run, mem, hok15, hpst⟩ :=
    storeVectorRun b1 b2 sz rn rt off z
      (fun p => vecFpen p z (by rw [ez]; exact ⟨gc.el1, gc.el2, gc.tfp, gc.el3⟩))
      hspZ idle
      (fun st u => VecWriteCallPost st (storeVAB rn off s.regs) sz.bytes
        (Sail.BitVec.castWidth (IsaWitness.Forms.Impl.SimdReg.readV rt sz.bits s.regs)) u)
      (by
        intro st accD hr0 hm0
        have hr' : st.regs = Register.SEE.set see a.regs := hr0.trans ez
        have hm' : st.mem = a.mem := hm0.trans mz
        have wr := vectorWriteReadyNormal H reach hr' hm' g.wr g.normal g.size (pair := false)
          (fun h => Bool.noConfusion h) g.low (rn.toNat != 31) accD
        have Hc := H; rw [← canon_eq_full I₀ rfl] at Hc
        have huPa : IsaWitness.Release.Export.CycleKeepsUserOk.userP a :=
          (userPcall_at_exec hS4 Hc B.hK B.hP sf a draw w reach).1
        have hbp : st.regs.bank_Int .NUM_BREAKPOINTS ≠ -1 := by
          rw [hr']; exact huPa.1.1
        have hwp : st.regs.bank_Int .NUM_WATCHPOINTS ≠ -1 := by
          rw [hr']; exact huPa.1.2.1
        have hcb : st.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1 := by
          rw [hr']; exact huPa.1.2.2
        obtain ⟨ti, cfgA, -⟩ := IsaWitness.Std.SveV1.fetchTaken hCL hS4 (IsaWitness.Release.Export.SvebM1b.reachFetchHyp H) reach
        have cstA : ∀ x, cfgAt st x = cfgAt a x := fun x =>
          (IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
            { a with regs := Register.SEE.set see a.regs } st x hr').trans
            (IsaWitness.ModelIface.Step.S3Undef.Facts.see_cfgAt a see x)
        have huniqSt : ∀ i < sz.bytes, ∀ k < sz.bytes, ∀ pa,
            el0ReadPA? st (storeVAB rn off s.regs + BitVec.ofNat 64 i) = some pa →
            el0ReadPA? st (storeVAB rn off s.regs + BitVec.ofNat 64 k) = some pa → i = k := by
          intro i hi k hk pa h1 h2
          rw [Step.readPA_eq_of cstA hm'] at h1 h2
          exact g.uniq i hi k hk pa
            (IsaWitness.Cycle.Proof.User.Translation.readPA_before ti (cfgA _) h1)
            (IsaWitness.Cycle.Proof.User.Translation.readPA_before ti (cfgA _) h2)
        obtain ⟨t, ht, post⟩ := vecWriteCall_post wr rfl hbp hwp hcb huniqSt
          (Sail.BitVec.castWidth (IsaWitness.Forms.Impl.SimdReg.readV rt sz.bits s.regs))
        refine ⟨t, ?_, post.1, post.2.1, post⟩
        change (Call.mem (Mem.Call.write (storeVAB rn off st.regs) _ _ _)).run st = _; rw [hva st.regs hr', hval st.regs hr']
        have hcast : Sail.BitVec.castWidth (IsaWitness.Forms.Impl.SimdReg.readV rt sz.bits s.regs) =
            IsaWitness.Forms.Impl.SimdReg.readV rt sz.bits s.regs := by
          cases sz <;> rfl
        rw [hcast] at ht
        exact ht)
  rw [ez] at hok15 hpst
  exact ⟨b, hz.trans run,
    (ok15_pc hok15).trans rfl,
    (ok15_branchTakenBit hok15).trans rfl,
    hpst.trans rfl,
    hok15, hpst, st, u, er.trans ez, em.trans mz, pw, mem⟩

theorem sturVec {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (x : Forms.SimdFpImmediate.Stur.Fields)
    (cf : classifyForm w = some Forms.SimdFpImmediate.Stur.form)
    (enc : Forms.SimdFpImmediate.Stur.encode x = w)
    (sz : IsaWitness.Forms.Impl.LdstKit.VectorTransferSize)
    (hsz : Forms.SimdFpUnsigned.transferSize x.high x.size = some sz)
    (g : VecWriteGuard s w x.rn (storeVAB x.rn (sign_extend x.imm 64) s.regs) sz.bytes)
    (cfg : ∀ a, AtExec s w a → VecConfig a.regs) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      WritePost s t (storeVAB x.rn (sign_extend x.imm 64) s.regs) sz.bytes
        (Sail.BitVec.castWidth
          (IsaWitness.Forms.Impl.SimdReg.readV (Forms.SimdFpImmediate.target x.rt) sz.bits s.regs)) := by
  apply writeVecSingle r Forms.SimdFpImmediate.Stur.data rfl cf x enc
    Forms.SimdFpImmediate.Stur.form.seeIndex
    IsaWitness.Forms.Impl.LdstKit.VectorImmediateMode.unscaled.first
    IsaWitness.Forms.Impl.LdstKit.VectorImmediateMode.unscaled.second
    sz x.rn (Forms.SimdFpImmediate.target x.rt) (sign_extend x.imm 64) _ g cfg
  exact sturVec_shape x sz hsz

theorem strVecU {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (x : Forms.SimdFpUnsigned.Str.Fields)
    (cf : classifyForm w = some Forms.SimdFpUnsigned.Str.form)
    (enc : Forms.SimdFpUnsigned.Str.encode x = w)
    (sz : IsaWitness.Forms.Impl.LdstKit.VectorTransferSize)
    (hsz : Forms.SimdFpUnsigned.transferSize x.high x.size = some sz)
    (g : VecWriteGuard s w x.rn (storeVAB x.rn (Forms.SimdFpUnsigned.offset sz x.imm) s.regs) sz.bytes)
    (cfg : ∀ a, AtExec s w a → VecConfig a.regs) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      WritePost s t (storeVAB x.rn (Forms.SimdFpUnsigned.offset sz x.imm) s.regs) sz.bytes
        (Sail.BitVec.castWidth
          (IsaWitness.Forms.Impl.SimdReg.readV (Forms.SimdFpUnsigned.Str.target x.rt) sz.bits s.regs)) := by
  apply writeVecSingle r Forms.SimdFpUnsigned.Str.data rfl cf x enc
    Forms.SimdFpUnsigned.Str.form.seeIndex 4460 4461
    sz x.rn (Forms.SimdFpUnsigned.Str.target x.rt) (Forms.SimdFpUnsigned.offset sz x.imm) _ g cfg
  intro k hk
  have hprog : Forms.SimdFpUnsigned.Str.program x =
      IsaWitness.Forms.Impl.LdstKit.vectorImmediatePrefix 4460 4461 .MemOp_STORE x.rn
        (x.rn.toNat != 31)
        (fun acc base => IsaWitness.Forms.Impl.LdstKit.storeVectorThen sz
          (Forms.SimdFpUnsigned.Str.target x.rt) (base + Forms.SimdFpUnsigned.offset sz x.imm) acc
          IsaWitness.Forms.Impl.LdstKit.speSIMDFPTail) := by
    unfold Forms.SimdFpUnsigned.Str.program
    rw [hsz]
    rfl
  rcases List.mem_cons.mp hk with rfl | h
  · exact ⟨false, congrArg (IsaWitness.Std.BtiStep.decodePrefix _ [])
      (congrArg (IsaWitness.Forms.Impl.EodCases.eodW false) hprog)⟩
  · rcases List.mem_cons.mp h with rfl | h
    · exact ⟨true, congrArg (IsaWitness.Std.BtiStep.decodePrefix _ [])
        (congrArg (IsaWitness.Forms.Impl.EodCases.eodW true) hprog)⟩
    · cases h

end CertiFFI.Programs.Signer.Runtime.SealWitness.Path
end
