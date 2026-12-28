/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.WriteVecSingle
public import CertiFFI.Card.Rules.Release.Export.S3RebuildMem
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.FrameNext
public import CertiFFI.Card.Rules.Release.Export.MemReadCallOk

open IsaWitness.Release.Export.KitLdpPost (baseVal_congr)
open IsaWitness.Release.Export.KitStore (storeVAB)
open IsaWitness.Release.Export.KitStoreVec (Ok15Agree VecWriteCallPost cleanW_of_regs_mem ok15_branchTakenBit ok15_debugCounts ok15_gpr ok15_pc ok15_userKeptV1 readV_eq_of_Z storeVectorPairRun vecWriteCall_post vecWriteCall_post_clean writeReady_after_cleanWrite)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (UserKeptV1 btiShape_run extraKept_see gpr_of_endAgree gpr_of_projRegs site_bti userKeptV1_trans userKept_see)
open IsaWitness.Release.Export.SvebM1b (BtiShape)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.CycleKeepsUser (census_of_agree seeSet_restore)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall userPcall_at_exec)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.KitMem (InFoot WriteNoAlias)
open IsaWitness.Release.Export.KitStoreVec (CleanW)
open IsaWitness.Release.Export.SvebM1b (canon_eq_full reachFetchHyp)
open IsaWitness.Release.Export.Walk (AtExec)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUser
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
open IsaWitness.Std.Cycle.InstrFrame
local instance : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts :=
  IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StoreLocal_Facts
local instance : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
  IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts

/-- Guard for a SIMD&FP pair offset store (`STP_fpsimd_offset`): covers the combined `2 * n`-byte
footprint `[va, va + 2 * n)` with clean first half (`CleanW`) so the second `Mem.Call.write` sees
identical translations. -/
structure VecPairWriteGuard (s : State) (w : BitVec 32) (rn : BitVec 5) (va : BitVec 64) (n : Nat) :
    Prop where
  nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true
  av : FormAvoidsOkPL @scallPT userPcall fullInventory rebuildAvoid w
  bt : s.regs.PSTATE.BTYPE = 0#2
  oa : ∀ c, cfgAt (seeReset s) s.regs._PC = some c → c.oaBits < 56
  sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)
  naLo : WriteNoAlias (seeReset s) va n
  naHi : WriteNoAlias (seeReset s) (va + BitVec.ofNat 64 n) n
  sp : rn.toNat = 31 → (s.regs.SP_EL0 != Align_bits s.regs.SP_EL0 16) = false
  wr : ∀ i < 2 * n, (el0Write? (seeReset s) (va + BitVec.ofNat 64 i)).isSome
  normal : ∀ i < 2 * n, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s)
    (va + BitVec.ofNat 64 i)
  uniq : ∀ i < 2 * n, ∀ k < 2 * n, ∀ pa,
    el0ReadPA? (seeReset s) (va + BitVec.ofNat 64 i) = some pa →
    el0ReadPA? (seeReset s) (va + BitVec.ofNat 64 k) = some pa → i = k
  cleanLo : ∀ a, AtExec s w a →
    CleanW { a with regs := Register.SEE.set Forms.SimdFpPair.StpOffset.form.seeIndex a.regs } va n
  size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16
  low : va.toNat + 2 * n ≤ 2 ^ 55

private theorem castWidth_eq_cast {m k : Nat} (h : m = k) (x : BitVec m) :
    (Sail.BitVec.castWidth x : BitVec k) = x.cast h := by
  subst h; simp [Sail.BitVec.castWidth]

private theorem append_extractLsb_byte {n : Nat} (v1 v2 : BitVec (n * 8)) (j : Nat) (_hj : j < 2 * n) :
    ((Sail.BitVec.castWidth (v2 ++ v1) : BitVec (2 * n * 8)).extractLsb' (8 * j) 8) =
      if j < n then v1.extractLsb' (8 * j) 8 else v2.extractLsb' (8 * (j - n)) 8 := by
  have hw : n * 8 + n * 8 = 2 * n * 8 := by omega
  have hcast : (Sail.BitVec.castWidth (v2 ++ v1) : BitVec (2 * n * 8)) = (v2 ++ v1).cast hw :=
    castWidth_eq_cast hw (BitVec.append v2 v1)
  rw [hcast]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  split
  · rename_i hlt
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append,
      hk, decide_true, Bool.true_and, show 8 * j + k < n * 8 by omega, ↓reduceIte]
  · rename_i hge
    have hsub : 8 * j + k - n * 8 = 8 * (j - n) + k := by omega
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append,
      hk, decide_true, Bool.true_and, show ¬ 8 * j + k < n * 8 by omega, ↓reduceIte, hsub]

private theorem writeNoAlias_transport {st u1 : State} {va : BitVec 64} {n : Nat}
    (hna : WriteNoAlias st va n)
    (hcfg : ∀ x, cfgAt u1 x = cfgAt st x)
    (htr : ∀ (y : BitVec 64) (c' : Translate.Cfg) (ac : Access), cfgAt st y = some c' →
      translate c' (memOf u1) ac y = translate c' (memOf st) ac y) :
    WriteNoAlias u1 va n := by
  have hpaEq : ∀ q, el0ReadPA? u1 q = el0ReadPA? st q := by
    intro q
    unfold el0ReadPA?
    rw [hcfg q]
    have hbind : ∀ (o : Option Translate.Cfg) (f g : Translate.Cfg → Option Nat),
        (∀ c', o = some c' → f c' = g c') → (o >>= f) = (o >>= g) := by
      rintro (_ | c') f g h
      · rfl
      · exact h c' rfl
    exact hbind (cfgAt st q) _ _ fun c' hc => by rw [htr q c' _ hc]
  obtain ⟨h1, h2, h3⟩ := hna
  refine ⟨fun y hy j hj pa hp1 hp2 => h1 y hy j hj pa ((hpaEq _).symm.trans hp1) ((hpaEq _).symm.trans hp2),
    fun j hj pa hp y c' ac hc d hd => ?_, fun y pa hy hp j hj c' ac hc d hd => ?_⟩
  · have hc' : cfgAt st y = some c' := (hcfg y).symm.trans hc
    rw [htr y c' ac hc'] at hd
    exact h2 j hj pa ((hpaEq _).symm.trans hp) y c' ac hc' d hd
  · have hc' : cfgAt st (va + BitVec.ofNat 64 j) = some c' := (hcfg _).symm.trans hc
    rw [htr _ c' ac hc'] at hd
    exact h3 y pa hy ((hpaEq _).symm.trans hp) j hj c' ac hc' d hd

private theorem pairReadV_castWidth (sz : IsaWitness.Forms.Impl.LdstKit.VectorPairSize)
    (rt : Fin 32) (r : Regs) :
    (Sail.BitVec.castWidth (IsaWitness.Forms.Impl.SimdReg.readV rt sz.transfer.bits r) :
      BitVec (sz.transfer.bytes * 8)) =
      IsaWitness.Forms.Impl.SimdReg.readV rt sz.transfer.bits r := by
  cases sz <;> rfl

private theorem pairReadV_both_castWidth (sz : IsaWitness.Forms.Impl.LdstKit.VectorPairSize)
    (rt rt2 : Fin 32) (r : Regs) :
    (Sail.BitVec.castWidth
      (IsaWitness.Forms.Impl.SimdReg.readV rt2 sz.transfer.bits r ++
        IsaWitness.Forms.Impl.SimdReg.readV rt sz.transfer.bits r) :
      BitVec (2 * sz.transfer.bytes * 8)) =
      Sail.BitVec.castWidth
        ((Sail.BitVec.castWidth (IsaWitness.Forms.Impl.SimdReg.readV rt2 sz.transfer.bits r) :
            BitVec (sz.transfer.bytes * 8)) ++
          (Sail.BitVec.castWidth (IsaWitness.Forms.Impl.SimdReg.readV rt sz.transfer.bits r) :
            BitVec (sz.transfer.bytes * 8))) := by
  cases sz <;> rfl

theorem stpVecOff {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (x : Forms.SimdFpPair.StpOffset.Fields)
    (cf : classifyForm w = some Forms.SimdFpPair.StpOffset.form)
    (enc : Forms.SimdFpPair.StpOffset.encode x = w)
    (sz : IsaWitness.Forms.Impl.LdstKit.VectorPairSize)
    (hsz : Forms.SimdFpPair.pairSize x.opc = some sz)
    (g : VecPairWriteGuard s w x.rn
      (storeVAB x.rn (Forms.SimdFpPair.pairOffset sz x.imm) s.regs) sz.transfer.bytes)
    (cfg : ∀ a, AtExec s w a → VecConfig a.regs) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      WritePost s t (storeVAB x.rn (Forms.SimdFpPair.pairOffset sz x.imm) s.regs)
        (2 * sz.transfer.bytes)
        (Sail.BitVec.castWidth
          (IsaWitness.Forms.Impl.SimdReg.readV (Forms.SimdFpPair.pairRegister x.rt2)
              sz.transfer.bits s.regs ++
            IsaWitness.Forms.Impl.SimdReg.readV (Forms.SimdFpPair.pairRegister x.rt)
              sz.transfer.bits s.regs)) := by
  obtain ⟨_, _, _, B⟩ := r.start
  have H := B.H
  have hCL := IsaWitness.Export.C2.cfgAtControlLocal
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  let see := Forms.SimdFpPair.StpOffset.form.seeIndex
  let off := Forms.SimdFpPair.pairOffset sz x.imm
  let va := storeVAB x.rn off s.regs
  let n := sz.transfer.bytes
  let rt := Forms.SimdFpPair.pairRegister x.rt
  let rt2 := Forms.SimdFpPair.pairRegister x.rt2
  let v1 : BitVec (n * 8) := Sail.BitVec.castWidth
    (IsaWitness.Forms.Impl.SimdReg.readV rt sz.transfer.bits s.regs)
  let v2 : BitVec (n * 8) := Sail.BitVec.castWidth
    (IsaWitness.Forms.Impl.SimdReg.readV rt2 sz.transfer.bits s.regs)
  let vboth : BitVec (2 * n * 8) := Sail.BitVec.castWidth
    (IsaWitness.Forms.Impl.SimdReg.readV rt2 sz.transfer.bits s.regs ++
      IsaWitness.Forms.Impl.SimdReg.readV rt sz.transfer.bits s.regs)
  have hcast1 := pairReadV_castWidth sz rt s.regs
  have hcast2 := pairReadV_castWidth sz rt2 s.regs
  have hvboth := pairReadV_both_castWidth sz rt rt2 s.regs
  let eff := fun (a b : State) =>
    Ok15Agree (Register.SEE.set see a.regs) b.regs ∧
    b.regs.PSTATE = (Register.SEE.set see a.regs).PSTATE ∧
    ∃ st u1 u2, st.regs = Register.SEE.set see a.regs ∧ st.mem = a.mem ∧
      VecWriteCallPost st va n v1 u1 ∧
      VecWriteCallPost u1 (va + BitVec.ofNat 64 n) n v2 u2 ∧
      (∀ (y : BitVec 64) (c' : Translate.Cfg) (ac : Access), cfgAt st y = some c' →
        translate c' (memOf u1) ac y = translate c' (memOf st) ac y) ∧
      (∀ i < 2 * n, ∀ k < 2 * n, ∀ pa,
        el0ReadPA? st (va + BitVec.ofNat 64 i) = some pa →
        el0ReadPA? st (va + BitVec.ofNat 64 k) = some pa → i = k) ∧
      b.mem = u2.mem
  have shape : ∀ k ∈ Forms.SimdFpPair.StpOffset.data.cases, BtiShape see []
      (IsaWitness.Forms.Impl.LdstKit.strVectorPairProg .offset sz x.rn rt rt2 off)
      (k.prog Rat x) := by
    intro k hk
    have hprog : Forms.SimdFpPair.StpOffset.program x =
        IsaWitness.Forms.Impl.LdstKit.strVectorPairProg .offset sz x.rn rt rt2 off := by
      unfold Forms.SimdFpPair.StpOffset.program
      rw [hsz]
    rcases List.mem_cons.mp hk with rfl | h
    · exact ⟨false, congrArg (IsaWitness.Std.BtiStep.decodePrefix _ [])
        (congrArg (IsaWitness.Forms.Impl.EodCases.eodW false) hprog)⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨true, congrArg (IsaWitness.Std.BtiStep.decodePrefix _ [])
          (congrArg (IsaWitness.Forms.Impl.EodCases.eodW true) hprog)⟩
      · cases h
  suffices h : ∃ t, UserCycle Rat fullInventory s t ∧ ∃ a b, Frame s t w a b ∧ eff a b by
    obtain ⟨t, cyc, a, b, fr, hok15, hpstB, st, u1, u2, er, em, pw1, pw2, htr1, huniqSt, mem⟩ := h
    obtain ⟨sf, draw, reach⟩ := fr.reach
    obtain ⟨call, rd, sepSt, wna, -⟩ := Step.st_view hCL hS4 B.H reach g.sep er em
    have hcfgU2 : ∀ q, cfgAt u2 q = cfgAt st q := fun q => (pw2.2.2.1 q).trans (pw1.2.2.1 q)
    have tt : ∀ q, el0ReadByte? t q = el0ReadByte? u2 q := fun q =>
      IsaWitness.Cycle.Proof.User.Translation.el0ReadByte_of_cfg
        (fun y => (fr.cfg y).trans ((call y).symm.trans (hcfgU2 y).symm)) (fr.mem.trans mem) q
    have hna1 := wna va n g.naLo
    have hna2 := writeNoAlias_transport (wna (va + BitVec.ofNat 64 n) n g.naHi) pw1.2.2.1 htr1
    have hsepU1 : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint u1 := by
      intro x y c' pa hc' hpa a ha k hk
      have hcS : cfgAt st y = some c' := (pw1.2.2.1 y).symm.trans hc'
      have hpaS : el0ReadPA? st x = some pa := by
        have hpaEq : el0ReadPA? u1 x = el0ReadPA? st x := by
          unfold el0ReadPA?; rw [pw1.2.2.1 x]
          have hbind : ∀ (o : Option Translate.Cfg) (f g : Translate.Cfg → Option Nat),
              (∀ c'', o = some c'' → f c'' = g c'') → (o >>= f) = (o >>= g) := by
            rintro (_ | c'') f g h
            · rfl
            · exact h c'' rfl
          exact hbind (cfgAt st x) _ _ fun c'' hc => by rw [htr1 x c'' _ hc]
        exact hpaEq.symm.trans hpa
      rw [htr1 y c' _ hcS] at ha
      exact sepSt x y c' pa hcS hpaS a ha k hk
    obtain ⟨fr1, rb1⟩ := pw1.2.2.2 sepSt hna1
    obtain ⟨fr2, rb2⟩ := pw2.2.2.2 hsepU1 hna2
    have kept : UserKeptV1 a.regs b.regs :=
      userKeptV1_trans ⟨userKept_see _ _, extraKept_see _ _⟩ (ok15_userKeptV1 hok15 hpstB)
    refine ⟨t, cyc.1, cyc.2.2.2, cyc, logged cyc.1,
      IsaWitness.Release.Export.KitBranch.userKeptV1_cycle fr.proj fr.ps r.el kept fr.agree, fr.pc, ?_, ?_, ?_⟩
    · rw [gpr_of_endAgree fr.agree, ok15_gpr hok15]
      exact gpr_of_projRegs fr.proj
    · intro q hq hnot
      have hnot1 : ¬ InFoot va n q := fun ⟨j, hj, he⟩ => hnot ⟨j, by omega, he⟩
      have hnot2 : ¬ InFoot (va + BitVec.ofNat 64 n) n q := fun ⟨j, hj, he⟩ =>
        hnot ⟨n + j, by omega, by
          have hadd : (va + BitVec.ofNat 64 n) + BitVec.ofNat 64 j = va + BitVec.ofNat 64 (n + j) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          rw [← hadd]; exact he⟩
      exact (tt q).trans ((fr2 q hq hnot2).trans ((fr1 q hq hnot1).trans (rd q)))
    · intro j hj
      change el0ReadByte? t (va + BitVec.ofNat 64 j) = some (vboth.extractLsb' (8 * j) 8)
      dsimp only [vboth]; rw [hvboth, append_extractLsb_byte v1 v2 j hj]
      split
      · rename_i hlt
        have hnot2 : ¬ InFoot (va + BitVec.ofNat 64 n) n (va + BitVec.ofNat 64 j) := by
          rintro ⟨k, hk, he⟩
          have hlow : va.toNat + 2 * n ≤ 2 ^ 55 := g.low
          have h1 : (va + BitVec.ofNat 64 j).toNat = va.toNat + j := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          have h2 : ((va + BitVec.ofNat 64 n) + BitVec.ofNat 64 k).toNat = va.toNat + n + k := by
            rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
          have hu1 : IsaWitness.Release.Export.KitMem.untag (va + BitVec.ofNat 64 j) = va + BitVec.ofNat 64 j :=
            KitMem.untag_of_lt (by omega)
          have hu2 : IsaWitness.Release.Export.KitMem.untag ((va + BitVec.ofNat 64 n) + BitVec.ofNat 64 k) =
              (va + BitVec.ofNat 64 n) + BitVec.ofNat 64 k :=
            KitMem.untag_of_lt (by omega)
          have hte : (va + BitVec.ofNat 64 j).toNat =
              ((va + BitVec.ofNat 64 n) + BitVec.ofNat 64 k).toNat := by
            have he' : IsaWitness.Release.Export.KitMem.untag (va + BitVec.ofNat 64 j) =
                IsaWitness.Release.Export.KitMem.untag ((va + BitVec.ofNat 64 n) + BitVec.ofNat 64 k) := he
            rw [hu1, hu2] at he'
            exact congrArg BitVec.toNat he'
          rw [h1, h2] at hte
          omega
        have hq55 : (va + BitVec.ofNat 64 j).getLsbD 55 = false := by
          have : va.toNat + 2 * n ≤ 2 ^ 55 := g.low
          have hlt55 : (va + BitVec.ofNat 64 j).toNat < 2 ^ 55 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          exact Nat.testBit_lt_two_pow hlt55
        exact (tt _).trans ((fr2 _ hq55 hnot2).trans (rb1 j hlt))
      · rename_i hge
        have heq : va + BitVec.ofNat 64 j =
            (va + BitVec.ofNat 64 n) + BitVec.ofNat 64 (j - n) := by
          symm; rw [BitVec.add_assoc, ← BitVec.ofNat_add, show n + (j - n) = j by omega]
        rw [heq]
        exact (tt _).trans (rb2 (j - n) (by omega))
  apply straight r g.nr g.av Forms.SimdFpPair.StpOffset.data rfl cf x enc _ shape
  intro a hr p hp
  have gc := cfg a hr
  have hcleanA := g.cleanLo a hr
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
  have hva : ∀ r0, r0 = Register.SEE.set see a.regs → storeVAB x.rn off r0 = va := by
    intro r0 hr0
    rw [hr0]; unfold storeVAB
    exact congrArg (· + off) (baseVal_congr x.rn gprA spA)
  have hval1 : ∀ r0, r0 = Register.SEE.set see a.regs →
      IsaWitness.Forms.Impl.SimdReg.readV rt sz.transfer.bits r0 =
        IsaWitness.Forms.Impl.SimdReg.readV rt sz.transfer.bits s.regs := by
    intro r0 hr0; rw [hr0]; exact readV_eq_of_Z _ sz.transfer.bits (zA.trans rfl)
  have hval2 : ∀ r0, r0 = Register.SEE.set see a.regs →
      IsaWitness.Forms.Impl.SimdReg.readV rt2 sz.transfer.bits r0 =
        IsaWitness.Forms.Impl.SimdReg.readV rt2 sz.transfer.bits s.regs := by
    intro r0 hr0; rw [hr0]; exact readV_eq_of_Z _ sz.transfer.bits (zA.trans rfl)
  have hspZ : x.rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad z.regs = false := by
    intro h
    unfold IsaWitness.Forms.Impl.LdstKit.spBad
    rw [ez]
    change (_ && (a.regs.SP_EL0 != Align_bits a.regs.SP_EL0 16)) = false
    rw [spA]
    change (_ && (s.regs.SP_EL0 != Align_bits s.regs.SP_EL0 16)) = false
    rw [g.sp h, Bool.and_false]
  have Hc := H; rw [← canon_eq_full I₀ rfl] at Hc
  have huPa := userPcall_at_exec hS4 Hc B.hK B.hP sf a draw w reach
  obtain ⟨ti, cfgA, -⟩ := IsaWitness.Std.SveV1.fetchTaken hCL hS4 (IsaWitness.Release.Export.SvebM1b.reachFetchHyp H) reach
  have hadd0 : Sail.BitVec.addInt va 0 = va := by
    have := IsaWitness.Std.Mem.Store.addInt_natCast va 0
    simpa using this
  have haddN : Sail.BitVec.addInt va (n : Int) = va + BitVec.ofNat 64 n :=
    IsaWitness.Std.Mem.Store.addInt_natCast va n
  have hhi_add : ∀ i : Nat, (va + BitVec.ofNat 64 n) + BitVec.ofNat 64 i =
      va + BitVec.ofNat 64 (n + i) := fun i => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hlowAll : va.toNat + 2 * n ≤ 2 ^ 55 := g.low
  have hlow1 : va.toNat + n ≤ 2 ^ 55 := by omega
  have hlow2 : (va + BitVec.ofNat 64 n).toNat + n ≤ 2 ^ 55 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  let P1 : State → State → Prop := fun st u1 =>
    VecWriteCallPost st va n v1 u1 ∧
    (∀ (y : BitVec 64) (c' : Translate.Cfg) (ac : Access), cfgAt st y = some c' →
      translate c' (memOf u1) ac y = translate c' (memOf st) ac y) ∧
    (∀ q, (st.mem.get? q).isSome → (u1.mem.get? q).isSome) ∧
    (∀ i < 2 * n, ∀ k < 2 * n, ∀ pa,
      el0ReadPA? st (va + BitVec.ofNat 64 i) = some pa →
      el0ReadPA? st (va + BitVec.ofNat 64 k) = some pa → i = k)
  let P2 : State → State → Prop := fun u1 u2 =>
    VecWriteCallPost u1 (va + BitVec.ofNat 64 n) n v2 u2
  obtain ⟨st, u1, u2, b, er, em, ⟨pw1, htr1, hmem1, huniqSt⟩, pw2, run, mem, hok15, hpst⟩ :=
    storeVectorPairRun sz x.rn rt rt2 off z
      (fun p => vecFpen p z (by rw [ez]; exact ⟨gc.el1, gc.el2, gc.tfp, gc.el3⟩))
      hspZ idle P1 P2
      (by
        intro st accD hr0 hm0
        have hr' : st.regs = Register.SEE.set see a.regs := hr0.trans ez
        have hm' : st.mem = a.mem := hm0.trans mz
        have wr1 := vectorWriteReadyNormal H reach hr' hm'
          (fun i hi => g.wr i (by omega)) (fun i hi => g.normal i (by omega))
          g.size (pair := false) (fun h => Bool.noConfusion h) hlow1 (x.rn.toNat != 31) accD
        have hbp : st.regs.bank_Int .NUM_BREAKPOINTS ≠ -1 := by rw [hr']; exact huPa.1.1.1
        have hwp : st.regs.bank_Int .NUM_WATCHPOINTS ≠ -1 := by rw [hr']; exact huPa.1.1.2.1
        have hcb : st.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1 := by rw [hr']; exact huPa.1.1.2.2
        have cstA : ∀ q, cfgAt st q = cfgAt a q := fun q =>
          (IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.cfgAt_regs_only
            { a with regs := Register.SEE.set see a.regs } st q hr').trans
            (IsaWitness.ModelIface.Step.S3Undef.Facts.see_cfgAt a see q)
        have huniq2n : ∀ i < 2 * n, ∀ k < 2 * n, ∀ pa,
            el0ReadPA? st (va + BitVec.ofNat 64 i) = some pa →
            el0ReadPA? st (va + BitVec.ofNat 64 k) = some pa → i = k := by
          intro i hi k hk pa h1 h2
          rw [Step.readPA_eq_of cstA hm'] at h1 h2
          exact g.uniq i hi k hk pa
            (IsaWitness.Cycle.Proof.User.Translation.readPA_before ti (cfgA _) h1)
            (IsaWitness.Cycle.Proof.User.Translation.readPA_before ti (cfgA _) h2)
        obtain ⟨-, -, -, wna, -⟩ := Step.st_view hCL hS4 H reach g.sep hr' hm'
        have hna1 := wna va n g.naLo
        have hcleanSt : CleanW st va n := cleanW_of_regs_mem hcleanA hr' hm'
        obtain ⟨u1, hu1, pw1, htr1, hmem1⟩ :=
          vecWriteCall_post_clean wr1 rfl hbp hwp hcb
            (fun i hi k hk pa h1 h2 => huniq2n i (by omega) k (by omega) pa h1 h2)
            hna1 hcleanSt v1
        refine ⟨u1, ?_, pw1.1, pw1.2.1, pw1, htr1, hmem1, huniq2n⟩
        change (Call.mem (Mem.Call.write (Sail.BitVec.addInt (storeVAB x.rn off st.regs) 0) _ _ _)).run st = _; rw [hva st.regs hr', hadd0, hval1 st.regs hr']
        change (Call.mem (Mem.Call.write va n _ (IsaWitness.Forms.Impl.SimdReg.readV rt sz.transfer.bits s.regs))).run st = .ok () u1
        rw [← hcast1]; exact hu1)
      (by
        intro st u1 accD hr0 hm0 ⟨pw1, htr1, hmem1, huniq2n⟩
        have hr' : st.regs = Register.SEE.set see a.regs := hr0.trans ez
        have hm' : st.mem = a.mem := hm0.trans mz
        have wr2St := vectorWriteReadyNormal H reach hr' hm'
          (va := va + BitVec.ofNat 64 n) (n := n)
          (fun i hi => by rw [hhi_add]; exact g.wr (n + i) (by omega))
          (fun i hi => by rw [hhi_add]; exact g.normal (n + i) (by omega))
          g.size (pair := false) (fun h => Bool.noConfusion h) hlow2 (x.rn.toNat != 31) accD
        obtain ⟨bu, -, eu, -, -⟩ := IsaWitness.Release.Export.SvebM1b.site_mem see H reach
        have hAgSee : Agree IsaWitness.Release.Export.CycleKeepsUser.keepLocs a.regs (Register.SEE.set see a.regs) :=
          agree_of_singletons fun l hl =>
            IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_of_restore
              (seeSet_restore see a.regs) (fun x hx => by
                rw [List.mem_singleton] at hx; subst hx
                exact (by decide : ∀ l ∈ IsaWitness.Release.Export.CycleKeepsUser.keepLocs, (Loc.bInt .SEE).overlaps l = false) l hl)
        have hCenU : CensusReady (Register.SEE.set see a.regs) :=
          census_of_agree hAgSee huPa.2.1
        have wr2U1 := writeReady_after_cleanWrite wr2St rfl hr' eu hCenU bu.littleEndian
          pw1.1 pw1.2.1 pw1.2.2.1 htr1 hmem1
        obtain ⟨hbpEq, hwpEq, hcbEq⟩ := ok15_debugCounts pw1.1
        have hbp : u1.regs.bank_Int .NUM_BREAKPOINTS ≠ -1 := by
          rw [hbpEq, hr']; exact huPa.1.1.1
        have hwp : u1.regs.bank_Int .NUM_WATCHPOINTS ≠ -1 := by
          rw [hwpEq, hr']; exact huPa.1.1.2.1
        have hcb : u1.regs.bank_Int .«__num_ctx_breakpoints» ≠ -1 := by
          rw [hcbEq, hr']; exact huPa.1.1.2.2
        have hpaEq : ∀ q, el0ReadPA? u1 q = el0ReadPA? st q := by
          intro q; unfold el0ReadPA?; rw [pw1.2.2.1 q]
          have hbind : ∀ (o : Option Translate.Cfg) (f g : Translate.Cfg → Option Nat),
              (∀ c', o = some c' → f c' = g c') → (o >>= f) = (o >>= g) := by
            rintro (_ | c') f g h
            · rfl
            · exact h c' rfl
          exact hbind (cfgAt st q) _ _ fun c' hc => by rw [htr1 q c' _ hc]
        have huniq2 : ∀ i < n, ∀ k < n, ∀ pa,
            el0ReadPA? u1 ((va + BitVec.ofNat 64 n) + BitVec.ofNat 64 i) = some pa →
            el0ReadPA? u1 ((va + BitVec.ofNat 64 n) + BitVec.ofNat 64 k) = some pa → i = k := by
          intro i hi k hk pa h1 h2
          rw [hpaEq, hhi_add] at h1 h2
          have := huniq2n (n + i) (by omega) (n + k) (by omega) pa h1 h2
          omega
        obtain ⟨u2, hu2, pw2⟩ := vecWriteCall_post wr2U1 rfl hbp hwp hcb huniq2 v2
        refine ⟨u2, ?_, pw2.1, pw2.2.1, pw2⟩
        change (Call.mem (Mem.Call.write (Sail.BitVec.addInt (storeVAB x.rn off st.regs) _) _ _ _)).run u1 = _; rw [hva st.regs hr', haddN, hval2 st.regs hr']
        change (Call.mem (Mem.Call.write (va + BitVec.ofNat 64 n) n _
          (IsaWitness.Forms.Impl.SimdReg.readV rt2 sz.transfer.bits s.regs))).run u1 = .ok () u2
        rw [← hcast2]; exact hu2)
  rw [ez] at hok15 hpst
  exact ⟨b, hz.trans run,
    (ok15_pc hok15).trans rfl,
    (ok15_branchTakenBit hok15).trans rfl,
    hpst.trans rfl,
    hok15, hpst, st, u1, u2, er.trans ez, em.trans mz, pw1, pw2, htr1, huniqSt, mem⟩

end CertiFFI.Programs.Signer.Runtime.SealWitness.Path
end
