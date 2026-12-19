/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2.StepsDec
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2.MrsStep

/-!
# `DecRefV2.StepsMf`: per-step `hM` lemmas for `mi_free` (steps `18..38`, D2617 K2)

Proves `t.regs._PC = ... ∧ Inv e s0 (k + 1) t` for every `mi_free` trace step (`18..38`; step 28
is already proved in `MrsStep.hM_28`). Zero tracked image literals: all constants come from
generated `DecRefV2.Code` / `FreeObj` / `DecRef`.
-/

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof CertiFFI.Card.Execution.Proof IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.LineCert
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Std.Translate IsaWitness.Forms.Impl
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export.CalleeSummary
open Push (invF cases_ldr cases_str rdv rdv_eq ldVal)
open Push.Ent (le wr)
set_option linter.unusedSectionVars false
set_option autoImplicit false

/-! ## 1. Reusable `viewAt_step`, store-byte, and `gAt` / bitfield value helpers -/

theorem viewAt_step (e : Ent) (k : Nat) (p : BitVec 64)
    (f : (BitVec 64 → Option (BitVec 8)) → BitVec 64 → Option (BitVec 8))
    (h : ∀ v, e.stepView k v p = f v p) :
    e.viewAt (k + 1) p = f (e.viewAt k) p := by rw [Ent.viewAt.eq_2, h]

private abbrev havN [IsaWitness.ModelIface.ModelFacts.ForArch] [IsaWitness.ModelIface.Step.StepFacts]
    (k : Nat) (hk : k < fastLen) (h28 : k ≠ 28) (h38 : k ≠ 38) (h45 : k ≠ 45) :
    FormAvoidsOkPL @scallPT userPcall invF (rebuildAvoid ++ btLocs) (words k) :=
  hav_nonRet k hk h28 h38 h45

private theorem inv_cast {e : Ent} {s0 t : State} {k₁ k₂ : Nat} (h : k₁ = k₂)
    (hI : Inv e s0 k₁ t) : Inv e s0 k₂ t := h ▸ hI

private theorem mfPc_lt55 {e : Ent} (hok : e.Ok) (j : Nat) (hj : j < 28) :
    (e.b + mfEntry + BitVec.ofNat 64 (4 * j)).toNat < 2 ^ 55 := by
  have hb := hok.bLo
  have hm : mfEntry.toNat + 4 * 28 ≤ mapLimit := by decide
  bv_omega

private theorem storeData64_byte (r : ArmFull.Regs) (Rt : BitVec 5) (hRt : Rt.toNat < 31)
    (v : BitVec 64) (hr : r.gpr[Rt.toNat] = v) (j : Nat) (_hj : j < 8) :
    (Sail.BitVec.castWidth (m := IsaWitness.Forms.Impl.LdstKit.dbytes 64 * 8)
      (IsaWitness.Forms.Impl.LdstKit.storeData 64 Rt r)).extractLsb' (8 * j) 8 = le v j := by
  rw [storeData64_eq Rt hRt r, hr]; rfl

private theorem storeData32_byte (r : ArmFull.Regs) (Rt : BitVec 5) (hRt : Rt.toNat < 31)
    (v : BitVec 32) (hr : r.gpr[Rt.toNat] = v.setWidth 64) (j : Nat) (_hj : j < 4) :
    (Sail.BitVec.castWidth (m := IsaWitness.Forms.Impl.LdstKit.dbytes 32 * 8)
      (IsaWitness.Forms.Impl.LdstKit.storeData 32 Rt r)).extractLsb' (8 * j) 8 = le v j := by
  have hsd : IsaWitness.Forms.Impl.LdstKit.storeData 32 Rt r = v := by
    simp only [IsaWitness.Forms.Impl.LdstKit.storeData, show Rt.toNat ≠ 31 by omega, ↓reduceIte,
      Vector.getElem?_eq_getElem hRt, Option.getD_some, hr, Sail.BitVec.castWidth,
      ↓reduceDIte]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi]
  rw [hsd]; simp only [IsaWitness.Forms.Impl.LdstKit.dbytes, Sail.BitVec.castWidth, le]; rfl

private theorem shl_zero (x : BitVec 64) : x <<< 0 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem adrp_page_eq :
    (mfEntry &&& ~~~0xfff#64) + Forms.AddressRelative.displacement true FreeObj.adrpX8O =
      mapPage :=
  bv_eq_kernel _ _ (by decide +kernel)

private theorem lsrX9_val (g : Vector (BitVec 64) 31) (x : BitVec 64) (h0 : g[0] = x) :
    KitL1.bitfieldG false true DecRef.lsrX9 DecRef.lsrX9W DecRef.lsrX9T g = x >>> 26 := by
  have hw : DecRef.lsrX9W = (0xffffffffffffffff#64 : BitVec 64) := bv_eq_kernel _ _ (by decide +kernel)
  have ht : DecRef.lsrX9T = (0x3fffffffff#64 : BitVec 64) := bv_eq_kernel _ _ (by decide +kernel)
  unfold KitL1.bitfieldG; rw [hw, ht]
  unfold KitL1.operandG Forms.Bitfield.result DecRef.lsrX9
  simp only [KitL1.onGpr, IsaWitness.Forms.Impl.Forms.LogicalImm.operand,
    IsaWitness.Forms.Impl.Forms.LogicalImm.width,
    IsaWitness.Forms.Impl.Forms.AddSubShift.rd64,
    show (0#5).toNat = 0 from rfl, show (26#6).toNat = 26 from rfl,
    show (0 = 31) = False by decide, show (26 == 0) = false by decide,
    Bool.false_eq_true, ↓reduceIte, ↓reduceDIte,
    Vector.getElem?_eq_getElem (by decide : 0 < 31), Option.getD_some, h0,
    ArmFull.Functions.ROR, Sail.BitVec.castWidth, Sail.BitVec.length,
    show Nat.mod 26 64 = 26 from rfl]
  clear hw ht h0 g
  change BitVec.setWidth 64 (0#64 &&& ~~~0x3fffffffff#64 |||
      (0#64 &&& ~~~0xffffffffffffffff#64 ||| (x >>> 26 ||| x <<< 38) &&& 0xffffffffffffffff#64) &&&
        0x3fffffffff#64) =
    x >>> 26
  rw [BitVec.setWidth_eq]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_zero, BitVec.getLsbD_not,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, Bool.false_and, Bool.false_or]
  have hff : (0xffffffffffffffff#64).getLsbD i = true := by
    have : (0xffffffffffffffff#64).toNat = 2 ^ 64 - 1 := rfl
    rw [BitVec.getLsbD, this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
  have h38 : (0x3fffffffff#64).getLsbD i = decide (i < 38) := by
    have : (0x3fffffffff#64).toNat = 2 ^ 38 - 1 := rfl
    rw [BitVec.getLsbD, this, Nat.testBit_two_pow_sub_one]
  rw [hff, h38, Bool.and_true]
  by_cases hlt : i < 38
  · simp [hlt]
  · simp [hlt, BitVec.getLsbD_of_ge x (26 + i) (by omega)]

private theorem ubfxX10_val (g : Vector (BitVec 64) 31) (x : BitVec 64) (h0 : g[0] = x) :
    KitL1.bitfieldG false true DecRef.ubfxX10 DecRef.ubfxX10W DecRef.ubfxX10T g =
      (x >>> 16) &&& 0x1fff#64 := by
  have hw : DecRef.ubfxX10W = (0xffff000000001fff#64 : BitVec 64) := bv_eq_kernel _ _ (by decide +kernel)
  have ht : DecRef.ubfxX10T = (0x1fff#64 : BitVec 64) := bv_eq_kernel _ _ (by decide +kernel)
  unfold KitL1.bitfieldG; rw [hw, ht]
  unfold KitL1.operandG Forms.Bitfield.result DecRef.ubfxX10
  simp only [KitL1.onGpr, IsaWitness.Forms.Impl.Forms.LogicalImm.operand,
    IsaWitness.Forms.Impl.Forms.LogicalImm.width,
    IsaWitness.Forms.Impl.Forms.AddSubShift.rd64,
    show (0#5).toNat = 0 from rfl, show (16#6).toNat = 16 from rfl,
    show (0 = 31) = False by decide, show (16 == 0) = false by decide,
    Bool.false_eq_true, ↓reduceIte, ↓reduceDIte,
    Vector.getElem?_eq_getElem (by decide : 0 < 31), Option.getD_some, h0,
    ArmFull.Functions.ROR, Sail.BitVec.castWidth, Sail.BitVec.length,
    show Nat.mod 16 64 = 16 from rfl]
  clear hw ht h0 g
  change BitVec.setWidth 64 (0#64 &&& ~~~0x1fff#64 |||
      (0#64 &&& ~~~0xffff000000001fff#64 ||| (x >>> 16 ||| x <<< 48) &&& 0xffff000000001fff#64) &&&
        0x1fff#64) =
    (x >>> 16) &&& 0x1fff#64
  rw [BitVec.setWidth_eq]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_zero, BitVec.getLsbD_not,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, Bool.false_and, Bool.false_or]
  have h13 : (0x1fff#64).getLsbD i = decide (i < 13) := by
    have : (0x1fff#64).toNat = 2 ^ 13 - 1 := rfl
    rw [BitVec.getLsbD, this, Nat.testBit_two_pow_sub_one]
  rw [h13]
  by_cases hlt : i < 13
  · have hw13 : (0xffff000000001fff#64).getLsbD i = true := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
        i = 10 ∨ i = 11 ∨ i = 12 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    simp [hlt, hw13, show ¬ 48 ≤ i by omega]
  · simp [hlt]

private theorem andX9_val (g : Vector (BitVec 64) 31) (x : BitVec 64) (h9 : g[9] = x) :
    Sail.BitVec.zeroExtend (KitL1.logicalImmG .LogicalOp_AND 9#5 0x3ffffffff8#64 g) 64 =
      x &&& 0x3ffffffff8#64 := by
  unfold KitL1.logicalImmG KitL1.logicalOperandG
  simp only [Forms.LogicalImm.applyOp, KitL1.rd64G,
    show (9#5).toNat = 9 from rfl, show (9 = 31) = False by decide, ↓reduceIte,
    Vector.getElem?_eq_getElem (by decide : 9 < 31), Option.getD_some, h9,
    Sail.BitVec.zeroExtend, BitVec.setWidth_eq]
  rfl

private theorem gAt_9_23 (e : Ent) : (e.gAt 23)[9] = e.a >>> 26 := by
  have hstep : ∀ v, (e.stepG 22 (e.stepG 21 (e.stepG 20 (e.stepG 19 v))))[9] = e.a >>> 26 :=
    fun v => by simp [Ent.stepG]
  rw [Ent.gAt.eq_2, Ent.gAt.eq_2, Ent.gAt.eq_2, Ent.gAt.eq_2]
  exact hstep (e.gAt 19)

private theorem gAt_8_29 (e : Ent) : (e.gAt 29)[8] = e.own := by
  have hstep : ∀ v, (e.stepG 28 (e.stepG 27 v))[8] = e.own :=
    fun v => by simp [Ent.stepG]
  rw [Ent.gAt.eq_2, Ent.gAt.eq_2]
  exact hstep (e.gAt 27)

private theorem gAt_9_29 (e : Ent) : (e.gAt 29)[9] = e.tls := by
  have hstep : ∀ v, (e.stepG 28 v)[9] = e.tls :=
    fun v => by simp [Ent.stepG]
  rw [Ent.gAt.eq_2]
  exact hstep (e.gAt 28)

private theorem gAt_8_34 (e : Ent) : (e.gAt 34)[8] = e.head := by
  have hstep : ∀ v, (e.stepG 33 (e.stepG 32 (e.stepG 31 v)))[8] = e.head :=
    fun v => by simp [Ent.stepG]
  rw [Ent.gAt.eq_2, Ent.gAt.eq_2, Ent.gAt.eq_2]
  exact hstep (e.gAt 31)

private theorem gAt_9_35 (e : Ent) : (e.gAt 35)[9] = e.used.setWidth 64 := by
  have hstep : ∀ v, (e.stepG 34 (e.stepG 33 (e.stepG 32 v)))[9] = e.used.setWidth 64 :=
    fun v => by simp [Ent.stepG]
  rw [Ent.gAt.eq_2, Ent.gAt.eq_2, Ent.gAt.eq_2]
  exact hstep (e.gAt 32)

private theorem gAt_8_36 (e : Ent) : (e.gAt 36)[8] = (e.used - 1#32).setWidth 64 := by
  have hstep : ∀ v, (e.stepG 35 v)[8] = (e.used - 1#32).setWidth 64 :=
    fun v => by simp [Ent.stepG]
  rw [Ent.gAt.eq_2]
  exact hstep (e.gAt 35)

private theorem stepG_untouched_30 (e : Ent) (v : Vector (BitVec 64) 31) (k : Nat)
    (h1 : 18 ≤ k) (h2 : k < 38) : (e.stepG k v)[30] = v[30] := by
  have : k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨
      k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 ∨ k = 32 ∨ k = 33 ∨ k = 34 ∨ k = 35 ∨
      k = 36 ∨ k = 37 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Ent.stepG]

private theorem gAt_30_18_38 (e : Ent) : ∀ k, 18 ≤ k → k ≤ 38 →
    (e.gAt k)[30] = e.b + decEntry + BitVec.ofNat 64 (4 * 67)
  | 0, h1, _ => by omega
  | k + 1, h1, h2 => by
    by_cases hk : k = 17
    · subst hk
      have hstep : ∀ v, (e.stepG 17 v)[30] = e.b + decEntry + BitVec.ofNat 64 (4 * 67) :=
        fun v => by simp [Ent.stepG]
      rw [Ent.gAt.eq_2]; exact hstep (e.gAt 17)
    · rw [Ent.gAt.eq_2, stepG_untouched_30 e (e.gAt k) k (by omega) (by omega)]
      exact gAt_30_18_38 e k (by omega) (by omega)

/-! ## 2. Steps `18..38` of `mi_free` -/

section StepsMf

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
variable
  [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
  [IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI)]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
  [IsaWitness.ModelIface.Step.S3Undef.Facts] [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  {real : Type} [SailReal real] [SailReal.Laws real]
  [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]

variable (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
  (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
  (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
  (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
include hCL hS4 hP hClean hDraws

theorem hM_18 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 18 s)
    (hR : Ready I hI (real := real) invF words Site 18 (seeReset s))
    (hcyc : UserCycle real invF s t)
    (hpcS : s.regs._PC = e.pcAt 18) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 19 t := by
  obtain ⟨-, -, -, -, -, -, -, hel, -⟩ := id hR
  have hel' : s.regs.PSTATE.EL = 0#2 := hel
  have hpc0 : (projRegs s).pc = e.b + mfEntry := by
    simp [projRegs, hel', hpcS, pcAt_mf e 18 (by decide) (by decide), idx]
  have hreg := FreeObj.adrpX8Step I hI invF words Site hCL hS4 hP hClean hDraws 18
    (FreeObj.encode_adrpX8.symm.trans (by decide +kernel)) (fun _ h => h) s t hR hcyc
  have hkeep := adrpX8Keep I hI invF words Site hCL hS4 hP hClean hDraws 18 (by decide +kernel)
    (fun _ h => h) s t hR hcyc
  have hI' : Inv e s0 (18 + 1) t :=
    hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 18 hInv hR
      (havN 18 (by decide) (by decide) (by decide) (by decide)) hcyc hreg hkeep
      (by
        have hadrp : KitL1.addrRelU true FreeObj.adrpX8O (projRegs s) = e.b + mapPage :=
          FreeObj.adrpX8_val_base (projRegs s) e.b hpc0 hok.bAl
        rw [hadrp, hInv.gpr]
        exact gAt_step e 18 (fun v => v.setIfInBounds 8 (e.b + mapPage)) (fun _ => rfl))
      rfl (fun _ => viewAt_noop e 18 _ (fun _ => rfl)) conds_off
  exact ⟨hreg.1, inv_cast (by decide) hI'⟩

theorem hM_19 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 19 s)
    (hR : Ready I hI (real := real) invF words Site 19 (seeReset s))
    (hcyc : UserCycle real invF s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 20 t := by
  have h0 : (KitL1.gprVec (projRegs s))[0] = e.a := by
    rw [KitL1.gprVec_projRegs, hInv.gpr]; exact gAt_0_le25 e 19 (by decide)
  have hreg := DecRef.lsrX9Step I hI invF words Site hCL hS4 hP hClean hDraws 19
    (DecRef.encode_lsrX9.symm.trans (by decide +kernel)) (fun _ h => h) s t hR hcyc
  have hkeep := lsrX9Keep I hI invF words Site hCL hS4 hP hClean hDraws 19 (by decide +kernel)
    (fun _ h => h) s t hR hcyc
  have hI' : Inv e s0 (19 + 1) t :=
    hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 19 hInv hR
      (havN 19 (by decide) (by decide) (by decide) (by decide)) hcyc hreg hkeep
      (by rw [lsrX9_val _ e.a h0, hInv.gpr]; exact gAt_step e 19 _ (fun _ => rfl))
      rfl (fun _ => viewAt_noop e 19 _ (fun _ => rfl)) conds_off
  exact ⟨hreg.1, inv_cast (by decide) hI'⟩

theorem hM_20 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 20 s)
    (hR : Ready I hI (real := real) invF words Site 20 (seeReset s))
    (hcyc : UserCycle real invF s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 21 t := by
  have h0 : (KitL1.gprVec (projRegs s))[0] = e.a := by
    rw [KitL1.gprVec_projRegs, hInv.gpr]; exact gAt_0_le25 e 20 (by decide)
  have hreg := DecRef.ubfxX10Step I hI invF words Site hCL hS4 hP hClean hDraws 20
    (DecRef.encode_ubfxX10.symm.trans (by decide +kernel)) (fun _ h => h) s t hR hcyc
  have hkeep := ubfxX10Keep I hI invF words Site hCL hS4 hP hClean hDraws 20 (by decide +kernel)
    (fun _ h => h) s t hR hcyc
  have hI' : Inv e s0 (20 + 1) t :=
    hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 20 hInv hR
      (havN 20 (by decide) (by decide) (by decide) (by decide)) hcyc hreg hkeep
      (by rw [ubfxX10_val _ e.a h0, hInv.gpr]; exact gAt_step e 20 _ (fun _ => rfl))
      rfl (fun _ => viewAt_noop e 20 _ (fun _ => rfl)) conds_off
  exact ⟨hreg.1, inv_cast (by decide) hI'⟩

theorem hM_21 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 21 s)
    (hR : Ready I hI (real := real) invF words Site 21 (seeReset s))
    (hcyc : UserCycle real invF s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 22 t := by
  obtain ⟨ks, hc⟩ := cases_ldr
  have hva : KitLdpPost.baseVal 8#5 (seeReset s).regs + (mapSlot - mapPage) = e.b + mapSlot := by
    simp only [KitLdpPost.baseVal]
    change s.regs.gpr[8] + (mapSlot - mapPage) = e.b + mapSlot
    rw [hInv.gpr, gAt_8_21 e]; bv_omega
  have hrd : ldVal 8 8#5 (mapSlot - mapPage) (seeReset s) = e.l1 := by
    unfold ldVal; rw [hva]
    simpa using rdv8_of_reads hInv (by have := hok.bLo; have := mapSlot_bound; bv_omega) hok.mapR
  have ⟨hpc, hI'⟩ : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 (21 + 1) t :=
    hM_ld I hI hCL hS4 hP hClean hDraws e hok s0 s t 21 hInv hR
      (havN 21 (by decide) (by decide) (by decide) (by decide)) hcyc
      Forms.LoadStore.LdrImmU.data rfl (by decide +kernel) _ _ ks hc FreeObj.x12
      (FreeObj.enc_12.trans (words_eq_freeObj 3 (by decide)).symm)
      64 64 false 8#5 8#5 (mapSlot - mapPage) FreeObj.prog_12 (by decide)
      (ldVal 8 8#5 (mapSlot - mapPage))
      (fun _ h => h.1) (fun _ h => h.2)
      (by rw [hrd]; simp only [show (8#5).toNat = 8 from rfl]; exact gAt_step e 21 (fun v => v.setIfInBounds 8 e.l1) (fun _ => rfl))
      rfl (fun _ => viewAt_noop e 21 _ (fun _ => rfl)) conds_off
  exact ⟨hpc, inv_cast (by decide) hI'⟩

theorem hM_22 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 22 s)
    (hR : Ready I hI (real := real) invF words Site 22 (seeReset s))
    (hcyc : UserCycle real invF s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 23 t := by
  have hreg := DecRef.movX1Step I hI invF words Site hCL hS4 hP hClean hDraws 22
    (DecRef.encode_movX1.symm.trans (by decide +kernel)) (fun _ h => h) s t hR hcyc
  have hkeep := movX1Keep I hI invF words Site hCL hS4 hP hClean hDraws 22 (by decide +kernel)
    (fun _ h => h) s t hR hcyc
  have hI' : Inv e s0 (22 + 1) t :=
    hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 22 hInv hR
      (havN 22 (by decide) (by decide) (by decide) (by decide)) hcyc hreg hkeep
      (by
        have h0 : (KitL1.gprVec (projRegs s))[0] = e.a := by
          rw [KitL1.gprVec_projRegs, hInv.gpr]; exact gAt_0_le25 e 22 (by decide)
        have hval : (IsaWitness.Forms.Impl.Forms.LogicalShift.result .LogicalOp_ORR false
            (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands DecRef.movX1)
            (KitL1.onGpr (KitL1.gprVec (projRegs s)))).1 = e.a := by
          simp [IsaWitness.Forms.Impl.Forms.LogicalShift.result,
            IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands, DecRef.movX1,
            IsaWitness.Forms.Impl.Forms.LogicalShift.value,
            IsaWitness.Forms.Impl.Forms.AddSubShift.decShift,
            IsaWitness.Forms.Impl.Forms.AddSubShift.rd64,
            KitL1.onGpr, h0]
          simp [Forms.LogicalImm.applyOp, IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2, Forms.VariableShift.shift]; exact shl_zero e.a
        rw [hval, hInv.gpr]; exact gAt_step e 22 (fun v => v.setIfInBounds 1 e.a) (fun _ => rfl))
      rfl (fun _ => viewAt_noop e 22 _ (fun _ => rfl)) conds_off
  exact ⟨hreg.1, inv_cast (by decide) hI'⟩

theorem hM_23 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 23 s)
    (hR : Ready I hI (real := real) invF words Site 23 (seeReset s))
    (hcyc : UserCycle real invF s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 24 t := by
  have h9 : (KitL1.gprVec (projRegs s))[9] = e.a >>> 26 := by
    rw [KitL1.gprVec_projRegs, hInv.gpr]; exact gAt_9_23 e
  have hreg := DecRef.andX9Step I hI invF words Site hCL hS4 hP hClean hDraws 23
    (DecRef.encode_andX9.symm.trans (by decide +kernel)) (fun _ h => h) s t hR hcyc
  have hkeep := andX9Keep I hI invF words Site hCL hS4 hP hClean hDraws 23 (by decide +kernel)
    (fun _ h => h) s t hR hcyc
  have hI' : Inv e s0 (23 + 1) t :=
    hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 23 hInv hR
      (havN 23 (by decide) (by decide) (by decide) (by decide)) hcyc hreg hkeep
      (by rw [andX9_val _ (e.a >>> 26) h9, hInv.gpr]; exact gAt_step e 23 _ (fun _ => rfl))
      rfl (fun _ => viewAt_noop e 23 _ (fun _ => rfl)) conds_off
  exact ⟨hreg.1, inv_cast (by decide) hI'⟩

theorem hM_24 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 24 s)
    (hR : Ready I hI (real := real) invF words Site 24 (seeReset s))
    (hcyc : UserCycle real invF s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 25 t := by
  have hva : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 8#5 (seeReset s).regs +
      Step.KitLoadReg.regOff 9#5
        (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind 3#3) 0 (seeReset s).regs = e.l1Slot := by
    rw [regOff_uxtx0 9#5 (by decide)]
    simp only [IsaWitness.Forms.Impl.Forms.AddSubShift.rd64, show (8#5).toNat = 8 from rfl,
      show (8 = 31) = False by decide, ↓reduceIte, Vector.getElem?_eq_getElem (by decide : 8 < 31),
      Option.getD_some]
    change s.regs.gpr[8] + s.regs.gpr[9] = e.l1Slot
    rw [hInv.gpr, gAt_8_24 e, gAt_9_24 e]
  have hrd : ldValR 8#5 9#5 0 (seeReset s) = e.l2 := by
    unfold ldValR; rw [hva]
    simpa using rdv8_of_reads hInv hok.l1Lo hok.l1R
  have ⟨hpc, hI'⟩ : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 (24 + 1) t :=
    hM_ldR I hI hCL hS4 hP hClean hDraws e hok s0 s t 24 hInv hR
      (havN 24 (by decide) (by decide) (by decide) (by decide)) hcyc
      Forms.LoadStore.LdrReg.data rfl (by decide +kernel) _ _ _ _ Step.ldrReg_cases
      ⟨1#1, 9#5, 3#3, 0#1, 8#5, 8#5⟩ (by decide +kernel)
      64 64 false 8#5 8#5 9#5 (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind 3#3) 0
      (Step.ldrReg_D 0#1 9#5 8#5 8#5) (by decide) (by decide)
      (ldValR 8#5 9#5 0)
      (fun _ h => h.1) (fun _ h => h.2)
      (by rw [hrd]; simp only [show (8#5).toNat = 8 from rfl]; exact gAt_step e 24 (fun v => v.setIfInBounds 8 e.l2) (fun _ => rfl))
      rfl (fun _ => viewAt_noop e 24 _ (fun _ => rfl)) conds_off
  exact ⟨hpc, inv_cast (by decide) hI'⟩

theorem hM_25 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 25 s)
    (hR : Ready I hI (real := real) invF words Site 25 (seeReset s))
    (hcyc : UserCycle real invF s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 26 t := by
  have hva : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 8#5 (seeReset s).regs +
      Step.KitLoadReg.regOff 10#5
        (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind 3#3) 3 (seeReset s).regs = e.l2Slot := by
    rw [regOff_uxtx3 10#5 (by decide)]
    simp only [IsaWitness.Forms.Impl.Forms.AddSubShift.rd64, show (8#5).toNat = 8 from rfl,
      show (8 = 31) = False by decide, ↓reduceIte, Vector.getElem?_eq_getElem (by decide : 8 < 31),
      Option.getD_some]
    change s.regs.gpr[8] + (s.regs.gpr[10] <<< 3) = e.l2Slot
    rw [hInv.gpr, gAt_8_25 e, gAt_10_25 e]
  have hrd : ldValR 8#5 10#5 3 (seeReset s) = e.pg := by
    unfold ldValR; rw [hva]
    simpa using rdv8_of_reads hInv hok.l2Lo hok.l2R
  have ⟨hpc, hI'⟩ : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 (25 + 1) t :=
    hM_ldR I hI hCL hS4 hP hClean hDraws e hok s0 s t 25 hInv hR
      (havN 25 (by decide) (by decide) (by decide) (by decide)) hcyc
      Forms.LoadStore.LdrReg.data rfl (by decide +kernel) _ _ _ _ Step.ldrReg_cases
      ⟨1#1, 10#5, 3#3, 1#1, 8#5, 0#5⟩ (by decide +kernel)
      64 64 false 8#5 0#5 10#5 (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind 3#3) 3
      (Step.ldrReg_D 1#1 10#5 8#5 0#5) (by decide) (by decide)
      (ldValR 8#5 10#5 3)
      (fun _ h => h.1) (fun _ h => h.2)
      (by rw [hrd]; simp only [show (0#5).toNat = 0 from rfl]; exact gAt_step e 25 (fun v => v.setIfInBounds 0 e.pg) (fun _ => rfl))
      rfl (fun _ => viewAt_noop e 25 _ (fun _ => rfl)) conds_off
  exact ⟨hpc, inv_cast (by decide) hI'⟩

theorem hM_26 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 26 s)
    (hR : Ready I hI (real := real) invF words Site 26 (seeReset s))
    (hcyc : UserCycle real invF s t)
    (hpcS : s.regs._PC = e.pcAt 26) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 27 t := by
  have hlow : (Forms.Branch.Compare.target (cbzFieldsOf (words 26)).imm19 s.regs).toNat < 2 ^ 55 := by
    have hse : Forms.Branch.Compare.target (cbzFieldsOf (words 26)).imm19 s.regs =
        s.regs._PC + BitVec.ofNat 64 (4 * 12) := by
      unfold Forms.Branch.Compare.target; congr 1
    rw [hse, hpcS, pcAt_mf e 26 (by decide) (by decide)]
    have heq : e.b + mfEntry + BitVec.ofNat 64 (4 * (idx 26 - 100)) + BitVec.ofNat 64 (4 * 12) =
        e.b + mfEntry + BitVec.ofNat 64 (4 * 20) := by simp only [idx]; bv_omega
    rw [heq]; exact mfPc_lt55 hok 20 (by decide)
  have ⟨hpc, hI'⟩ := hM_cbz I hI hCL hS4 hP hClean hDraws e hok s0 s t 26 hInv
    (cbzFieldsOf (words 26)) (by decide +kernel) (by decide +kernel) (fun _ h => h) hlow hR
    (havN 26 (by decide) (by decide) (by decide) (by decide)) hcyc
    (gAt_noop e 26 (fun _ => rfl)) rfl (fun _ => viewAt_noop e 26 _ (fun _ => rfl)) conds_off
  refine ⟨?_, inv_cast (by decide) hI'⟩
  have h0 : s.regs.gpr[0]'(by decide) = e.pg :=
    (congrArg (fun v : Vector (BitVec 64) 31 => v[0]'(by decide)) hInv.gpr).trans
      (gAt_0_26_39 e 26 (by decide) (by decide))
  have hz : ArmFull.Functions.IsZero (Forms.Branch.Compare.operand (cbzFieldsOf (words 26)).sf
      (cbzFieldsOf (words 26)).Rt.toNat s.regs) = false := by
    have hcf : cbzFieldsOf (words 26) = ⟨1#1, (cbzFieldsOf (words 26)).imm19, 0#5⟩ := by
      cases h : cbzFieldsOf (words 26) with
      | mk sf imm rt =>
        have h1 : sf = 1#1 := (congrArg Forms.Branch.CBZ.Fields.sf h).symm.trans (by decide +kernel)
        have h2 : rt = 0#5 := (congrArg Forms.Branch.CBZ.Fields.Rt h).symm.trans (by decide +kernel)
        subst h1; subst h2; rfl
    rw [hcf]
    simp [Forms.Branch.Compare.operand, Forms.Branch.Compare.size, Forms.Branch.Compare.gprValue,
      show (0#5).toNat = 0 from rfl, h0, ArmFull.Functions.IsZero, Sail.BitVec.length]
    cases hb : (e.pg == 0#64)
    · exact hb
    · exact absurd (beq_iff_eq.mp hb) hok.pgNz
  rw [hpc, hz]; rfl

theorem hM_27 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 27 s)
    (hR : Ready I hI (real := real) invF words Site 27 (seeReset s))
    (hcyc : UserCycle real invF s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 28 t := by
  obtain ⟨ks, hc⟩ := cases_ldr
  have hva : KitLdpPost.baseVal 0#5 (seeReset s).regs + 0#64 = e.pg := by
    simp only [KitLdpPost.baseVal, BitVec.add_zero]
    change s.regs.gpr[0] = e.pg
    rw [hInv.gpr]; exact gAt_0_26_39 e 27 (by decide) (by decide)
  have hrd : ldVal 8 0#5 0#64 (seeReset s) = e.own := by
    unfold ldVal; rw [hva]
    simpa using rdv8_of_reads hInv (by have := hok.pgLo; omega) hok.ownR
  have ⟨hpc, hI'⟩ : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 (27 + 1) t :=
    hM_ld I hI hCL hS4 hP hClean hDraws e hok s0 s t 27 hInv hR
      (havN 27 (by decide) (by decide) (by decide) (by decide)) hcyc
      Forms.LoadStore.LdrImmU.data rfl (by decide +kernel) _ _ ks hc FreeObj.x18
      (FreeObj.enc_18.trans (words_eq_freeObj 9 (by decide)).symm)
      64 64 false 0#5 8#5 0#64 FreeObj.prog_18 (by decide)
      (ldVal 8 0#5 0#64)
      (fun _ h => h.1) (fun _ h => h.2)
      (by rw [hrd]; simp only [show (8#5).toNat = 8 from rfl]; exact gAt_step e 27 (fun v => v.setIfInBounds 8 e.own) (fun _ => rfl))
      rfl (fun _ => viewAt_noop e 27 _ (fun _ => rfl)) conds_off
  exact ⟨hpc, inv_cast (by decide) hI'⟩

theorem hM_29 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 29 s)
    (hR : Ready I hI (real := real) invF words Site 29 (seeReset s))
    (hcyc : UserCycle real invF s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 30 t := by
  have hreg := Push.cmpX8X9Step I hI invF words Site hCL hS4 hP hClean hDraws 29
    (Push.encode_cmpX8X9.symm.trans (by decide +kernel)) (fun _ h => h) s t hR hcyc
  have hkeep := Push.cmpX8X9Keep I hI invF words Site hCL hS4 hP hClean hDraws 29
    (Push.encode_cmpX8X9.symm.trans (by decide +kernel)) (fun _ h => h) s t hR hcyc
  have heq : (KitL1.gprVec (projRegs s))[8] = (KitL1.gprVec (projRegs s))[9] := by
    rw [KitL1.gprVec_projRegs, hInv.gpr, gAt_8_29 e, gAt_9_29 e]; exact hok.owner
  have hcond : Conds (29 + 1) t :=
    { eq7 := fun h => by omega
      hi13 := fun h => by omega
      ne30 := fun _ => by
        have hz : t.regs.PSTATE.Z = 1#1 := by
          obtain ⟨-, -, ⟨-, hZ, -, -⟩, -⟩ := hreg
          simpa [cmpX8X9_eq_z _ heq] using hZ
        simp [Forms.Conditional.holds, hz]
      eq36 := fun h => by omega
      eq37 := fun h => by omega }
  have hI' : Inv e s0 (29 + 1) t :=
    hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 29 hInv hR
      (havN 29 (by decide) (by decide) (by decide) (by decide)) hcyc hreg hkeep
      (by rw [hInv.gpr, Push.set31]; exact (gAt_noop e 29 (fun _ => rfl)).symm)
      rfl (fun _ => viewAt_noop e 29 _ (fun _ => rfl)) hcond
  exact ⟨hreg.1, inv_cast (by decide) hI'⟩

theorem hM_30 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 30 s)
    (hR : Ready I hI (real := real) invF words Site 30 (seeReset s))
    (hcyc : UserCycle real invF s t)
    (hpcS : s.regs._PC = e.pcAt 30) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 31 t := by
  have hlow : (Forms.Branch.Compare.target (bcondFieldsOf (words 30)).imm19 s.regs).toNat < 2 ^ 55 := by
    have hse : Forms.Branch.Compare.target (bcondFieldsOf (words 30)).imm19 s.regs =
        s.regs._PC + BitVec.ofNat 64 (4 * 9) := by
      unfold Forms.Branch.Compare.target; congr 1
    rw [hse, hpcS, pcAt_mf e 30 (by decide) (by decide)]
    have heq : e.b + mfEntry + BitVec.ofNat 64 (4 * (idx 30 - 100)) + BitVec.ofNat 64 (4 * 9) =
        e.b + mfEntry + BitVec.ofNat 64 (4 * 21) := by simp only [idx]; bv_omega
    rw [heq]; exact mfPc_lt55 hok 21 (by decide)
  have ⟨hpc, hI'⟩ := hM_bcond I hI hCL hS4 hP hClean hDraws e hok s0 s t 30 hInv
    (bcondFieldsOf (words 30)) (by decide +kernel) (by decide +kernel) (fun _ h => h) hlow hR
    (havN 30 (by decide) (by decide) (by decide) (by decide)) hcyc
    (gAt_noop e 30 (fun _ => rfl)) rfl (fun _ => viewAt_noop e 30 _ (fun _ => rfl)) conds_off
  refine ⟨?_, inv_cast (by decide) hI'⟩
  have hcond : (bcondFieldsOf (words 30)).cond = 1#4 := by decide +kernel
  rw [hpc, hcond, hInv.conds.ne30 rfl]; rfl

theorem hM_31 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 31 s)
    (hR : Ready I hI (real := real) invF words Site 31 (seeReset s))
    (hcyc : UserCycle real invF s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 32 t := by
  obtain ⟨ks, hc⟩ := cases_ldr
  have hva : KitLdpPost.baseVal 0#5 (seeReset s).regs + 24#64 = e.pg + 24#64 := by
    simp only [KitLdpPost.baseVal]
    change s.regs.gpr[0] + 24#64 = e.pg + 24#64
    rw [hInv.gpr, gAt_0_26_39 e 31 (by decide) (by decide)]
  have hrd : ldVal 8 0#5 24#64 (seeReset s) = e.head := by
    unfold ldVal; rw [hva]
    simpa using rdv8_of_reads hInv (by have := hok.pgLo; bv_omega) hok.headR
  have ⟨hpc, hI'⟩ : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 (31 + 1) t :=
    hM_ld I hI hCL hS4 hP hClean hDraws e hok s0 s t 31 hInv hR
      (havN 31 (by decide) (by decide) (by decide) (by decide)) hcyc
      Forms.LoadStore.LdrImmU.data rfl (by decide +kernel) _ _ ks hc FreeObj.x22
      (FreeObj.enc_22.trans (words_eq_freeObj 13 (by decide)).symm)
      64 64 false 0#5 8#5 24#64 FreeObj.prog_22 (by decide)
      (ldVal 8 0#5 24#64)
      (fun _ h => h.1) (fun _ h => h.2)
      (by rw [hrd]; simp only [show (8#5).toNat = 8 from rfl]; exact gAt_step e 31 (fun v => v.setIfInBounds 8 e.head) (fun _ => rfl))
      rfl (fun _ => viewAt_noop e 31 _ (fun _ => rfl)) conds_off
  exact ⟨hpc, inv_cast (by decide) hI'⟩

theorem hM_32 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 32 s)
    (hR : Ready I hI (real := real) invF words Site 32 (seeReset s))
    (hcyc : UserCycle real invF s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 33 t := by
  obtain ⟨ks, hc⟩ := cases_ldr
  have hva : KitStore.storeVAB 0#5 16#64 (seeReset s).regs = e.pg + 16#64 := by
    simp only [KitStore.storeVAB]
    change s.regs.gpr[0] + 16#64 = e.pg + 16#64
    rw [hInv.gpr, gAt_0_26_39 e 32 (by decide) (by decide)]
  have hrd : (rdv 4 (seeReset s) (KitStore.storeVAB 0#5 16#64 (seeReset s).regs)).setWidth 64 =
      e.used.setWidth 64 := by
    rw [hva, rdv4_of_reads hInv (by have := hok.pgLo; bv_omega) hok.usedR]
  have ⟨hpc, hI'⟩ : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 (32 + 1) t :=
    hM_ld I hI hCL hS4 hP hClean hDraws e hok s0 s t 32 hInv hR
      (havN 32 (by decide) (by decide) (by decide) (by decide)) hcyc
      Forms.LoadStore.LdrImmU.data rfl (by decide +kernel) _ _ ks hc FreeObj.x23
      (FreeObj.enc_23.trans (words_eq_freeObj 14 (by decide)).symm)
      32 32 false 0#5 9#5 16#64 FreeObj.prog_23 (by decide)
      (fun u => (rdv 4 u (KitStore.storeVAB 0#5 16#64 u.regs)).setWidth 64)
      (fun _ h => h.1) (fun _ h => h.2)
      (by rw [hrd]; simp only [show (9#5).toNat = 9 from rfl]; exact gAt_step e 32 (fun v => v.setIfInBounds 9 (e.used.setWidth 64)) (fun _ => rfl))
      rfl (fun _ => viewAt_noop e 32 _ (fun _ => rfl)) conds_off
  exact ⟨hpc, inv_cast (by decide) hI'⟩

theorem hM_33 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 33 s)
    (hR : Ready I hI (real := real) invF words Site 33 (seeReset s))
    (hcyc : UserCycle real invF s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 34 t := by
  obtain ⟨ks, hc⟩ := cases_str
  have hva : KitStore.storeVAB 0#5 24#64 s.regs = e.pg + 24#64 := by
    simp only [KitStore.storeVAB]
    change s.regs.gpr[0] + 24#64 = e.pg + 24#64
    rw [hInv.gpr, gAt_0_26_39 e 33 (by decide) (by decide)]
  have h1 : s.regs.gpr[1]'(by decide) = e.a :=
    (congrArg (fun v : Vector (BitVec 64) 31 => v[1]'(by decide)) hInv.gpr).trans
      (gAt_1_23_40 e 33 (by decide) (by decide))
  have ⟨hpc, hI'⟩ : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 (33 + 1) t :=
    hM_st I hI hCL hS4 hP hClean hDraws e hok s0 s t 33 hInv hR
      (havN 33 (by decide) (by decide) (by decide) (by decide)) hcyc
      Forms.LoadStore.StrImmU.data rfl (by decide +kernel) _ _ ks hc FreeObj.x24
      (FreeObj.enc_24.trans (words_eq_freeObj 15 (by decide)).symm)
      64 0#5 1#5 24#64 FreeObj.prog_24 (fun _ h => h)
      (e.pg + 24#64) (le e.a) hva
      (by rw [show IsaWitness.Forms.Impl.LdstKit.dbytes 64 = 8 from rfl]; simp [Ent.stores])
      (fun j hj => storeData64_byte s.regs 1#5 (by decide) e.a h1 j hj)
      (gAt_noop e 33 (fun _ => rfl)) rfl
      (fun q => viewAt_step e 33 q _ (fun _ => rfl))
      (fun _ => conds_off)
  exact ⟨hpc, inv_cast (by decide) hI'⟩

theorem hM_34 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 34 s)
    (hR : Ready I hI (real := real) invF words Site 34 (seeReset s))
    (hcyc : UserCycle real invF s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 35 t := by
  obtain ⟨ks, hc⟩ := cases_str
  have hva : KitStore.storeVAB 1#5 0#64 s.regs = e.a := by
    simp only [KitStore.storeVAB, BitVec.add_zero]
    change s.regs.gpr[1] = e.a
    rw [hInv.gpr]; exact gAt_1_23_40 e 34 (by decide) (by decide)
  have h8 : s.regs.gpr[8]'(by decide) = e.head :=
    (congrArg (fun v : Vector (BitVec 64) 31 => v[8]'(by decide)) hInv.gpr).trans (gAt_8_34 e)
  have ⟨hpc, hI'⟩ : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 (34 + 1) t :=
    hM_st I hI hCL hS4 hP hClean hDraws e hok s0 s t 34 hInv hR
      (havN 34 (by decide) (by decide) (by decide) (by decide)) hcyc
      Forms.LoadStore.StrImmU.data rfl (by decide +kernel) _ _ ks hc FreeObj.x25
      (FreeObj.enc_25.trans (words_eq_freeObj 16 (by decide)).symm)
      64 1#5 8#5 0#64 FreeObj.prog_25 (fun _ h => h)
      e.a (le e.head) hva
      (by rw [show IsaWitness.Forms.Impl.LdstKit.dbytes 64 = 8 from rfl]; simp [Ent.stores])
      (fun j hj => storeData64_byte s.regs 8#5 (by decide) e.head h8 j hj)
      (gAt_noop e 34 (fun _ => rfl)) rfl
      (fun q => viewAt_step e 34 q _ (fun _ => rfl))
      (fun _ => conds_off)
  exact ⟨hpc, inv_cast (by decide) hI'⟩

theorem hM_35 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 35 s)
    (hR : Ready I hI (real := real) invF words Site 35 (seeReset s))
    (hcyc : UserCycle real invF s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 36 t := by
  have hreg := DecRef.subsW8Step I hI invF words Site hCL hS4 hP hClean hDraws 35
    (DecRef.encode_subsW8.symm.trans (by decide +kernel)) (fun _ h => h) s t hR hcyc
  have hkeep := subsW8Keep I hI invF words Site hCL hS4 hP hClean hDraws 35 (by decide +kernel)
    (fun _ h => h) s t hR hcyc
  have h9 : (projRegs s).gpr ⟨9, by decide⟩ = e.used.setWidth 64 :=
    (congrArg (fun v : Vector (BitVec 64) 31 => v[9]'(by decide)) hInv.gpr).trans (gAt_9_35 e)
  have ⟨hval, hne⟩ := subsW8_val_and_z (projRegs s) hok.used2 h9
  have hcond : Conds (35 + 1) t :=
    { eq7 := fun h => by omega
      hi13 := fun h => by omega
      ne30 := fun h => by omega
      eq36 := fun _ => by
        have hz : t.regs.PSTATE.Z = 0#1 := by
          obtain ⟨-, -, ⟨-, hZ, -, -⟩, -⟩ := hreg
          simpa [hne] using hZ
        simp [Forms.Conditional.holds, hz]
      eq37 := fun h => by omega }
  have hI' : Inv e s0 (35 + 1) t :=
    hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 35 hInv hR
      (havN 35 (by decide) (by decide) (by decide) (by decide)) hcyc hreg hkeep
      (by rw [hval, hInv.gpr]; exact gAt_step e 35 _ (fun _ => rfl))
      rfl (fun _ => viewAt_noop e 35 _ (fun _ => rfl)) hcond
  exact ⟨hreg.1, inv_cast (by decide) hI'⟩

theorem hM_36 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 36 s)
    (hR : Ready I hI (real := real) invF words Site 36 (seeReset s))
    (hcyc : UserCycle real invF s t) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 37 t := by
  obtain ⟨ks, hc⟩ := cases_str
  have hva : KitStore.storeVAB 0#5 16#64 s.regs = e.pg + 16#64 := by
    simp only [KitStore.storeVAB]
    change s.regs.gpr[0] + 16#64 = e.pg + 16#64
    rw [hInv.gpr, gAt_0_26_39 e 36 (by decide) (by decide)]
  have h8 : s.regs.gpr[8]'(by decide) = (e.used - 1#32).setWidth 64 :=
    (congrArg (fun v : Vector (BitVec 64) 31 => v[8]'(by decide)) hInv.gpr).trans (gAt_8_36 e)
  have ⟨hpc, hI'⟩ : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 (36 + 1) t :=
    hM_st I hI hCL hS4 hP hClean hDraws e hok s0 s t 36 hInv hR
      (havN 36 (by decide) (by decide) (by decide) (by decide)) hcyc
      Forms.LoadStore.StrImmU.data rfl (by decide +kernel) _ _ ks hc FreeObj.x27
      (FreeObj.enc_27.trans (words_eq_freeObj 18 (by decide)).symm)
      32 0#5 8#5 16#64 FreeObj.prog_27 (fun _ h => h)
      (e.pg + 16#64) (le (e.used - 1#32)) hva
      (by rw [show IsaWitness.Forms.Impl.LdstKit.dbytes 32 = 4 from rfl]; simp [Ent.stores])
      (fun j hj => storeData32_byte s.regs 8#5 (by decide) (e.used - 1#32) h8 j hj)
      (gAt_noop e 36 (fun _ => rfl)) rfl
      (fun q => viewAt_step e 36 q _ (fun _ => rfl))
      (fun hk =>
        { eq7 := fun h => by omega
          hi13 := fun h => by omega
          ne30 := fun h => by omega
          eq36 := fun h => by omega
          eq37 := fun _ => by
            have hz : t.regs.PSTATE.Z = s.regs.PSTATE.Z := hk.2.2.2.1
            have h0 := hInv.conds.eq36 rfl
            simpa [Forms.Conditional.holds, hz] using h0 })
  exact ⟨hpc, inv_cast (by decide) hI'⟩

theorem hM_37 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 37 s)
    (hR : Ready I hI (real := real) invF words Site 37 (seeReset s))
    (hcyc : UserCycle real invF s t)
    (hpcS : s.regs._PC = e.pcAt 37) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 38 t := by
  have hlow : (Forms.Branch.Compare.target (bcondFieldsOf (words 37)).imm19 s.regs).toNat < 2 ^ 55 := by
    have hse : Forms.Branch.Compare.target (bcondFieldsOf (words 37)).imm19 s.regs =
        s.regs._PC + BitVec.ofNat 64 (4 * 6) := by
      unfold Forms.Branch.Compare.target; congr 1
    rw [hse, hpcS, pcAt_mf e 37 (by decide) (by decide)]
    have heq : e.b + mfEntry + BitVec.ofNat 64 (4 * (idx 37 - 100)) + BitVec.ofNat 64 (4 * 6) =
        e.b + mfEntry + BitVec.ofNat 64 (4 * 25) := by simp only [idx]; bv_omega
    rw [heq]; exact mfPc_lt55 hok 25 (by decide)
  have ⟨hpc, hI'⟩ := hM_bcond I hI hCL hS4 hP hClean hDraws e hok s0 s t 37 hInv
    (bcondFieldsOf (words 37)) (by decide +kernel) (by decide +kernel) (fun _ h => h) hlow hR
    (havN 37 (by decide) (by decide) (by decide) (by decide)) hcyc
    (gAt_noop e 37 (fun _ => rfl)) rfl (fun _ => viewAt_noop e 37 _ (fun _ => rfl)) conds_off
  refine ⟨?_, inv_cast (by decide) hI'⟩
  have hcond : (bcondFieldsOf (words 37)).cond = 0#4 := by decide +kernel
  rw [hpc, hcond, hInv.conds.eq37 rfl]; rfl

theorem hM_38 (e : Ent) (hok : e.Ok) (s0 s t : State) (hInv : Inv e s0 38 s)
    (hR : Ready I hI (real := real) invF words Site 38 (seeReset s))
    (hcyc : UserCycle real invF s t) :
    t.regs._PC = e.pcAt 39 ∧ Inv e s0 39 t := by
  have ⟨hpc, hI'⟩ := hM_ret I hI hCL hS4 hP hClean hDraws e hok s0 s t 38 (by decide +kernel)
    (by decide +kernel) (fun _ h => h)
    (gAt_noop e 38 (fun _ => rfl)) rfl (fun _ => viewAt_noop e 38 _ (fun _ => rfl))
    hInv hR hav_38 hcyc conds_off
  refine ⟨?_, inv_cast (by decide) hI'⟩
  have h30 : s.regs.gpr[30]'(by decide) = e.b + decEntry + BitVec.ofNat 64 (4 * 67) :=
    (congrArg (fun v : Vector (BitVec 64) 31 => v[30]'(by decide)) hInv.gpr).trans
      (gAt_30_18_38 e 38 (by decide) (by decide))
  rw [hpc, h30, pcAt_dec e 39 (by decide) (by decide)]
  simp only [idx]

end StepsMf

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2
