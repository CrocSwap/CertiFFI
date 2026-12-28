/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Values
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.BlockGlue
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.CallChains
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtEcmultBlocks

/-!
# Binary→Math Functional Proof: `ct_ecmult` (102 words)

Proves that the compiled AArch64 code of `ct_ecmult` (`CtEcmultBlocks.block0..block20`,
4 unrolled 64-bit constant-time loops over the 4 64-bit limbs of `k`, 12 linked `bl` sites:
4× `ct_gej_double`, 4× `ct_gej_add_ge`, 4× `ct_gej_cmov`, 96-byte struct copy to `rPtr`,
and `ret` at index 101) computes `out.toJacPt.toAff = embed (smul M k.val point)`
(via `ecmult_4limb_sound`), preserves `GejCanonical`, all callee-saved registers, and
all untagged memory outside `rPtr` (96B) and `256 + ecmultCalleeStack` stack scratch.

Uses pure structural recursion on remaining iterations `rem : Nat` (no well-founded recursion).
Standard 3 axioms only.
-/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.EC
open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
open IsaWitness.Release.Export.KitMem (Untagged)

open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk
open CertiFFI.Card.Walk.Region
open CertiFFI.Card.Walk.OpStep
open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
open CertiFFI.Math.Limbs4
open CertiFFI.Math.WeierstrassJac
open CertiFFI.Programs.Signer.Function.CTKernel.FE
open CertiFFI.Programs.Signer.Function.CTKernel.EC.Secp256k1Table
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtEcmult
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtEcmultBlocks
open KitMem S3Rebuild S3RebuildCfg SvebM1b CycleKeepsUser

set_option autoImplicit false
set_option maxHeartbeats 1500000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore IsaWitness.Release.Export.SveV1Closed.step_StepFacts

/-! ## Callee Contract, Linked Sites, & 256-Byte Frame Precondition -/

/-- All 12 linked `bl` call sites of `ct_ecmult` (3 per limb × 4 limbs). -/
structure EcmultSites (E : Env) (base gejDoublePC gejAddGePC gejCmovPC : BitVec 64) where
  bl20 : BlSite E (pcAt base 20) gejDoublePC
  bl25 : BlSite E (pcAt base 25) gejAddGePC
  bl29 : BlSite E (pcAt base 29) gejCmovPC
  bl37 : BlSite E (pcAt base 37) gejDoublePC
  bl42 : BlSite E (pcAt base 42) gejAddGePC
  bl46 : BlSite E (pcAt base 46) gejCmovPC
  bl54 : BlSite E (pcAt base 54) gejDoublePC
  bl59 : BlSite E (pcAt base 59) gejAddGePC
  bl63 : BlSite E (pcAt base 63) gejCmovPC
  bl71 : BlSite E (pcAt base 71) gejDoublePC
  bl76 : BlSite E (pcAt base 76) gejAddGePC
  bl80 : BlSite E (pcAt base 80) gejCmovPC

/-- Maximum callee stack scratch depth used by `ct_ecmult`. -/
def ecmultCalleeStack (dblStack addGeStack cmovStack : Nat) : Nat :=
  Nat.max dblStack (Nat.max addGeStack cmovStack)

/-- Entry precondition for `ct_ecmult(rPtr, pPtr, kPtr)`. -/
structure EcmultPre (E : Env) (base : BitVec 64)
    (dblStack addGeStack cmovStack : Nat)
    (dblPre : BitVec 64 → BitVec 64 → State → Prop)
    (addGePre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop)
    (cmovPre : BitVec 64 → BitVec 64 → State → Prop)
    (rPtr pPtr kPtr : BitVec 64) (s₀ : State) : Prop where
  spAl256 : (s₀.regs.SP_EL0 - 256#64 != ArmFull.Functions.Align_bits (s₀.regs.SP_EL0 - 256#64) 16) = false
  spGe256 : 256 ≤ s₀.regs.SP_EL0.toNat
  spLow   : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55
  wrFrame : ∀ off ∈ ([96, 112, 128, 144, 160, 176, 192, 208, 224, 240] : List Nat),
    WriteNormalOK E s₀ (s₀.regs.SP_EL0 - 256#64 + BitVec.ofNat 64 off) 16 ∧
    Mem.Store.isAligned (s₀.regs.SP_EL0 - 256#64 + BitVec.ofNat 64 off) 8 = true
  rLow : rPtr.toNat + 96 ≤ 2 ^ 55
  pLow : pPtr.toNat + 72 ≤ 2 ^ 55
  kLow : kPtr.toNat + 32 ≤ 2 ^ 55
  frameNormal : ∀ j < 256, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀) (s₀.regs.SP_EL0 - 256#64 + BitVec.ofNat 64 j)
  kNormal : ∀ j < 32, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀) (kPtr + BitVec.ofNat 64 j)
  kAl  : ∀ off ∈ ([0, 8, 16, 24] : List Nat), Mem.Store.isAligned (kPtr + BitVec.ofNat 64 off) 8 = true
  rWr  : ∀ off ∈ ([0, 16, 32, 48, 64, 80] : List Nat),
    WriteNormalOK E s₀ (rPtr + BitVec.ofNat 64 off) 16 ∧
    Mem.Store.isAligned (rPtr + BitVec.ofNat 64 off) 8 = true
  rDisjFrame : DisjointRange rPtr 96 (s₀.regs.SP_EL0 - 256#64) 256
  pDisjFrame : DisjointRange pPtr 72 (s₀.regs.SP_EL0 - 256#64) 256
  kDisjFrame : DisjointRange kPtr 32 (s₀.regs.SP_EL0 - 256#64) 256
  pDisjScratch : DisjointRange pPtr 72
    (s₀.regs.SP_EL0 - 256#64 - BitVec.ofNat 64 (ecmultCalleeStack dblStack addGeStack cmovStack))
    (ecmultCalleeStack dblStack addGeStack cmovStack)
  kDisjScratch : DisjointRange kPtr 32
    (s₀.regs.SP_EL0 - 256#64 - BitVec.ofNat 64 (ecmultCalleeStack dblStack addGeStack cmovStack))
    (ecmultCalleeStack dblStack addGeStack cmovStack)
  frameDisjScratch : DisjointRange (s₀.regs.SP_EL0 - 256#64) 256
    (s₀.regs.SP_EL0 - 256#64 - BitVec.ofNat 64 (ecmultCalleeStack dblStack addGeStack cmovStack))
    (ecmultCalleeStack dblStack addGeStack cmovStack)
  brLow32 : (Table.destination (pcAt base 32) (⟨524274, 1⟩ : Branch.BCond.Fields).imm19).toNat < 2 ^ 55
  brLow49 : (Table.destination (pcAt base 49) (⟨524274, 1⟩ : Branch.BCond.Fields).imm19).toNat < 2 ^ 55
  brLow66 : (Table.destination (pcAt base 66) (⟨524274, 1⟩ : Branch.BCond.Fields).imm19).toNat < 2 ^ 55
  brLow83 : (Table.destination (pcAt base 83) (⟨524274, 1⟩ : Branch.BCond.Fields).imm19).toNat < 2 ^ 55
  calleePre : ∀ s, Walks (seeReset s₀) (seeReset s) → (∃ w, E.code (gprAt s 30) w) → s.regs.SP_EL0 = s₀.regs.SP_EL0 - 256#64 →
    dblPre (s₀.regs.SP_EL0 - 160#64) (s₀.regs.SP_EL0 - 160#64) s ∧
    addGePre (s₀.regs.SP_EL0 - 256#64) (s₀.regs.SP_EL0 - 160#64) pPtr s ∧
    cmovPre (s₀.regs.SP_EL0 - 160#64) (s₀.regs.SP_EL0 - 256#64) s
  retMapped : ∃ retW, E.code (gprAt s₀ 30) retW
  stackSplit : ∀ va, InRange (s₀.regs.SP_EL0 - 256#64) 256 va →
    InStackScratch s₀.regs.SP_EL0 (256 + ecmultCalleeStack dblStack addGeStack cmovStack) va
  scratchSplit : ∀ d ≤ ecmultCalleeStack dblStack addGeStack cmovStack, ∀ va,
    InStackScratch (s₀.regs.SP_EL0 - 256#64) d va →
    InStackScratch s₀.regs.SP_EL0 (256 + ecmultCalleeStack dblStack addGeStack cmovStack) va

/-! ## Top-Level BitVec, Frame, & Instruction Helpers (Zero Inline `bv_omega`!) -/

private theorem ecm_pcAt_step (base : BitVec 64) (i : Nat) :
    pcAt base i + 4#64 = pcAt base (i + 1) := by
  unfold pcAt; rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

private theorem ecm_sp_sub256 (sp0 : BitVec 64) : sp0 - BitVec.ofNat 64 (256 : BitVec 12).toNat = sp0 - 256#64 := by bv_omega
private theorem ecm_sp_add256 (sp0 : BitVec 64) : sp0 - 256#64 + BitVec.ofNat 64 (256 : BitVec 12).toNat = sp0 := by bv_omega
private theorem ecm_sp_add0   (sp0 : BitVec 64) : sp0 - 256#64 + BitVec.ofNat 64 (0 : BitVec 12).toNat = sp0 - 256#64 := by bv_omega
private theorem ecm_sp_add96  (sp0 : BitVec 64) : sp0 - 256#64 + BitVec.ofNat 64 (96 : BitVec 12).toNat = sp0 - 160#64 := by bv_omega
private theorem ecm_acc_0  (sp0 : BitVec 64) : sp0 - 160#64 = sp0 - 256#64 + 96#64 := by bv_omega
private theorem ecm_acc_16 (sp0 : BitVec 64) : sp0 - 160#64 + 16#64 = sp0 - 256#64 + 112#64 := by bv_omega
private theorem ecm_acc_32 (sp0 : BitVec 64) : sp0 - 160#64 + 32#64 = sp0 - 256#64 + 128#64 := by bv_omega
private theorem ecm_acc_48 (sp0 : BitVec 64) : sp0 - 160#64 + 32#64 + 16#64 = sp0 - 256#64 + 144#64 := by bv_omega
private theorem ecm_acc_64 (sp0 : BitVec 64) : sp0 - 160#64 + 64#64 = sp0 - 256#64 + 160#64 := by bv_omega
private theorem ecm_acc_80 (sp0 : BitVec 64) : sp0 - 160#64 + 64#64 + 16#64 = sp0 - 256#64 + 176#64 := by bv_omega
private theorem ecm_r32_16 (r : BitVec 64) : r + 32#64 + 16#64 = r + 48#64 := by bv_omega
private theorem ecm_r64_16 (r : BitVec 64) : r + 64#64 + 16#64 = r + 80#64 := by bv_omega
private theorem ecm_sub_add (sp : BitVec 64) (d : Nat) :
    sp - BitVec.ofNat 64 (256 + d) = sp - 256#64 - BitVec.ofNat 64 d := by
  rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 d = x; bv_omega
private theorem ecm_sub_add_cancel (sp : BitVec 64) (d : Nat) :
    sp - BitVec.ofNat 64 (256 + d) + BitVec.ofNat 64 d = sp - 256#64 := by
  rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 d = x; bv_omega

private theorem ecm_tmp_low {sp0 : BitVec 64} (hGe : 256 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55) :
    (sp0 - 256#64).toNat + 96 ≤ 2 ^ 55 := by rw [sp_sub_toNat hGe]; omega

private theorem ecm_acc_low {sp0 : BitVec 64} (hGe : 256 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55) :
    (sp0 - 160#64).toNat + 96 ≤ 2 ^ 55 := by rw [sp_sub_toNat (by omega)]; omega

private theorem ecm_save_low {sp0 : BitVec 64} (hGe : 256 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55) :
    (sp0 - 64#64).toNat + 64 ≤ 2 ^ 55 := by rw [sp_sub_toNat (by omega)]; omega

private theorem ecm_tmp_inFrame (sp0 : BitVec 64) {q : BitVec 64} (hq : InRange (sp0 - 256#64) 96 q) :
    InRange (sp0 - 256#64) 256 q :=
  inRange_sub (off := 0) (len := 96) (total := 256) (by omega) (by simpa using hq)

private theorem ecm_acc_inFrame (sp0 : BitVec 64) {q : BitVec 64} (hq : InRange (sp0 - 160#64) 96 q) :
    InRange (sp0 - 256#64) 256 q := by
  obtain ⟨j, hj, rfl⟩ := hq
  exact ⟨96 + j, by omega, by rw [BitVec.ofNat_add, ← BitVec.add_assoc, show sp0 - 256#64 + 96#64 = sp0 - 160#64 by bv_omega]⟩

private theorem ecm_save_inFrame (sp0 : BitVec 64) {q : BitVec 64} (hq : InRange (sp0 - 64#64) 64 q) :
    InRange (sp0 - 256#64) 256 q := by
  obtain ⟨j, hj, rfl⟩ := hq
  exact ⟨192 + j, by omega, by rw [BitVec.ofNat_add, ← BitVec.add_assoc, show sp0 - 256#64 + 192#64 = sp0 - 64#64 by bv_omega]⟩

private theorem ecm_disj_tmp_acc {sp0 : BitVec 64} (hGe : 256 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55) :
    DisjointRange (sp0 - 256#64) 96 (sp0 - 160#64) 96 := by
  have hFrLow : (sp0 - 256#64).toNat + 256 ≤ 2 ^ 55 := by rw [sp_sub_toNat hGe]; omega
  intro q h1 h2
  exact range_sub_disj hFrLow (off1 := 0) (len1 := 96) (off2 := 96) (len2 := 96) (by omega) (by omega) (by omega) q
    (by simpa using h1)
    (by rwa [show sp0 - 256#64 + BitVec.ofNat 64 96 = sp0 - 160#64 by bv_omega])

private theorem ecm_disj_tmp_save {sp0 : BitVec 64} (hGe : 256 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55) :
    DisjointRange (sp0 - 256#64) 96 (sp0 - 64#64) 64 := by
  have hFrLow : (sp0 - 256#64).toNat + 256 ≤ 2 ^ 55 := by rw [sp_sub_toNat hGe]; omega
  intro q h1 h2
  exact range_sub_disj hFrLow (off1 := 0) (len1 := 96) (off2 := 192) (len2 := 64) (by omega) (by omega) (by omega) q
    (by simpa using h1)
    (by rwa [show sp0 - 256#64 + BitVec.ofNat 64 192 = sp0 - 64#64 by bv_omega])

private theorem ecm_disj_acc_save {sp0 : BitVec 64} (hGe : 256 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55) :
    DisjointRange (sp0 - 160#64) 96 (sp0 - 64#64) 64 := by
  have hFrLow : (sp0 - 256#64).toNat + 256 ≤ 2 ^ 55 := by rw [sp_sub_toNat hGe]; omega
  intro q h1 h2
  exact range_sub_disj hFrLow (off1 := 96) (len1 := 96) (off2 := 192) (len2 := 64) (by omega) (by omega) (by omega) q
    (by rwa [show sp0 - 256#64 + BitVec.ofNat 64 96 = sp0 - 160#64 by bv_omega])
    (by rwa [show sp0 - 256#64 + BitVec.ofNat 64 192 = sp0 - 64#64 by bv_omega])

private theorem ecm_ptr_notStack {E : Env} {base rPtr pPtr kPtr p : BitVec 64} {len : Nat}
    {dblStack addGeStack cmovStack : Nat}
    {dblPre : BitVec 64 → BitVec 64 → State → Prop}
    {addGePre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop}
    {cmovPre : BitVec 64 → BitVec 64 → State → Prop}
    {s₀ : State} (_hPre : EcmultPre E base dblStack addGeStack cmovStack dblPre addGePre cmovPre rPtr pPtr kPtr s₀)
    (hDF : DisjointRange p len (s₀.regs.SP_EL0 - 256#64) 256)
    (hDS : DisjointRange p len
      (s₀.regs.SP_EL0 - 256#64 - BitVec.ofNat 64 (ecmultCalleeStack dblStack addGeStack cmovStack))
      (ecmultCalleeStack dblStack addGeStack cmovStack))
    {q : BitVec 64} (hq : InRange p len q) :
    ¬ InStackScratch s₀.regs.SP_EL0 (256 + ecmultCalleeStack dblStack addGeStack cmovStack) q := by
  intro ⟨j, hj, hqj⟩
  let d := ecmultCalleeStack dblStack addGeStack cmovStack
  by_cases hlt : j < d
  · exact hDS q hq ⟨j, hlt, by rw [hqj, ecm_sub_add]⟩
  · refine hDF q hq ⟨j - d, by omega, ?_⟩
    rw [hqj]
    have h1 : BitVec.ofNat 64 j = BitVec.ofNat 64 d + BitVec.ofNat 64 (j - d) := by
      rw [← BitVec.ofNat_add, Nat.add_sub_cancel' (by omega)]
    rw [h1, ← BitVec.add_assoc, ecm_sub_add_cancel]

private theorem ecm_gejMemAt_of_memAgree {s t : State} {ptr : BitVec 64} {v : GejVal}
    {P : BitVec 64 → Prop} (hg : GejMemAt s ptr v) (hag : MemAgreeOn P s t)
    (hin : ∀ va, InRange ptr 96 va → P va) : GejMemAt t ptr v :=
  ⟨feMemAt_of_memAgree_all hg.1 hag (fun _ h => hin _ (inRange_sub (off := 0) (len := 32) (total := 96) (by omega) (by simpa using h))),
   feMemAt_of_memAgree_all hg.2.1 hag (fun _ h => hin _ (inRange_sub (off := 32) (len := 32) (total := 96) (by omega) h)),
   feMemAt_of_memAgree_all hg.2.2 hag (fun _ h => hin _ (inRange_sub (off := 64) (len := 32) (total := 96) (by omega) h))⟩

private theorem ecm_geMemAt_of_memAgree {s t : State} {ptr : BitVec 64} {v : GeVal}
    {P : BitVec 64 → Prop} (hg : GeMemAt s ptr v) (hag : MemAgreeOn P s t)
    (hin : ∀ va, InRange ptr 72 va → P va) : GeMemAt t ptr v :=
  ⟨feMemAt_of_memAgree_all hg.1 hag (fun _ h => hin _ (inRange_sub (off := 0) (len := 32) (total := 72) (by omega) (by simpa using h))),
   feMemAt_of_memAgree_all hg.2.1 hag (fun _ h => hin _ (inRange_sub (off := 32) (len := 32) (total := 72) (by omega) h)),
   fun j hj => by rw [hag _ (hin _ ⟨64 + j, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩)]; exact hg.2.2 j hj⟩

/-! ## Instruction Value Lemmas (`movz`, `lsrv`, `and #1`, `cmn #1`) -/

private theorem stackOK_sp {sp : BitVec 64}
    (h : (sp != ArmFull.Functions.Align_bits sp 16) = false) : stackOK sp 31#5 :=
  fun _ => h

private theorem storeData_64_xzr (g : Vector (BitVec 64) 31) :
    IsaWitness.Forms.Impl.LdstKit.storeData 64 31#5 (IsaWitness.Release.Export.KitL1.onGpr g) = 0#64 := by
  unfold IsaWitness.Forms.Impl.LdstKit.storeData IsaWitness.Release.Export.KitL1.onGpr Sail.BitVec.castWidth; simp

private theorem gejCanonical_cmov {a b : GejVal} {flag : BitVec 64}
    (ha : GejCanonical a) (hb : GejCanonical b) :
    GejCanonical (gejCmovVal a b flag) := by
  unfold gejCmovVal; split <;> assumption

private theorem ecm_movz_1 (rd : BitVec 5) (g : Vector (BitVec 64) 31) :
    IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨0, 0, 1, rd⟩ : MoveWide.Fields) g = 1#64 := by
  unfold IsaWitness.Release.Export.KitL1.moveWideG MoveWide.moveResult
  simp only [show ((0 : BitVec 1) = 1#1) ↔ False by decide, show (ArmFull.MoveWideOp.MoveWideOp_Z == ArmFull.MoveWideOp.MoveWideOp_N) = true ↔ False by decide, show (ArmFull.MoveWideOp.MoveWideOp_Z == ArmFull.MoveWideOp.MoveWideOp_K) = true ↔ False by decide, ↓reduceIte]; decide

private theorem ecm_movz_63 (rd : BitVec 5) (g : Vector (BitVec 64) 31) :
    IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨0, 0, 63, rd⟩ : MoveWide.Fields) g = BitVec.ofNat 64 63 := by
  unfold IsaWitness.Release.Export.KitL1.moveWideG MoveWide.moveResult
  simp only [show ((0 : BitVec 1) = 1#1) ↔ False by decide, show (ArmFull.MoveWideOp.MoveWideOp_Z == ArmFull.MoveWideOp.MoveWideOp_N) = true ↔ False by decide, show (ArmFull.MoveWideOp.MoveWideOp_Z == ArmFull.MoveWideOp.MoveWideOp_K) = true ↔ False by decide, ↓reduceIte]; decide

private theorem ecm_lsrv_val (rm rn rd : BitVec 5) (hrm : rm.toNat < 31) (hrn : rn.toNat < 31)
    (g : Vector (BitVec 64) 31) :
    VariableShift.result .ShiftType_LSR (VariableShift.Lsrv.operands (⟨1, rm, rn, rd⟩)) (IsaWitness.Release.Export.KitL1.onGpr g) =
    g[rn.toNat] >>> (g[rm.toNat].toNat % 64) := by
  unfold VariableShift.result VariableShift.Lsrv.operands VariableShift.shift
  have hw : ((1 : BitVec 1) == 1#1) = true := by decide
  simp only [hw, ↓reduceIte]
  have h1 : AddSubShift.rd64 rn (IsaWitness.Release.Export.KitL1.onGpr g) = g[rn.toNat] := by
    unfold AddSubShift.rd64 IsaWitness.Release.Export.KitL1.onGpr; simp [hrn, Nat.ne_of_lt hrn]
  have h2 : AddSubShift.rd64 rm (IsaWitness.Release.Export.KitL1.onGpr g) = g[rm.toNat] := by
    unfold AddSubShift.rd64 IsaWitness.Release.Export.KitL1.onGpr; simp [hrm, Nat.ne_of_lt hrm]
  rw [h1, h2]; generalize g[rm.toNat].toNat % 64 = sh
  cases sh with
  | zero => change g[rn.toNat] <<< (0 : Nat) = g[rn.toNat] >>> (0 : Nat); simp
  | succ k => rfl

private theorem ecm_and1_val_24 (g : Vector (BitVec 64) 31) :
    Sail.BitVec.zeroExtend
      (IsaWitness.Release.Export.KitL1.logicalImmG .LogicalOp_AND 24#5
        ((LogicalImm.masks (⟨1, 1, 0, 0, 24, 2⟩ : MaskImmediate.Fields)).get (by decide +kernel)).1 g) 64 =
    g[24] &&& 1#64 := by
  have hgen : ∀ (w : Nat) (hw : w = 64) (m : BitVec w), m.toNat = 1 →
      Sail.BitVec.zeroExtend (IsaWitness.Release.Export.KitL1.logicalImmG .LogicalOp_AND 24#5 m g) 64 = g[24] &&& 1#64 := by
    intro w hw m hm; subst hw
    have hm1 : m = 1#64 := BitVec.eq_of_toNat_eq hm
    rw [hm1]; unfold IsaWitness.Release.Export.KitL1.logicalImmG Sail.BitVec.zeroExtend IsaWitness.Release.Export.KitL1.logicalOperandG
    simp only [BitVec.setWidth_eq]; rfl
  exact hgen _ (by decide) _ (by decide +kernel)

private theorem ecm_and1_val_23 (g : Vector (BitVec 64) 31) :
    Sail.BitVec.zeroExtend
      (IsaWitness.Release.Export.KitL1.logicalImmG .LogicalOp_AND 23#5
        ((LogicalImm.masks (⟨1, 1, 0, 0, 23, 2⟩ : MaskImmediate.Fields)).get (by decide +kernel)).1 g) 64 =
    g[23] &&& 1#64 := by
  have hgen : ∀ (w : Nat) (hw : w = 64) (m : BitVec w), m.toNat = 1 →
      Sail.BitVec.zeroExtend (IsaWitness.Release.Export.KitL1.logicalImmG .LogicalOp_AND 23#5 m g) 64 = g[23] &&& 1#64 := by
    intro w hw m hm; subst hw
    have hm1 : m = 1#64 := BitVec.eq_of_toNat_eq hm
    rw [hm1]; unfold IsaWitness.Release.Export.KitL1.logicalImmG Sail.BitVec.zeroExtend IsaWitness.Release.Export.KitL1.logicalOperandG
    simp only [BitVec.setWidth_eq]; rfl
  exact hgen _ (by decide) _ (by decide +kernel)

private theorem ecm_bit_eq (limb : BitVec 64) (rem : Nat) (hrem : rem < 64) :
    ((limb >>> ((BitVec.ofNat 64 rem).toNat % 64)) &&& 1#64) =
    if limbBit limb (63 - rem) = 1 then 1#64 else 0#64 := by
  have hsh : (BitVec.ofNat 64 rem).toNat % 64 = rem := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hsh, limbBit_eq]
  have h63 : 63 - (63 - rem) = rem := by omega
  rw [h63]
  have hval : ((limb >>> rem) &&& 1#64).toNat = (limb.toNat / 2 ^ rem) % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight]
    change (limb.toNat >>> rem) &&& 1 = (limb.toNat / 2 ^ rem) % 2
    rw [Nat.shiftRight_eq_div_pow, show 1 = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have hlt : (limb.toNat / 2 ^ rem) % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases h1 : (limb.toNat / 2 ^ rem) % 2 = 1
  · simp only [h1, ↓reduceIte]; exact BitVec.eq_of_toNat_eq (hval.trans h1)
  · have h0 : (limb.toNat / 2 ^ rem) % 2 = 0 := by omega
    simp only [h1, ↓reduceIte]; exact BitVec.eq_of_toNat_eq (hval.trans h0)

private theorem ecm_cmn1_ne_true_fin : ∀ rem : Fin 63,
    condHolds (⟨524274, 1⟩ : Branch.BCond.Fields).cond
      (ArmFull.Functions.AddWithCarry (BitVec.ofNat 64 rem.val) (AddSubImm.opnd2 false 1#64) (AddSubImm.cin false)).2 = true := by
  decide

private theorem ecm_cmn1_ne_true (pc sp : BitVec 64) (g : Vector (BitVec 64) 31)
    (r : BitVec 5) (hr : r.toNat < 31) (rem : Nat) (hrem : rem < 63)
    (hgr : g[r.toNat] = BitVec.ofNat 64 rem) :
    condHolds (⟨524274, 1⟩ : Branch.BCond.Fields).cond
      (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 31, r, 1, 0⟩ : AddSubImm.Fields) (snapRegs pc g sp 0#4)).2 = true := by
  have hfl : (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 31, r, 1, 0⟩ : AddSubImm.Fields) (snapRegs pc g sp 0#4)).2 =
      (ArmFull.Functions.AddWithCarry (BitVec.ofNat 64 rem) (AddSubImm.opnd2 false 1#64) (AddSubImm.cin false)).2 := by
    change (ArmFull.Functions.AddWithCarry (IsaWitness.Release.Export.KitL1.op64U r (snapRegs pc g sp 0#4))
      (AddSubImm.opnd2 false (AddSubImm.immOf 1#12 0#1)) (AddSubImm.cin false)).2 = _
    have hop : IsaWitness.Release.Export.KitL1.op64U r (snapRegs pc g sp 0#4) = BitVec.ofNat 64 rem := by
      simp only [IsaWitness.Release.Export.KitL1.op64U, snapRegs, hr, ↓reduceDIte]; exact hgr
    rw [hop]; congr 2
  rw [hfl]; exact ecm_cmn1_ne_true_fin ⟨rem, hrem⟩

private theorem ecm_cmn1_ne_false (pc sp : BitVec 64) (g : Vector (BitVec 64) 31)
    (r : BitVec 5) (hr : r.toNat < 31) (hgr : g[r.toNat] = 0#64 - 1#64) :
    condHolds (⟨524274, 1⟩ : Branch.BCond.Fields).cond
      (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 31, r, 1, 0⟩ : AddSubImm.Fields) (snapRegs pc g sp 0#4)).2 = false := by
  have hfl : (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 31, r, 1, 0⟩ : AddSubImm.Fields) (snapRegs pc g sp 0#4)).2 =
      (ArmFull.Functions.AddWithCarry (0#64 - 1#64) (AddSubImm.opnd2 false 1#64) (AddSubImm.cin false)).2 := by
    change (ArmFull.Functions.AddWithCarry (IsaWitness.Release.Export.KitL1.op64U r (snapRegs pc g sp 0#4))
      (AddSubImm.opnd2 false (AddSubImm.immOf 1#12 0#1)) (AddSubImm.cin false)).2 = _
    have hop : IsaWitness.Release.Export.KitL1.op64U r (snapRegs pc g sp 0#4) = 0#64 - 1#64 := by
      simp only [IsaWitness.Release.Export.KitL1.op64U, snapRegs, hr, ↓reduceDIte]; exact hgr
    rw [hop]; congr 2
  rw [hfl]; decide

private theorem ecm_sub1_step (rem : Nat) :
    BitVec.ofNat 64 (rem + 1) - BitVec.ofNat 64 (1 : BitVec 12).toNat = BitVec.ofNat 64 rem := by
  rw [BitVec.ofNat_add]; change BitVec.ofNat 64 rem + 1#64 - 1#64 = _; bv_omega

private theorem ecm_sub1_zero :
    BitVec.ofNat 64 0 - BitVec.ofNat 64 (1 : BitVec 12).toNat = 0#64 - 1#64 := by decide

/-! ## Compact Frame Invariant & Saved Registers -/

private def EcmultSaved (s : State) (sp0 x29 x30 x24 x23 x22 x21 x20 x19 : BitVec 64) : Prop :=
  (∀ j < 16, el0ReadByte? s (sp0 - 256#64 + 192#64 + BitVec.ofNat 64 j) = some ((IsaWitness.Release.Export.SvebM1b.pair16 x29 x30).extractLsb' (8 * j) 8)) ∧
  (∀ j < 16, el0ReadByte? s (sp0 - 256#64 + 208#64 + BitVec.ofNat 64 j) = some ((IsaWitness.Release.Export.SvebM1b.pair16 x24 x23).extractLsb' (8 * j) 8)) ∧
  (∀ j < 16, el0ReadByte? s (sp0 - 256#64 + 224#64 + BitVec.ofNat 64 j) = some ((IsaWitness.Release.Export.SvebM1b.pair16 x22 x21).extractLsb' (8 * j) 8)) ∧
  (∀ j < 16, el0ReadByte? s (sp0 - 256#64 + 240#64 + BitVec.ofNat 64 j) = some ((IsaWitness.Release.Export.SvebM1b.pair16 x20 x19).extractLsb' (8 * j) 8))

private theorem ecmSaved_of_memAgree {s₀ s t : State} {P : BitVec 64 → Prop}
    (hSv : EcmultSaved s s₀.regs.SP_EL0 (gprAt s₀ 29) (gprAt s₀ 30) (gprAt s₀ 24) (gprAt s₀ 23) (gprAt s₀ 22) (gprAt s₀ 21) (gprAt s₀ 20) (gprAt s₀ 19))
    (hAg : MemAgreeOn P s t)
    (hIn : ∀ va, InRange (s₀.regs.SP_EL0 - 64#64) 64 va → P va) :
    EcmultSaved t s₀.regs.SP_EL0 (gprAt s₀ 29) (gprAt s₀ 30) (gprAt s₀ 24) (gprAt s₀ 23) (gprAt s₀ 22) (gprAt s₀ 21) (gprAt s₀ 20) (gprAt s₀ 19) := by
  have h1 : ∀ off, off + 16 ≤ 64 → ∀ j < 16, P (s₀.regs.SP_EL0 - 256#64 + BitVec.ofNat 64 (192 + off) + BitVec.ofNat 64 j) := by
    intro off ho j hj
    refine hIn _ ⟨off + j, by omega, ?_⟩
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, show s₀.regs.SP_EL0 - 256#64 + 192#64 = s₀.regs.SP_EL0 - 64#64 by bv_omega,
        BitVec.add_assoc, BitVec.ofNat_add]
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [hAg _ (h1 0 (by omega) j hj)]; exact hSv.1 j hj
  · rw [hAg _ (h1 16 (by omega) j hj)]; exact hSv.2.1 j hj
  · rw [hAg _ (h1 32 (by omega) j hj)]; exact hSv.2.2.1 j hj
  · rw [hAg _ (h1 48 (by omega) j hj)]; exact hSv.2.2.2 j hj

private structure EcmFrame (s₀ : State) (rPtr pPtr : BitVec 64) (s : State) : Prop where
  walk  : Walks (seeReset s₀) (seeReset s)
  sp    : s.regs.SP_EL0 = s₀.regs.SP_EL0 - 256#64
  x19   : gprAt s 19 = rPtr
  x20   : gprAt s 20 = pPtr
  saved : EcmultSaved s s₀.regs.SP_EL0 (gprAt s₀ 29) (gprAt s₀ 30) (gprAt s₀ 24) (gprAt s₀ 23) (gprAt s₀ 22) (gprAt s₀ 21) (gprAt s₀ 20) (gprAt s₀ 19)
  csHi  : ∀ i, 25 ≤ i → i ≤ 28 → gprAt s i = gprAt s₀ i

private def ecmAccInit : GejVal :=
  { x := { d0 := 0#64, d1 := 0#64, d2 := 0#64, d3 := 0#64 }
    y := { d0 := 1#64, d1 := 0#64, d2 := 0#64, d3 := 0#64 }
    z := { d0 := 0#64, d1 := 0#64, d2 := 0#64, d3 := 0#64 } }

private theorem ecmAccInit_canonical : GejCanonical ecmAccInit := by
  refine ⟨?_, ?_, ?_⟩ <;> (unfold FeCanonical Math.PseudoMersenne256.Canonical feC ecmAccInit Limbs4.val; decide)

private theorem ecm_affAdd_self [FL : FieldLaw Fp] (P : AffPt Fp) :
    affAdd P P = affDouble P := by
  cases P <;> simp [affAdd, affDouble]

private theorem ecmAccInit_toAff [FL : FieldLaw Fp] (hc : FpCompat FL) :
    ecmAccInit.toJacPt.toAff = .inf := by
  unfold GejVal.toJacPt JacPt.toAff
  have hz : feToFp ecmAccInit.z = FL.zero := (toFp_eq_zero_iff hc ecmAccInit.z).2 (by decide)
  simp [hz]

/-! ## Callee Helpers (`call_gej_double`, `call_gej_add`, `call_gej_cmov`) & Preservation Predicates -/

private theorem call_gej_double {E : Env} [FL : FieldLaw Fp] (good : E.Safe) (det : CodeDet E.code)
    {callPC pc : BitVec 64} {stk : Nat} {pre : BitVec 64 → BitVec 64 → State → Prop}
    (site : BlSite E callPC pc) (hCallee : GejDoubleCalleeContract E pc stk pre)
    (s₀ s_entry : State) (rPtr aPtr : BitVec 64) (a : GejVal) (hCA : GejCanonical a) (P : BitVec 64 → Prop)
    (hW : Walks (seeReset s₀) (seeReset s_entry)) (_hRLow : rPtr.toNat + 96 ≤ 2 ^ 55) (hALow : aPtr.toNat + 96 ≤ 2 ^ 55)
    (hP_r : ∀ va, P va → ¬ InRange rPtr 96 va)
    (hP_scr : ∀ va, P va → ¬ InStackScratch s_entry.regs.SP_EL0 stk va)
    (hPre : ∀ s_pre, Walks (seeReset s₀) (seeReset s_pre) → (∃ w, E.code (gprAt s_pre 30) w) →
      s_pre.regs.SP_EL0 = s_entry.regs.SP_EL0 → pre rPtr aPtr s_pre)
    (h0 : gprAt s_entry 0 = rPtr) (h1 : gprAt s_entry 1 = aPtr) (hA : GejMemAt s_entry aPtr a) :
    Contract E callPC (callPC + 4#64) (fun s => s = s_entry)
      (fun t =>
        Walks (seeReset s₀) (seeReset t) ∧
        (∃ out : GejVal, GejMemAt t rPtr out ∧ GejCanonical out ∧ out.toJacPt = jacDouble a.toJacPt) ∧
        t.regs.SP_EL0 = s_entry.regs.SP_EL0 ∧
        (∀ i, 19 ≤ i → i ≤ 29 → gprAt t i = gprAt s_entry i) ∧
        MemAgreeOn (fun q => Untagged q ∧ P q) s_entry t) := by
  intro s hAt hsEq; subst s
  have cCall := stepBlCall good det site
    (s₀ := s₀) (g := s_entry.regs.gpr) (sp := s_entry.regs.SP_EL0)
    (fl := none) (V := el0ReadByte? (seeReset s_entry))
    (Q := fun s_pre t =>
      (∃ out : GejVal, GejMemAt t rPtr out ∧ GejCanonical out ∧ out.toJacPt = jacDouble a.toJacPt) ∧
      CalleeSavedEq s_pre t ∧ MemAgreeOn (fun q => Untagged q ∧ P q) s_pre t)
    (fun s_pre hSt_pre => by
      have hsp_pre : s_pre.regs.SP_EL0 = s_entry.regs.SP_EL0 := hSt_pre.2.2.1
      have hagree : MemAgreeOn (fun q => Untagged q) s_entry s_pre := by
        intro q hu; rw [el0ReadByte_of_atState hSt_pre hu, el0ReadByte_seeReset]
      have hA' := ecm_gejMemAt_of_memAgree hA hagree (fun va h => untagged_of_inRange hALow h)
      have hc := hCallee s_pre (callPC + 4#64) rPtr aPtr a (fun q => Untagged q ∧ P q) hCA (fun _ h => h.1) (fun va h => hP_r va h.2) (fun va h => by rw [hsp_pre]; exact hP_scr va h.2)
      refine Contract.conseq (fun s' hs' => ?_) hc (fun _ hq => hq)
      subst s'
      refine ⟨rfl, hPre s_pre hSt_pre.1 (by rw [gprAt_of_atState hSt_pre (by decide), Vector.getElem_set_self]; exact site.resume) hsp_pre, ?_, ?_, ?_, hA'⟩
      · rw [gprAt_of_atState hSt_pre (by decide), getElem_set_ne _ (by decide) (by decide) (by decide),
            ← gprAt_eq_getElem (by decide)]; exact h0
      · rw [gprAt_of_atState hSt_pre (by decide), getElem_set_ne _ (by decide) (by decide) (by decide),
            ← gprAt_eq_getElem (by decide)]; exact h1
      · rw [gprAt_of_atState hSt_pre (by decide)]; simp)
  obtain ⟨nc, t, rc, hAt', s_pre, hSt_pre, ⟨hRes, hCS, hMem⟩, hWt⟩ := cCall s_entry hAt (atState_of_walk hW)
  refine ⟨nc, t, rc, hAt', hWt, hRes, hCS.2.trans hSt_pre.2.2.1, ?_, ?_⟩
  · intro i hlo hhi; have hi : i < 31 := by omega
    have hcs := hCS.1 i hlo (by omega)
    rw [gprAt_of_atState hSt_pre hi, getElem_set_ne _ (by decide) hi (by omega), ← gprAt_eq_getElem hi] at hcs
    exact hcs
  · intro q ⟨hu, hq⟩; rw [hMem q ⟨hu, hq⟩, el0ReadByte_of_atState hSt_pre hu, el0ReadByte_seeReset]

private theorem call_gej_cmov {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {callPC pc : BitVec 64} {stk : Nat} {pre : BitVec 64 → BitVec 64 → State → Prop}
    (site : BlSite E callPC pc) (hCallee : GejCmovCalleeContract E pc stk pre)
    (s₀ s_entry : State) (rPtr aPtr flag : BitVec 64) (r a : GejVal) (P : BitVec 64 → Prop)
    (hW : Walks (seeReset s₀) (seeReset s_entry)) (hRLow : rPtr.toNat + 96 ≤ 2 ^ 55) (hALow : aPtr.toNat + 96 ≤ 2 ^ 55)
    (hP_r : ∀ va, P va → ¬ InRange rPtr 96 va)
    (hP_scr : ∀ va, P va → ¬ InStackScratch s_entry.regs.SP_EL0 stk va)
    (hPre : ∀ s_pre, Walks (seeReset s₀) (seeReset s_pre) → (∃ w, E.code (gprAt s_pre 30) w) →
      s_pre.regs.SP_EL0 = s_entry.regs.SP_EL0 → pre rPtr aPtr s_pre)
    (h0 : gprAt s_entry 0 = rPtr) (h1 : gprAt s_entry 1 = aPtr) (h2 : gprAt s_entry 2 = flag)
    (hR : GejMemAt s_entry rPtr r) (hA : GejMemAt s_entry aPtr a) :
    Contract E callPC (callPC + 4#64) (fun s => s = s_entry)
      (fun t =>
        Walks (seeReset s₀) (seeReset t) ∧
        GejMemAt t rPtr (gejCmovVal r a flag) ∧
        t.regs.SP_EL0 = s_entry.regs.SP_EL0 ∧
        (∀ i, 19 ≤ i → i ≤ 29 → gprAt t i = gprAt s_entry i) ∧
        MemAgreeOn (fun q => Untagged q ∧ P q) s_entry t) := by
  intro s hAt hsEq; subst s
  have cCall := stepBlCall good det site
    (s₀ := s₀) (g := s_entry.regs.gpr) (sp := s_entry.regs.SP_EL0)
    (fl := none) (V := el0ReadByte? (seeReset s_entry))
    (Q := fun s_pre t =>
      GejMemAt t rPtr (gejCmovVal r a flag) ∧ CalleeSavedEq s_pre t ∧ MemAgreeOn (fun q => Untagged q ∧ P q) s_pre t)
    (fun s_pre hSt_pre => by
      have hsp_pre : s_pre.regs.SP_EL0 = s_entry.regs.SP_EL0 := hSt_pre.2.2.1
      have hagree : MemAgreeOn (fun q => Untagged q) s_entry s_pre := by
        intro q hu; rw [el0ReadByte_of_atState hSt_pre hu, el0ReadByte_seeReset]
      have hR' := ecm_gejMemAt_of_memAgree hR hagree (fun va h => untagged_of_inRange hRLow h)
      have hA' := ecm_gejMemAt_of_memAgree hA hagree (fun va h => untagged_of_inRange hALow h)
      have hc := hCallee s_pre (callPC + 4#64) rPtr aPtr flag r a (fun q => Untagged q ∧ P q) (fun _ h => h.1) (fun va h => hP_r va h.2) (fun va h => by rw [hsp_pre]; exact hP_scr va h.2)
      refine Contract.conseq (fun s' hs' => ?_) hc (fun _ hq => hq)
      subst s'
      refine ⟨rfl, hPre s_pre hSt_pre.1 (by rw [gprAt_of_atState hSt_pre (by decide), Vector.getElem_set_self]; exact site.resume) hsp_pre, ?_, ?_, ?_, ?_, hR', hA'⟩
      · rw [gprAt_of_atState hSt_pre (by decide), getElem_set_ne _ (by decide) (by decide) (by decide),
            ← gprAt_eq_getElem (by decide)]; exact h0
      · rw [gprAt_of_atState hSt_pre (by decide), getElem_set_ne _ (by decide) (by decide) (by decide),
            ← gprAt_eq_getElem (by decide)]; exact h1
      · rw [gprAt_of_atState hSt_pre (by decide), getElem_set_ne _ (by decide) (by decide) (by decide),
            ← gprAt_eq_getElem (by decide)]; exact h2
      · rw [gprAt_of_atState hSt_pre (by decide)]; simp)
  obtain ⟨nc, t, rc, hAt', s_pre, hSt_pre, ⟨hRes, hCS, hMem⟩, hWt⟩ := cCall s_entry hAt (atState_of_walk hW)
  refine ⟨nc, t, rc, hAt', hWt, hRes, hCS.2.trans hSt_pre.2.2.1, ?_, ?_⟩
  · intro i hlo hhi; have hi : i < 31 := by omega
    have hcs := hCS.1 i hlo (by omega)
    rw [gprAt_of_atState hSt_pre hi, getElem_set_ne _ (by decide) hi (by omega), ← gprAt_eq_getElem hi] at hcs
    exact hcs
  · intro q ⟨hu, hq⟩; rw [hMem q ⟨hu, hq⟩, el0ReadByte_of_atState hSt_pre hu, el0ReadByte_seeReset]

private theorem call_gej_add_ge {E : Env} [FL : FieldLaw Fp] (good : E.Safe) (det : CodeDet E.code)
    {blPC addGePC rPtr aPtr bPtr : BitVec 64}
    {addGeStack : Nat} {addGePre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop}
    (bl : BlSite E blPC addGePC)
    (hAdd : GejAddGeCalleeContract E addGePC addGeStack addGePre)
    (s₀ s_entry : State) (a : GejVal) (b : GeVal) (hCA : GejCanonical a) (hCB : GeCanonical b)
    (P : BitVec 64 → Prop)
    (hW : Walks (seeReset s₀) (seeReset s_entry))
    (haLow : aPtr.toNat + 96 ≤ 2 ^ 55) (hbLow : bPtr.toNat + 72 ≤ 2 ^ 55)
    (hP_unt : ∀ va, P va → Untagged va)
    (hP_r : ∀ va, P va → ¬ InRange rPtr 96 va)
    (hP_scr : ∀ va, P va → ¬ InStackScratch s_entry.regs.SP_EL0 addGeStack va)
    (hPre : ∀ sp, Walks (seeReset s₀) (seeReset sp) → (∃ w, E.code (gprAt sp 30) w) → sp.regs.SP_EL0 = s_entry.regs.SP_EL0 → addGePre rPtr aPtr bPtr sp)
    (hx0 : gprAt s_entry 0 = rPtr) (hx1 : gprAt s_entry 1 = aPtr) (hx2 : gprAt s_entry 2 = bPtr)
    (hA : GejMemAt s_entry aPtr a) (hB : GeMemAt s_entry bPtr b) :
    Contract E blPC (blPC + 4#64) (fun s' => s' = s_entry)
      (fun t => Walks (seeReset s₀) (seeReset t) ∧
        (∃ out : GejVal, GejMemAt t rPtr out ∧ GejCanonical out ∧ out.toJacPt.toAff = affAdd a.toJacPt.toAff b.toAffPt) ∧
        t.regs.SP_EL0 = s_entry.regs.SP_EL0 ∧
        (∀ i, 19 ≤ i → i ≤ 29 → gprAt t i = gprAt s_entry i) ∧
        MemAgreeOn P s_entry t) := by
  intro s' hAt heq; subst s'
  have cCall := stepBlCall good det bl
    (s₀ := s₀) (g := s_entry.regs.gpr) (sp := s_entry.regs.SP_EL0)
    (fl := none) (V := el0ReadByte? (seeReset s_entry))
    (Q := fun s_pre t =>
      (∃ out : GejVal, GejMemAt t rPtr out ∧ GejCanonical out ∧ out.toJacPt.toAff = affAdd a.toJacPt.toAff b.toAffPt) ∧
      CalleeSavedEq s_pre t ∧ MemAgreeOn P s_pre t)
    (fun s_pre hSt_pre => by
      have hsp_pre : s_pre.regs.SP_EL0 = s_entry.regs.SP_EL0 := hSt_pre.2.2.1
      have hagree : MemAgreeOn (fun q => Untagged q) s_entry s_pre := by
        intro q hu; rw [el0ReadByte_of_atState hSt_pre hu, el0ReadByte_seeReset]
      have hA' := ecm_gejMemAt_of_memAgree hA hagree (fun va h => untagged_of_inRange haLow h)
      have hB' := ecm_geMemAt_of_memAgree hB hagree (fun va h => untagged_of_inRange hbLow h)
      have hc := hAdd s_pre (blPC + 4#64) rPtr aPtr bPtr a b P hCA hCB hP_unt hP_r (fun va h => by rw [hsp_pre]; exact hP_scr va h)
      refine Contract.conseq (fun s'' hs'' => ?_) hc (fun _ hq => hq)
      subst s''
      refine ⟨rfl, hPre s_pre hSt_pre.1 (by rw [gprAt_of_atState hSt_pre (by decide), Vector.getElem_set_self]; exact bl.resume) hsp_pre, ?_, ?_, ?_, ?_, hA', hB'⟩
      · rw [gprAt_of_atState hSt_pre (by decide), getElem_set_ne _ (by decide) (by decide) (by decide), ← gprAt_eq_getElem (by decide)]; exact hx0
      · rw [gprAt_of_atState hSt_pre (by decide), getElem_set_ne _ (by decide) (by decide) (by decide), ← gprAt_eq_getElem (by decide)]; exact hx1
      · rw [gprAt_of_atState hSt_pre (by decide), getElem_set_ne _ (by decide) (by decide) (by decide), ← gprAt_eq_getElem (by decide)]; exact hx2
      · rw [gprAt_of_atState hSt_pre (by decide)]; simp)
  obtain ⟨nc, t, rc, hAt', s_pre, hSt_pre, ⟨hRes, hCS, hMem⟩, hWt⟩ := cCall s_entry hAt (atState_of_walk hW)
  refine ⟨nc, t, rc, hAt', hWt, hRes, hCS.2.trans hSt_pre.2.2.1, ?_, ?_⟩
  · intro i hlo hhi; have hi : i < 31 := by omega
    have hcs := hCS.1 i hlo (by omega)
    rw [gprAt_of_atState hSt_pre hi, getElem_set_ne _ (by decide) hi (by omega), ← gprAt_eq_getElem hi] at hcs
    exact hcs
  · intro q hq; rw [hMem q hq, el0ReadByte_of_atState hSt_pre (hP_unt q hq), el0ReadByte_seeReset]

private def EcmAccP (sp0 : BitVec 64) (maxD : Nat) (va : BitVec 64) : Prop :=
  Untagged va ∧ (InRange (sp0 - 64#64) 64 va ∨ ¬ InStackScratch sp0 (256 + maxD) va)

private def EcmTmpP (sp0 : BitVec 64) (maxD : Nat) (va : BitVec 64) : Prop :=
  Untagged va ∧ (InRange (sp0 - 160#64) 96 va ∨ InRange (sp0 - 64#64) 64 va ∨ ¬ InStackScratch sp0 (256 + maxD) va)

private theorem ecm_accP_notAcc {sp0 : BitVec 64} {maxD : Nat}
    (hGe : 256 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55)
    (hSplit : ∀ q, InRange (sp0 - 256#64) 256 q → InStackScratch sp0 (256 + maxD) q)
    {va : BitVec 64} (h : EcmAccP sp0 maxD va) : ¬ InRange (sp0 - 160#64) 96 va := by
  intro hin
  rcases h.2 with hsv | hns
  · exact ecm_disj_acc_save hGe hLow va hin hsv
  · exact hns (hSplit va (ecm_acc_inFrame sp0 hin))

private theorem ecm_accP_notScr {E : Env} {base rPtr pPtr kPtr : BitVec 64}
    {dblStack addGeStack cmovStack d : Nat}
    {dblPre : BitVec 64 → BitVec 64 → State → Prop} {addGePre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop}
    {cmovPre : BitVec 64 → BitVec 64 → State → Prop} {s₀ : State}
    (hPre : EcmultPre E base dblStack addGeStack cmovStack dblPre addGePre cmovPre rPtr pPtr kPtr s₀)
    (hd : d ≤ ecmultCalleeStack dblStack addGeStack cmovStack)
    {va : BitVec 64} (h : EcmAccP s₀.regs.SP_EL0 (ecmultCalleeStack dblStack addGeStack cmovStack) va) :
    ¬ InStackScratch (s₀.regs.SP_EL0 - 256#64) d va := by
  intro hin
  rcases h.2 with hsv | hns
  · exact hPre.frameDisjScratch va (ecm_save_inFrame _ hsv) (inStackScratch_mono hd hin)
  · exact hns (hPre.scratchSplit d hd va hin)

private theorem ecm_tmpP_notTmp {sp0 : BitVec 64} {maxD : Nat}
    (hGe : 256 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55)
    (hSplit : ∀ q, InRange (sp0 - 256#64) 256 q → InStackScratch sp0 (256 + maxD) q)
    {va : BitVec 64} (h : EcmTmpP sp0 maxD va) : ¬ InRange (sp0 - 256#64) 96 va := by
  intro hin
  rcases h.2 with hacc | hsv | hns
  · exact ecm_disj_tmp_acc hGe hLow va hin hacc
  · exact ecm_disj_tmp_save hGe hLow va hin hsv
  · exact hns (hSplit va (ecm_tmp_inFrame sp0 hin))

private theorem ecm_tmpP_notScr {E : Env} {base rPtr pPtr kPtr : BitVec 64}
    {dblStack addGeStack cmovStack d : Nat}
    {dblPre : BitVec 64 → BitVec 64 → State → Prop} {addGePre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop}
    {cmovPre : BitVec 64 → BitVec 64 → State → Prop} {s₀ : State}
    (hPre : EcmultPre E base dblStack addGeStack cmovStack dblPre addGePre cmovPre rPtr pPtr kPtr s₀)
    (hd : d ≤ ecmultCalleeStack dblStack addGeStack cmovStack)
    {va : BitVec 64} (h : EcmTmpP s₀.regs.SP_EL0 (ecmultCalleeStack dblStack addGeStack cmovStack) va) :
    ¬ InStackScratch (s₀.regs.SP_EL0 - 256#64) d va := by
  intro hin
  rcases h.2 with hacc | hsv | hns
  · exact hPre.frameDisjScratch va (ecm_acc_inFrame _ hacc) (inStackScratch_mono hd hin)
  · exact hPre.frameDisjScratch va (ecm_save_inFrame _ hsv) (inStackScratch_mono hd hin)
  · exact hns (hPre.scratchSplit d hd va hin)

private theorem ecmFrame_step_call {s₀ s t : State} {rPtr pPtr : BitVec 64} {P : BitVec 64 → Prop}
    (hFr : EcmFrame s₀ rPtr pPtr s) (hW : Walks (seeReset s₀) (seeReset t))
    (hSp : t.regs.SP_EL0 = s.regs.SP_EL0)
    (hCS : ∀ i, 19 ≤ i → i ≤ 29 → gprAt t i = gprAt s i)
    (hAg : MemAgreeOn P s t)
    (hP_save : ∀ va, InRange (s₀.regs.SP_EL0 - 64#64) 64 va → P va) :
    EcmFrame s₀ rPtr pPtr t :=
  ⟨hW, hSp.trans hFr.sp, (hCS 19 (by omega) (by omega)).trans hFr.x19,
   (hCS 20 (by omega) (by omega)).trans hFr.x20,
   ecmSaved_of_memAgree hFr.saved hAg hP_save,
   fun i hlo hhi => (hCS i (by omega) (by omega)).trans (hFr.csHi i hlo hhi)⟩

private theorem ecmFrame_step_reg {s₀ s t : State} {rPtr pPtr : BitVec 64}
    (hFr : EcmFrame s₀ rPtr pPtr s) (hGe : 256 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hW : Walks (seeReset s₀) (seeReset t)) (hSp : t.regs.SP_EL0 = s.regs.SP_EL0)
    (h19 : gprAt t 19 = gprAt s 19) (h20 : gprAt t 20 = gprAt s 20)
    (hHi : ∀ i, 25 ≤ i → i ≤ 28 → gprAt t i = gprAt s i)
    (hAg : MemAgreeOn (fun q => Untagged q) s t) :
    EcmFrame s₀ rPtr pPtr t :=
  ⟨hW, hSp.trans hFr.sp, h19.trans hFr.x19, h20.trans hFr.x20,
   ecmSaved_of_memAgree hFr.saved hAg (fun _ h => untagged_of_inRange (ecm_save_low hGe hLow) h),
   fun i hlo hhi => (hHi i hlo hhi).trans (hFr.csHi i hlo hhi)⟩


/-! ## Block 0 Summary (`[0 .. 18)`): Prologue, Load `k.d3`, Initialize `acc = inf` -/

private theorem ecm_b0_off1  : LoadStore.StpOffset.offset (⟨1, 28, 21, 31, 22⟩) = 224#64 := by decide
private theorem ecm_b0_ldr2  : LoadStore.LdrImmU.offset   (⟨1, 3, 2, 22⟩)       = 24#64  := by decide
private theorem ecm_b0_db2   : IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrImmU.dsz (⟨1, 3, 2, 22⟩)) = 8 := by decide
private theorem ecm_b0_off4  : LoadStore.StpOffset.offset (⟨1, 26, 23, 31, 24⟩) = 208#64 := by decide
private theorem ecm_b0_off7  : LoadStore.StpOffset.offset (⟨1, 30, 19, 31, 20⟩) = 240#64 := by decide
private theorem ecm_b0_off10 : LoadStore.StpOffset.offset (⟨1, 24, 30, 31, 29⟩) = 192#64 := by decide
private theorem ecm_b0_off12 : LoadStore.StpOffset.offset (⟨1, 22, 31, 31, 31⟩) = 176#64 := by decide
private theorem ecm_b0_off13 : LoadStore.StpOffset.offset (⟨1, 20, 31, 31, 31⟩) = 160#64 := by decide
private theorem ecm_b0_off14 : LoadStore.StpOffset.offset (⟨1, 18, 31, 31, 31⟩) = 144#64 := by decide
private theorem ecm_b0_off15 : LoadStore.StpOffset.offset (⟨1, 14, 31, 31, 31⟩) = 112#64 := by decide
private theorem ecm_b0_off16 : LoadStore.StpOffset.offset (⟨1, 12, 31, 31, 31⟩) = 96#64  := by decide
private theorem ecm_b0_off17 : LoadStore.StpOffset.offset (⟨1, 16, 31, 31, 8⟩)  = 128#64 := by decide

private theorem ecm_b0_mem (base sp0 : BitVec 64) (g0 : Vector (BitVec 64) 31)
    (fl : Option (BitVec 4)) (V0 : Bytes)
    (d2 : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrImmU.dsz (⟨1, 3, 2, 22⟩)) * 8))
    (hGe : 256 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55) :
    (∀ q, ¬ InRange (sp0 - 256#64) 256 q → b0_V_2 base g0 sp0 fl V0 d2 q = V0 q) ∧
    (∀ q, ¬ InRange (sp0 - 256#64) 256 q → b0_V_18 base g0 sp0 fl V0 d2 q = V0 q) ∧
    (∀ j < 16, b0_V_18 base g0 sp0 fl V0 d2 (sp0 - 256#64 + 96#64  + BitVec.ofNat 64 j) = some ((IsaWitness.Release.Export.SvebM1b.pair16 0#64 0#64).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b0_V_18 base g0 sp0 fl V0 d2 (sp0 - 256#64 + 112#64 + BitVec.ofNat 64 j) = some ((IsaWitness.Release.Export.SvebM1b.pair16 0#64 0#64).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b0_V_18 base g0 sp0 fl V0 d2 (sp0 - 256#64 + 128#64 + BitVec.ofNat 64 j) = some ((IsaWitness.Release.Export.SvebM1b.pair16 1#64 0#64).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b0_V_18 base g0 sp0 fl V0 d2 (sp0 - 256#64 + 144#64 + BitVec.ofNat 64 j) = some ((IsaWitness.Release.Export.SvebM1b.pair16 0#64 0#64).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b0_V_18 base g0 sp0 fl V0 d2 (sp0 - 256#64 + 160#64 + BitVec.ofNat 64 j) = some ((IsaWitness.Release.Export.SvebM1b.pair16 0#64 0#64).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b0_V_18 base g0 sp0 fl V0 d2 (sp0 - 256#64 + 176#64 + BitVec.ofNat 64 j) = some ((IsaWitness.Release.Export.SvebM1b.pair16 0#64 0#64).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b0_V_18 base g0 sp0 fl V0 d2 (sp0 - 256#64 + 192#64 + BitVec.ofNat 64 j) = some ((IsaWitness.Release.Export.SvebM1b.pair16 g0[29] g0[30]).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b0_V_18 base g0 sp0 fl V0 d2 (sp0 - 256#64 + 208#64 + BitVec.ofNat 64 j) = some ((IsaWitness.Release.Export.SvebM1b.pair16 g0[24] g0[23]).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b0_V_18 base g0 sp0 fl V0 d2 (sp0 - 256#64 + 224#64 + BitVec.ofNat 64 j) = some ((IsaWitness.Release.Export.SvebM1b.pair16 g0[22] g0[21]).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b0_V_18 base g0 sp0 fl V0 d2 (sp0 - 256#64 + 240#64 + BitVec.ofNat 64 j) = some ((IsaWitness.Release.Export.SvebM1b.pair16 g0[20] g0[19]).extractLsb' (8 * j) 8)) := by
  have hsp1 : b0_sp_1 base g0 sp0 fl V0 d2 = sp0 - 256#64 := by
    unfold b0_sp_1; rw [subImm_sp_val (pcAt base 0) sp0 g0 31 256, ecm_sp_sub256]
  have h4_ne : ∀ {i : Nat} (hi : i < 31), i ≠ 21 → i ≠ 22 → (b0_g_4 base g0 sp0 fl V0 d2)[i] = g0[i] := by
    intro i hi h21 h22; unfold b0_g_4 b0_g_3
    rw [getElem_setIfInBounds_ne _ hi (by change 21 ≠ i; omega), getElem_setIfInBounds_ne _ hi (by omega)]
  have h7_ne : ∀ {i : Nat} (hi : i < 31), i ≠ 8 → i ≠ 21 → i ≠ 22 → i ≠ 23 → (b0_g_7 base g0 sp0 fl V0 d2)[i] = g0[i] := by
    intro i hi h8 h21 h22 h23; unfold b0_g_7 b0_g_6
    rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega), h4_ne hi h21 h22]
  have h10_ne : ∀ {i : Nat} (hi : i < 31), i ≠ 8 → i ≠ 19 → i ≠ 20 → i ≠ 21 → i ≠ 22 → i ≠ 23 → (b0_g_10 base g0 sp0 fl V0 d2)[i] = g0[i] := by
    intro i hi h8 h19 h20 h21 h22 h23; unfold b0_g_10 b0_g_9
    rw [getElem_setIfInBounds_ne _ hi (by change 19 ≠ i; omega), getElem_setIfInBounds_ne _ hi (by change 20 ≠ i; omega), h7_ne hi h8 h21 h22 h23]
  have h12_8 : (b0_g_12 base g0 sp0 fl V0 d2)[8] = 1#64 := by
    unfold b0_g_12 b0_g_10 b0_g_9 b0_g_7 b0_g_6
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_eq _ (by decide), ecm_movz_1 8 _]
  generalize hg4 : b0_g_4 base g0 sp0 fl V0 d2 = g4
  generalize hg7 : b0_g_7 base g0 sp0 fl V0 d2 = g7
  generalize hg10 : b0_g_10 base g0 sp0 fl V0 d2 = g10
  generalize hg12 : b0_g_12 base g0 sp0 fl V0 d2 = g12
  rw [hg4] at h4_ne; rw [hg7] at h7_ne; rw [hg10] at h10_ne; rw [hg12] at h12_8
  have hFrLow : (sp0 - 256#64).toNat + 256 ≤ 2 ^ 55 := by rw [sp_sub_toNat hGe]; omega
  have hsub : ∀ {off : Nat}, off + 16 ≤ 256 → ∀ q, InRange (sp0 - 256#64 + BitVec.ofNat 64 off) 16 q → InRange (sp0 - 256#64) 256 q :=
    fun ho _ h => inRange_sub ho h
  have hD : ∀ {o1 o2 : Nat}, o1 + 16 ≤ 256 → o2 + 16 ≤ 256 → (o1 + 16 ≤ o2 ∨ o2 + 16 ≤ o1) →
      DisjointRange (sp0 - 256#64 + BitVec.ofNat 64 o1) 16 (sp0 - 256#64 + BitVec.ofNat 64 o2) 16 :=
    fun h1 h2 hsep => range_sub_disj hFrLow h1 h2 hsep
  have hV2_out : ∀ q, ¬ InRange (sp0 - 256#64) 256 q → b0_V_2 base g0 sp0 fl V0 d2 q = V0 q := by
    intro q hq; unfold b0_V_2; rw [hsp1, baseOf_sp, ecm_b0_off1]
    exact patch_outside (fun h => hq (hsub (off := 224) (by omega) q h))
  have hV18 : ∀ q, b0_V_18 base g0 sp0 fl V0 d2 q =
      patch (patch (patch (patch (patch (patch (patch (patch (patch (patch V0
        (sp0 - 256#64 + 224#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 g0[22] g0[21]).extractLsb' (8 * j) 8))
        (sp0 - 256#64 + 208#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 g0[24] g0[23]).extractLsb' (8 * j) 8))
        (sp0 - 256#64 + 240#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 g0[20] g0[19]).extractLsb' (8 * j) 8))
        (sp0 - 256#64 + 192#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 g0[29] g0[30]).extractLsb' (8 * j) 8))
        (sp0 - 256#64 + 176#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 0#64 0#64).extractLsb' (8 * j) 8))
        (sp0 - 256#64 + 160#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 0#64 0#64).extractLsb' (8 * j) 8))
        (sp0 - 256#64 + 144#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 0#64 0#64).extractLsb' (8 * j) 8))
        (sp0 - 256#64 + 112#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 0#64 0#64).extractLsb' (8 * j) 8))
        (sp0 - 256#64 + 96#64)  16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 0#64 0#64).extractLsb' (8 * j) 8))
        (sp0 - 256#64 + 128#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 1#64 0#64).extractLsb' (8 * j) 8) q := by
    intro q
    unfold b0_V_18 b0_V_17 b0_V_16 b0_V_15 b0_V_14 b0_V_13 b0_V_11 b0_V_8 b0_V_5 b0_V_2
    simp only [hg12, hg10, hg7, hg4, hsp1, baseOf_sp,
               ecm_b0_off1, ecm_b0_off4, ecm_b0_off7, ecm_b0_off10, ecm_b0_off12, ecm_b0_off13,
               ecm_b0_off14, ecm_b0_off15, ecm_b0_off16, ecm_b0_off17,
               fun g => storeData_64_onGpr g 24#5 (by decide), fun g => storeData_64_onGpr g 23#5 (by decide),
               fun g => storeData_64_onGpr g 22#5 (by decide), fun g => storeData_64_onGpr g 21#5 (by decide),
               fun g => storeData_64_onGpr g 20#5 (by decide), fun g => storeData_64_onGpr g 19#5 (by decide),
               fun g => storeData_64_onGpr g 29#5 (by decide), fun g => storeData_64_onGpr g 30#5 (by decide),
               fun g => storeData_64_onGpr g 8#5 (by decide), storeData_64_xzr, stpLE_eq_pair16]
    have e24 : g4[(24#5).toNat]  = g0[24] := h4_ne (by decide) (by decide) (by decide)
    have e23 : g4[(23#5).toNat]  = g0[23] := h4_ne (by decide) (by decide) (by decide)
    have e20 : g7[(20#5).toNat]  = g0[20] := h7_ne (by decide) (by decide) (by decide) (by decide) (by decide)
    have e19 : g7[(19#5).toNat]  = g0[19] := h7_ne (by decide) (by decide) (by decide) (by decide) (by decide)
    have e29 : g10[(29#5).toNat] = g0[29] := h10_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have e30 : g10[(30#5).toNat] = g0[30] := h10_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have e8  : g12[(8#5).toNat]  = 1#64   := h12_8
    simp only [e24, e23, e20, e19, e29, e30, e8]; rfl
  refine ⟨hV2_out, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq; rw [hV18 q]
    rw [patch_outside (fun h => hq (hsub (off := 128) (by omega) q h)),
        patch_outside (fun h => hq (hsub (off := 96)  (by omega) q h)),
        patch_outside (fun h => hq (hsub (off := 112) (by omega) q h)),
        patch_outside (fun h => hq (hsub (off := 144) (by omega) q h)),
        patch_outside (fun h => hq (hsub (off := 160) (by omega) q h)),
        patch_outside (fun h => hq (hsub (off := 176) (by omega) q h)),
        patch_outside (fun h => hq (hsub (off := 192) (by omega) q h)),
        patch_outside (fun h => hq (hsub (off := 240) (by omega) q h)),
        patch_outside (fun h => hq (hsub (off := 208) (by omega) q h)),
        patch_outside (fun h => hq (hsub (off := 224) (by omega) q h))]
  · intro j hj; rw [hV18]
    rw [patch_outside (fun h => hD (o1 := 128) (o2 := 96) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_inside hj (by decide)]
  · intro j hj; rw [hV18]
    rw [patch_outside (fun h => hD (o1 := 128) (o2 := 112) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 96)  (o2 := 112) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_inside hj (by decide)]
  · intro j hj; rw [hV18]; rw [patch_inside hj (by decide)]
  · intro j hj; rw [hV18]
    rw [patch_outside (fun h => hD (o1 := 128) (o2 := 144) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 96)  (o2 := 144) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 112) (o2 := 144) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_inside hj (by decide)]
  · intro j hj; rw [hV18]
    rw [patch_outside (fun h => hD (o1 := 128) (o2 := 160) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 96)  (o2 := 160) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 112) (o2 := 160) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 144) (o2 := 160) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_inside hj (by decide)]
  · intro j hj; rw [hV18]
    rw [patch_outside (fun h => hD (o1 := 128) (o2 := 176) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 96)  (o2 := 176) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 112) (o2 := 176) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 144) (o2 := 176) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 160) (o2 := 176) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_inside hj (by decide)]
  · intro j hj; rw [hV18]
    rw [patch_outside (fun h => hD (o1 := 128) (o2 := 192) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 96)  (o2 := 192) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 112) (o2 := 192) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 144) (o2 := 192) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 160) (o2 := 192) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 176) (o2 := 192) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_inside hj (by decide)]
  · intro j hj; rw [hV18]
    rw [patch_outside (fun h => hD (o1 := 128) (o2 := 208) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 96)  (o2 := 208) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 112) (o2 := 208) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 144) (o2 := 208) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 160) (o2 := 208) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 176) (o2 := 208) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 192) (o2 := 208) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 240) (o2 := 208) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_inside hj (by decide)]
  · intro j hj; rw [hV18]
    rw [patch_outside (fun h => hD (o1 := 128) (o2 := 224) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 96)  (o2 := 224) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 112) (o2 := 224) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 144) (o2 := 224) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 160) (o2 := 224) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 176) (o2 := 224) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 192) (o2 := 224) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 240) (o2 := 224) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 208) (o2 := 224) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_inside hj (by decide)]
  · intro j hj; rw [hV18]
    rw [patch_outside (fun h => hD (o1 := 128) (o2 := 240) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 96)  (o2 := 240) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 112) (o2 := 240) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 144) (o2 := 240) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 160) (o2 := 240) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 176) (o2 := 240) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 192) (o2 := 240) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_inside hj (by decide)]

private theorem ecm_b0_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr pPtr kPtr : BitVec 64} {dblStack addGeStack cmovStack : Nat}
    {dblPre : BitVec 64 → BitVec 64 → State → Prop}
    {addGePre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop}
    {cmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (s₀ : State) (k : Limbs4)
    (hPre : EcmultPre E base dblStack addGeStack cmovStack dblPre addGePre cmovPre rPtr pPtr kPtr s₀)
    (hg0 : gprAt s₀ 0 = rPtr) (hg1 : gprAt s₀ 1 = pPtr) (hg2 : gprAt s₀ 2 = kPtr) (hK : FeMemAt s₀ kPtr k) :
    Contract E (pcAt base 0) (pcAt base 18) (fun s => s = s₀)
      (fun t => EcmFrame s₀ rPtr pPtr t ∧
        GejMemAt t (s₀.regs.SP_EL0 - 160#64) ecmAccInit ∧
        gprAt t 21 = kPtr ∧
        gprAt t 22 = k.d3 ∧
        gprAt t 23 = BitVec.ofNat 64 63 ∧
        MemAgreeOn (fun q => Untagged q ∧ ¬ InRange (s₀.regs.SP_EL0 - 256#64) 256 q) s₀ t) := by
  intro s hAt heq; subst s
  let g0 := s₀.regs.gpr; let sp0 := s₀.regs.SP_EL0; let V0 := el0ReadByte? (seeReset s₀)
  have hS0 : atState s₀ g0 sp0 none V0 s₀ := atState_of_walk (Walks.refl _)
  have hg0' : g0[0] = rPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hg0
  have hg1' : g0[1] = pPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hg1
  have hg2' : g0[2] = kPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hg2
  let d2 : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrImmU.dsz (⟨1, 3, 2, 22⟩)) * 8) :=
    k.d3.cast (by decide)
  have hsp1 : b0_sp_1 base g0 sp0 none V0 d2 = sp0 - 256#64 := by
    unfold b0_sp_1; rw [subImm_sp_val (pcAt base 0) sp0 g0 31 256, ecm_sp_sub256]
  have hm := ecm_b0_mem base sp0 g0 none V0 d2 hPre.spGe256 hPre.spLow
  have hOk : Block0Ok E s₀ base g0 sp0 none V0 d2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsp1, baseOf_sp, ecm_b0_off1]; exact (hPre.wrFrame 224 (by decide)).1
    · rw [hsp1, baseOf_sp, ecm_b0_off1]; exact (hPre.wrFrame 224 (by decide)).2
    · rw [hsp1]; exact stackOK_sp hPre.spAl256
    · rw [baseOf_gpr _ _ 2#5 (by decide), show g0[(2#5).toNat] = kPtr from hg2', ecm_b0_ldr2]
      refine { low := by rw [ecm_b0_db2, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hPre.kLow; omega)]; have := hPre.kLow; omega
               normal := fun j hj => by rw [ecm_b0_db2] at hj; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hPre.kNormal (24 + j) (by omega)
               bytes := fun j hj => by
                 rw [ecm_b0_db2] at hj
                 have hnk : ¬ InRange (sp0 - 256#64) 256 (kPtr + 24#64 + BitVec.ofNat 64 j) :=
                   fun h => hPre.kDisjFrame _ ⟨24 + j, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩ h
                 rw [hm.1 _ hnk]; dsimp only [V0]; rw [el0ReadByte_seeReset]
                 have hd : d2.extractLsb' (8 * j) 8 = k.d3.extractLsb' (8 * j) 8 := rfl
                 rw [hd]; exact hK.2.2.2 j hj }
    · rw [baseOf_gpr _ _ 2#5 (by decide), show g0[(2#5).toNat] = kPtr from hg2', ecm_b0_ldr2, ecm_b0_db2]
      exact hPre.kAl 24 (by decide)
    · rw [hsp1, baseOf_sp, ecm_b0_off4]; exact (hPre.wrFrame 208 (by decide)).1
    · rw [hsp1, baseOf_sp, ecm_b0_off4]; exact (hPre.wrFrame 208 (by decide)).2
    · rw [hsp1]; exact stackOK_sp hPre.spAl256
    · rw [hsp1, baseOf_sp, ecm_b0_off7]; exact (hPre.wrFrame 240 (by decide)).1
    · rw [hsp1, baseOf_sp, ecm_b0_off7]; exact (hPre.wrFrame 240 (by decide)).2
    · rw [hsp1]; exact stackOK_sp hPre.spAl256
    · rw [hsp1, baseOf_sp, ecm_b0_off10]; exact (hPre.wrFrame 192 (by decide)).1
    · rw [hsp1, baseOf_sp, ecm_b0_off10]; exact (hPre.wrFrame 192 (by decide)).2
    · rw [hsp1]; exact stackOK_sp hPre.spAl256
    · rw [hsp1, baseOf_sp, ecm_b0_off12]; exact (hPre.wrFrame 176 (by decide)).1
    · rw [hsp1, baseOf_sp, ecm_b0_off12]; exact (hPre.wrFrame 176 (by decide)).2
    · rw [hsp1]; exact stackOK_sp hPre.spAl256
    · rw [hsp1, baseOf_sp, ecm_b0_off13]; exact (hPre.wrFrame 160 (by decide)).1
    · rw [hsp1, baseOf_sp, ecm_b0_off13]; exact (hPre.wrFrame 160 (by decide)).2
    · rw [hsp1]; exact stackOK_sp hPre.spAl256
    · rw [hsp1, baseOf_sp, ecm_b0_off14]; exact (hPre.wrFrame 144 (by decide)).1
    · rw [hsp1, baseOf_sp, ecm_b0_off14]; exact (hPre.wrFrame 144 (by decide)).2
    · rw [hsp1]; exact stackOK_sp hPre.spAl256
    · rw [hsp1, baseOf_sp, ecm_b0_off15]; exact (hPre.wrFrame 112 (by decide)).1
    · rw [hsp1, baseOf_sp, ecm_b0_off15]; exact (hPre.wrFrame 112 (by decide)).2
    · rw [hsp1]; exact stackOK_sp hPre.spAl256
    · rw [hsp1, baseOf_sp, ecm_b0_off16]; exact (hPre.wrFrame 96 (by decide)).1
    · rw [hsp1, baseOf_sp, ecm_b0_off16]; exact (hPre.wrFrame 96 (by decide)).2
    · rw [hsp1]; exact stackOK_sp hPre.spAl256
    · rw [hsp1, baseOf_sp, ecm_b0_off17]; exact (hPre.wrFrame 128 (by decide)).1
    · rw [hsp1, baseOf_sp, ecm_b0_off17]; exact (hPre.wrFrame 128 (by decide)).2
    · rw [hsp1]; exact stackOK_sp hPre.spAl256
  obtain ⟨n0, s1, r0, hAt1, hSt1⟩ := block0 E good det s₀ base g0 sp0 none V0 d2 hCode hOk s₀ hAt hS0
  dsimp only [atSnap, block0_out] at hSt1
  have hFrLow : (sp0 - 256#64).toNat + 256 ≤ 2 ^ 55 := by rw [sp_sub_toNat hPre.spGe256]; have := hPre.spLow; omega
  have hFrU : ∀ {off : Nat}, off + 16 ≤ 256 → ∀ j < 16, Untagged (sp0 - 256#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    intro off ho j hj; exact untagged_of_inRange hFrLow ⟨off + j, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩
  have h12_19 : (b0_g_12 base g0 sp0 none V0 d2)[19] = rPtr := by
    unfold b0_g_12 b0_g_10; rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    generalize hg9 : b0_g_9 base g0 sp0 none V0 d2 = g9
    have h9_0 : g9[0] = rPtr := by
      rw [← hg9]; unfold b0_g_9 b0_g_7 b0_g_6 b0_g_4 b0_g_3
      rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide),
          getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide),
          getElem_setIfInBounds_ne _ (by decide) (by decide), hg0']
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val g9 0 19 (by decide)]; exact h9_0
  have h12_20 : (b0_g_12 base g0 sp0 none V0 d2)[20] = pPtr := by
    unfold b0_g_12 b0_g_10 b0_g_9
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    generalize hg7 : b0_g_7 base g0 sp0 none V0 d2 = g7
    have h7_1 : g7[1] = pPtr := by
      rw [← hg7]; unfold b0_g_7 b0_g_6 b0_g_4 b0_g_3
      rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide),
          getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), hg1']
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val g7 1 20 (by decide)]; exact h7_1
  have h12_21 : (b0_g_12 base g0 sp0 none V0 d2)[21] = kPtr := by
    unfold b0_g_12 b0_g_10 b0_g_9 b0_g_7 b0_g_6 b0_g_4
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_ne _ (by decide) (by decide)]
    generalize hg3 : b0_g_3 base g0 sp0 none V0 d2 = g3
    have h3_2 : g3[2] = kPtr := by rw [← hg3]; unfold b0_g_3; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), hg2']
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val g3 2 21 (by decide)]; exact h3_2
  have h12_22 : (b0_g_12 base g0 sp0 none V0 d2)[22] = k.d3 := by
    unfold b0_g_12 b0_g_10 b0_g_9 b0_g_7 b0_g_6 b0_g_4 b0_g_3
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_eq _ (by decide)]
    exact loadVal_64_id (d2.cast (by decide))
  have h12_23 : (b0_g_12 base g0 sp0 none V0 d2)[23] = BitVec.ofNat 64 63 := by
    unfold b0_g_12 b0_g_10 b0_g_9 b0_g_7
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide), ecm_movz_63 23 _]
  refine ⟨n0, s1, r0, hAt1,
    ⟨hSt1.1, hSt1.2.2.1.trans hsp1,
     by rw [gprAt_of_atState hSt1 (by decide)]; exact h12_19,
     by rw [gprAt_of_atState hSt1 (by decide)]; exact h12_20,
     ⟨fun j hj => by rw [el0ReadByte_of_atState hSt1 (hFrU (off := 192) (by omega) j hj), gprAt_eq_getElem (by decide), gprAt_eq_getElem (by decide)]; exact hm.2.2.2.2.2.2.2.2.1 j hj,
      fun j hj => by rw [el0ReadByte_of_atState hSt1 (hFrU (off := 208) (by omega) j hj), gprAt_eq_getElem (by decide), gprAt_eq_getElem (by decide)]; exact hm.2.2.2.2.2.2.2.2.2.1 j hj,
      fun j hj => by rw [el0ReadByte_of_atState hSt1 (hFrU (off := 224) (by omega) j hj), gprAt_eq_getElem (by decide), gprAt_eq_getElem (by decide)]; exact hm.2.2.2.2.2.2.2.2.2.2.1 j hj,
      fun j hj => by rw [el0ReadByte_of_atState hSt1 (hFrU (off := 240) (by omega) j hj), gprAt_eq_getElem (by decide), gprAt_eq_getElem (by decide)]; exact hm.2.2.2.2.2.2.2.2.2.2.2 j hj⟩,
     fun i hlo hhi => by
       have hi : i < 31 := by omega
       rw [gprAt_of_atState hSt1 hi, gprAt_eq_getElem hi]
       unfold b0_g_12 b0_g_10 b0_g_9 b0_g_7 b0_g_6 b0_g_4 b0_g_3
       rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by change 19 ≠ i; omega),
           getElem_setIfInBounds_ne _ hi (by change 20 ≠ i; omega), getElem_setIfInBounds_ne _ hi (by omega),
           getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by change 21 ≠ i; omega),
           getElem_setIfInBounds_ne _ hi (by omega)]⟩,
    ⟨feMemAt_of_pair16
      (fun j hj => by rw [ecm_acc_0, el0ReadByte_of_atState hSt1 (hFrU (off := 96) (by omega) j hj)]; exact hm.2.2.1 j hj)
      (fun j hj => by rw [ecm_acc_16, el0ReadByte_of_atState hSt1 (hFrU (off := 112) (by omega) j hj)]; exact hm.2.2.2.1 j hj),
     feMemAt_of_pair16
      (fun j hj => by rw [ecm_acc_32, el0ReadByte_of_atState hSt1 (hFrU (off := 128) (by omega) j hj)]; exact hm.2.2.2.2.1 j hj)
      (fun j hj => by rw [ecm_acc_48, el0ReadByte_of_atState hSt1 (hFrU (off := 144) (by omega) j hj)]; exact hm.2.2.2.2.2.1 j hj),
     feMemAt_of_pair16
      (fun j hj => by rw [ecm_acc_64, el0ReadByte_of_atState hSt1 (hFrU (off := 160) (by omega) j hj)]; exact hm.2.2.2.2.2.2.1 j hj)
      (fun j hj => by rw [ecm_acc_80, el0ReadByte_of_atState hSt1 (hFrU (off := 176) (by omega) j hj)]; exact hm.2.2.2.2.2.2.2.1 j hj)⟩,
    by rw [gprAt_of_atState hSt1 (by decide)]; exact h12_21,
    by rw [gprAt_of_atState hSt1 (by decide)]; exact h12_22,
    by rw [gprAt_of_atState hSt1 (by decide)]; exact h12_23,
    fun q ⟨hu, hq⟩ => by rw [el0ReadByte_of_atState hSt1 hu, hm.2.1 q hq]; dsimp only [V0]; rw [el0ReadByte_seeReset]⟩


/-! ## Limb 0 Loop (`[18 .. 33)`): 64 Bits -/

private theorem ecm_limb0_body {E : Env} [FL : FieldLaw Fp]
    (good : E.Safe) (det : CodeDet E.code)
    {base rPtr pPtr kPtr gejDoublePC gejAddGePC gejCmovPC limb : BitVec 64}
    {dblStack addGeStack cmovStack : Nat}
    {dblPre : BitVec 64 → BitVec 64 → State → Prop}
    {addGePre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop}
    {cmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (sites : EcmultSites E base gejDoublePC gejAddGePC gejCmovPC)
    (hDbl  : GejDoubleCalleeContract E gejDoublePC dblStack dblPre)
    (hAdd  : GejAddGeCalleeContract E gejAddGePC addGeStack addGePre)
    (hCmov : GejCmovCalleeContract E gejCmovPC cmovStack cmovPre)
    (s₀ s : State) (rem : Nat) (hrem : rem < 64) (p : GeVal) (acc : GejVal) (hCP : GeCanonical p) (hCA : GejCanonical acc)
    (hPre : EcmultPre E base dblStack addGeStack cmovStack dblPre addGePre cmovPre rPtr pPtr kPtr s₀)
    (hFr : EcmFrame s₀ rPtr pPtr s) (hP : GeMemAt s pPtr p) (hAcc : GejMemAt s (s₀.regs.SP_EL0 - 160#64) acc)
    (hx21 : gprAt s 21 = kPtr) (hLimb : gprAt s 22 = limb) (hSh : gprAt s 23 = BitVec.ofNat 64 rem) :
    Contract E (pcAt base 18) (pcAt base 30) (fun s' => s' = s)
      (fun t => EcmFrame s₀ rPtr pPtr t ∧
        GeMemAt t pPtr p ∧
        (∃ acc' : GejVal, GejMemAt t (s₀.regs.SP_EL0 - 160#64) acc' ∧ GejCanonical acc' ∧
          acc'.toJacPt.toAff = if limbBit limb (63 - rem) = 1 then affAdd (affDouble acc.toJacPt.toAff) p.toAffPt else affDouble acc.toJacPt.toAff) ∧
        gprAt t 21 = kPtr ∧ gprAt t 22 = limb ∧ gprAt t 23 = BitVec.ofNat 64 rem ∧
        MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (256 + ecmultCalleeStack dblStack addGeStack cmovStack) q) s t) := by
  intro s' hAt heq; subst s'
  let maxD := ecmultCalleeStack dblStack addGeStack cmovStack
  have hDblLe  : dblStack ≤ maxD  := Nat.le_max_left _ _
  have hAddLe  : addGeStack ≤ maxD  := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hCmovLe : cmovStack ≤ maxD := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have hPNotS : ∀ q, InRange pPtr 72 q → ¬ InStackScratch s₀.regs.SP_EL0 (256 + maxD) q := fun _ hq => ecm_ptr_notStack hPre hPre.pDisjFrame hPre.pDisjScratch hq
  -- Double: block1 + bl20
  have hSd : atState s₀ s.regs.gpr s.regs.SP_EL0 none (el0ReadByte? (seeReset s)) s := atState_of_walk hFr.walk
  obtain ⟨nbd, sd', rbd, hAtd', hTd⟩ := block1 E good det s₀ base s.regs.gpr s.regs.SP_EL0 none (el0ReadByte? (seeReset s)) hCode ⟨trivial⟩ s hAt hSd
  dsimp only [atSnap, block1_out] at hTd
  have hAgbd : MemAgreeOn (fun q => Untagged q) s sd' := fun q hu => by rw [el0ReadByte_of_atState hTd hu, el0ReadByte_seeReset]
  have hUbd : ∀ {k : Nat} (hk : k < 31), k ≠ 0 → k ≠ 1 → gprAt sd' k = gprAt s k := by
    intro k hk h0 h1; rw [gprAt_of_atState hTd hk, gprAt_eq_getElem hk]; unfold b1_g_20 b1_g_19
    rw [getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega)]
  have hFrd' := ecmFrame_step_reg hFr hPre.spGe256 hPre.spLow hTd.1 hTd.2.2.1 (hUbd (by decide) (by decide) (by decide)) (hUbd (by decide) (by decide) (by decide)) (fun k hlo hhi => hUbd (by omega) (by omega) (by omega)) hAgbd
  have hPd'   := ecm_geMemAt_of_memAgree hP hAgbd (fun _ h => untagged_of_inRange hPre.pLow h)
  have hAccd' := ecm_gejMemAt_of_memAgree hAcc hAgbd (fun _ h => untagged_of_inRange (ecm_acc_low hPre.spGe256 hPre.spLow) h)
  have hx0_d : gprAt sd' 0 = s₀.regs.SP_EL0 - 160#64 := by
    rw [gprAt_of_atState hTd (by decide)]; unfold b1_g_20 b1_g_19
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 18) _ _ 0 96, hFr.sp, ecm_sp_add96]
  have hx1_d : gprAt sd' 1 = s₀.regs.SP_EL0 - 160#64 := by
    rw [gprAt_of_atState hTd (by decide)]; unfold b1_g_20
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 19) _ _ 1 96, hFr.sp, ecm_sp_add96]
  obtain ⟨ncd, sd, rcd, hAtd, hWd, ⟨acc1, hAcc1, hCA1, hmD⟩, hSpd, hCSd, hAgd⟩ :=
    call_gej_double good det sites.bl20 hDbl s₀ sd' (s₀.regs.SP_EL0 - 160#64) (s₀.regs.SP_EL0 - 160#64) acc hCA
      (EcmAccP s₀.regs.SP_EL0 maxD) hFrd'.walk (ecm_acc_low hPre.spGe256 hPre.spLow) (ecm_acc_low hPre.spGe256 hPre.spLow)
      (fun _ h => ecm_accP_notAcc hPre.spGe256 hPre.spLow hPre.stackSplit h)
      (fun _ h => by rw [hFrd'.sp]; exact ecm_accP_notScr hPre hDblLe h)
      (fun sp hW hLR hsp => (hPre.calleePre sp hW hLR (hsp.trans hFrd'.sp)).1)
      hx0_d hx1_d hAccd' sd' hAtd' rfl
  rw [ecm_pcAt_step] at hAtd
  have hFrd := ecmFrame_step_call hFrd' hWd hSpd hCSd hAgd (fun _ h => ⟨untagged_of_inRange (ecm_save_low hPre.spGe256 hPre.spLow) h, ⟨untagged_of_inRange (ecm_save_low hPre.spGe256 hPre.spLow) h, Or.inl h⟩⟩)
  have hPd  := ecm_geMemAt_of_memAgree hPd' hAgd (fun q hq => ⟨untagged_of_inRange hPre.pLow hq, ⟨untagged_of_inRange hPre.pLow hq, Or.inr (hPNotS q hq)⟩⟩)
  have hLimbd : gprAt sd 22 = limb := (hCSd 22 (by omega) (by omega)).trans ((hUbd (by decide) (by decide) (by decide)).trans hLimb)
  have hShd : gprAt sd 23 = BitVec.ofNat 64 rem := (hCSd 23 (by omega) (by omega)).trans ((hUbd (by decide) (by decide) (by decide)).trans hSh)
  have hx21_d : gprAt sd 21 = kPtr := (hCSd 21 (by omega) (by omega)).trans ((hUbd (by decide) (by decide) (by decide)).trans hx21)
  have hEd : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (256 + maxD) q) s sd :=
    fun q hq => (hAgd q ⟨hq.1, ⟨hq.1, Or.inr hq.2⟩⟩).trans (hAgbd q hq.1)
  -- Add + lsrv: block2 + bl25
  have hSadd : atState s₀ sd.regs.gpr sd.regs.SP_EL0 none (el0ReadByte? (seeReset sd)) sd := atState_of_walk hFrd.walk
  obtain ⟨nbadd, sadd', rbadd, hAtadd', hTadd⟩ := block2 E good det s₀ base sd.regs.gpr sd.regs.SP_EL0 none (el0ReadByte? (seeReset sd)) hCode ⟨trivial⟩ sd hAtd hSadd
  dsimp only [atSnap, block2_out] at hTadd
  have hAgbadd : MemAgreeOn (fun q => Untagged q) sd sadd' := fun q hu => by rw [el0ReadByte_of_atState hTadd hu, el0ReadByte_seeReset]
  have hUbadd : ∀ {k : Nat} (hk : k < 31), k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 24 → gprAt sadd' k = gprAt sd k := by
    intro k hk h0 h1 h2 hb; rw [gprAt_of_atState hTadd hk, gprAt_eq_getElem hk]
    unfold b2_g_25 b2_g_24 b2_g_23 b2_g_22
    rw [getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by change 2 ≠ k; omega),
        getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega)]
  have hFradd' := ecmFrame_step_reg hFrd hPre.spGe256 hPre.spLow hTadd.1 hTadd.2.2.1 (hUbadd (by decide) (by decide) (by decide) (by decide) (by decide)) (hUbadd (by decide) (by decide) (by decide) (by decide) (by decide)) (fun k hlo hhi => hUbadd (by omega) (by omega) (by omega) (by omega) (by omega)) hAgbadd
  have hPadd'   := ecm_geMemAt_of_memAgree hPd hAgbadd (fun _ h => untagged_of_inRange hPre.pLow h)
  have hAccadd' := ecm_gejMemAt_of_memAgree hAcc1 hAgbadd (fun _ h => untagged_of_inRange (ecm_acc_low hPre.spGe256 hPre.spLow) h)
  have hx0_add : gprAt sadd' 0 = s₀.regs.SP_EL0 - 256#64 := by
    rw [gprAt_of_atState hTadd (by decide)]; unfold b2_g_25 b2_g_24 b2_g_23 b2_g_22
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide),
        addImm_sp_val (pcAt base 21) _ _ 0 0, hFrd.sp, ecm_sp_add0]
  have hx1_add : gprAt sadd' 1 = s₀.regs.SP_EL0 - 160#64 := by
    rw [gprAt_of_atState hTadd (by decide)]; unfold b2_g_25 b2_g_24 b2_g_23
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 22) _ _ 1 96, hFrd.sp, ecm_sp_add96]
  have hx2_add : gprAt sadd' 2 = pPtr := by
    rw [gprAt_of_atState hTadd (by decide)]; unfold b2_g_25 b2_g_24
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    generalize hgp : b2_g_23 base sd.regs.gpr sd.regs.SP_EL0 none (el0ReadByte? (seeReset sd)) = gp
    have h20' : gp[20] = pPtr := by
      rw [← hgp]; unfold b2_g_23 b2_g_22
      rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), ← gprAt_eq_getElem (by decide)]; exact hFrd.x20
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val gp 20 2 (by decide)]; exact h20'
  have hBit_add' : gprAt sadd' 24 = limb >>> ((BitVec.ofNat 64 rem).toNat % 64) := by
    rw [gprAt_of_atState hTadd (by decide)]; unfold b2_g_25
    rw [getElem_setIfInBounds_eq _ (by decide), ecm_lsrv_val 23 22 24 (by decide) (by decide)]
    unfold b2_g_24 b2_g_23 b2_g_22
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    have hL' : sd.regs.gpr[(22 : BitVec 5).toNat] = limb := by rw [← gprAt_eq_getElem (by decide)]; exact hLimbd
    have hS' : sd.regs.gpr[(23 : BitVec 5).toNat] = BitVec.ofNat 64 rem := by rw [← gprAt_eq_getElem (by decide)]; exact hShd
    rw [hL', hS']
  obtain ⟨ncadd, sadd, rcadd, hAtadd, hWadd, ⟨tmp, hTmp, hCTmp, hmAdd⟩, hSpadd, hCSadd, hAgadd⟩ :=
    call_gej_add_ge good det sites.bl25 hAdd s₀ sadd' acc1 p hCA1 hCP
      (EcmTmpP s₀.regs.SP_EL0 maxD) hFradd'.walk (ecm_acc_low hPre.spGe256 hPre.spLow) hPre.pLow (fun _ h => h.1)
      (fun _ h => ecm_tmpP_notTmp hPre.spGe256 hPre.spLow hPre.stackSplit h)
      (fun _ h => by rw [hFradd'.sp]; exact ecm_tmpP_notScr hPre hAddLe h)
      (fun sp hW hLR hsp => (hPre.calleePre sp hW hLR (hsp.trans hFradd'.sp)).2.1)
      hx0_add hx1_add hx2_add hAccadd' hPadd' sadd' hAtadd' rfl
  rw [ecm_pcAt_step] at hAtadd
  have hFradd := ecmFrame_step_call hFradd' hWadd hSpadd hCSadd hAgadd (fun _ h => ⟨untagged_of_inRange (ecm_save_low hPre.spGe256 hPre.spLow) h, Or.inr (Or.inl h)⟩)
  have hPadd   := ecm_geMemAt_of_memAgree hPadd' hAgadd (fun q hq => ⟨untagged_of_inRange hPre.pLow hq, Or.inr (Or.inr (hPNotS q hq))⟩)
  have hAccadd := ecm_gejMemAt_of_memAgree hAccadd' hAgadd (fun _ h => ⟨untagged_of_inRange (ecm_acc_low hPre.spGe256 hPre.spLow) h, Or.inl h⟩)
  have hBit_add : gprAt sadd 24 = limb >>> ((BitVec.ofNat 64 rem).toNat % 64) := (hCSadd 24 (by omega) (by omega)).trans hBit_add'
  have hLimbadd : gprAt sadd 22 = limb := (hCSadd 22 (by omega) (by omega)).trans ((hUbadd (by decide) (by decide) (by decide) (by decide) (by decide)).trans hLimbd)
  have hShadd : gprAt sadd 23 = BitVec.ofNat 64 rem := (hCSadd 23 (by omega) (by omega)).trans ((hUbadd (by decide) (by decide) (by decide) (by decide) (by decide)).trans hShd)
  have hx21_add : gprAt sadd 21 = kPtr := (hCSadd 21 (by omega) (by omega)).trans ((hUbadd (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx21_d)
  have hEadd : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (256 + maxD) q) s sadd :=
    fun q hq => (hAgadd q ⟨hq.1, Or.inr (Or.inr hq.2)⟩).trans ((hAgbadd q hq.1).trans (hEd q hq))
  -- Cmov: block3 + bl29
  have hScm : atState s₀ sadd.regs.gpr sadd.regs.SP_EL0 none (el0ReadByte? (seeReset sadd)) sadd := atState_of_walk hFradd.walk
  obtain ⟨nbcm, scm', rbcm, hAtcm', hTcm⟩ := block3 E good det s₀ base sadd.regs.gpr sadd.regs.SP_EL0 none (el0ReadByte? (seeReset sadd)) hCode ⟨trivial⟩ sadd hAtadd hScm
  dsimp only [atSnap, block3_out] at hTcm
  have hAgbcm : MemAgreeOn (fun q => Untagged q) sadd scm' := fun q hu => by rw [el0ReadByte_of_atState hTcm hu, el0ReadByte_seeReset]
  have hUbcm : ∀ {k : Nat} (hk : k < 31), k ≠ 0 → k ≠ 1 → k ≠ 2 → gprAt scm' k = gprAt sadd k := by
    intro k hk h0 h1 h2; rw [gprAt_of_atState hTcm hk, gprAt_eq_getElem hk]; unfold b3_g_29 b3_g_28 b3_g_27
    rw [getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega)]
  have hFrcm' := ecmFrame_step_reg hFradd hPre.spGe256 hPre.spLow hTcm.1 hTcm.2.2.1 (hUbcm (by decide) (by decide) (by decide) (by decide)) (hUbcm (by decide) (by decide) (by decide) (by decide)) (fun k hlo hhi => hUbcm (by omega) (by omega) (by omega) (by omega)) hAgbcm
  have hPcm'   := ecm_geMemAt_of_memAgree hPadd hAgbcm (fun _ h => untagged_of_inRange hPre.pLow h)
  have hAcccm' := ecm_gejMemAt_of_memAgree hAccadd hAgbcm (fun _ h => untagged_of_inRange (ecm_acc_low hPre.spGe256 hPre.spLow) h)
  have hTmpcm' := ecm_gejMemAt_of_memAgree hTmp hAgbcm (fun _ h => untagged_of_inRange (ecm_tmp_low hPre.spGe256 hPre.spLow) h)
  have hx0_cm : gprAt scm' 0 = s₀.regs.SP_EL0 - 160#64 := by
    rw [gprAt_of_atState hTcm (by decide)]; unfold b3_g_29 b3_g_28 b3_g_27
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 26) _ _ 0 96, hFradd.sp, ecm_sp_add96]
  have hx1_cm : gprAt scm' 1 = s₀.regs.SP_EL0 - 256#64 := by
    rw [gprAt_of_atState hTcm (by decide)]; unfold b3_g_29 b3_g_28
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 27) _ _ 1 0, hFradd.sp, ecm_sp_add0]
  have hx2_cm : gprAt scm' 2 = if limbBit limb (63 - rem) = 1 then 1#64 else 0#64 := by
    rw [gprAt_of_atState hTcm (by decide)]; unfold b3_g_29
    rw [getElem_setIfInBounds_eq _ (by decide), ecm_and1_val_24]
    unfold b3_g_28 b3_g_27
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    have hb' : sadd.regs.gpr[24] = limb >>> ((BitVec.ofNat 64 rem).toNat % 64) := by
      rw [← gprAt_eq_getElem (by decide)]; exact hBit_add
    rw [hb', ecm_bit_eq limb rem hrem]
  obtain ⟨nccm, scm, rccm, hAtcm, hWcm, hAcc2, hSpcm, hCScm, hAgcm⟩ :=
    call_gej_cmov good det sites.bl29 hCmov s₀ scm' (s₀.regs.SP_EL0 - 160#64) (s₀.regs.SP_EL0 - 256#64)
      (if limbBit limb (63 - rem) = 1 then 1#64 else 0#64) acc1 tmp
      (EcmAccP s₀.regs.SP_EL0 maxD) hFrcm'.walk (ecm_acc_low hPre.spGe256 hPre.spLow) (ecm_tmp_low hPre.spGe256 hPre.spLow)
      (fun _ h => ecm_accP_notAcc hPre.spGe256 hPre.spLow hPre.stackSplit h)
      (fun _ h => by rw [hFrcm'.sp]; exact ecm_accP_notScr hPre hCmovLe h)
      (fun sp hW hLR hsp => (hPre.calleePre sp hW hLR (hsp.trans hFrcm'.sp)).2.2)
      hx0_cm hx1_cm hx2_cm hAcccm' hTmpcm' scm' hAtcm' rfl
  rw [ecm_pcAt_step] at hAtcm
  have hFrcm := ecmFrame_step_call hFrcm' hWcm hSpcm hCScm hAgcm (fun _ h => ⟨untagged_of_inRange (ecm_save_low hPre.spGe256 hPre.spLow) h, ⟨untagged_of_inRange (ecm_save_low hPre.spGe256 hPre.spLow) h, Or.inl h⟩⟩)
  have hPcm  := ecm_geMemAt_of_memAgree hPcm' hAgcm (fun q hq => ⟨untagged_of_inRange hPre.pLow hq, ⟨untagged_of_inRange hPre.pLow hq, Or.inr (hPNotS q hq)⟩⟩)
  have hAff1 : acc1.toJacPt.toAff = affDouble acc.toJacPt.toAff := by rw [hmD, jacDouble_sound]
  have hAff2 : (gejCmovVal acc1 tmp (if limbBit limb (63 - rem) = 1 then 1#64 else 0#64)).toJacPt.toAff =
      if limbBit limb (63 - rem) = 1 then affAdd (affDouble acc.toJacPt.toAff) p.toAffPt else affDouble acc.toJacPt.toAff := by
    by_cases h1 : limbBit limb (63 - rem) = 1
    · simp only [h1, ↓reduceIte, gejCmovVal]; have h11 : ((1#64 &&& 1#64) == 1#64) = true := by decide
      simp only [h11, ↓reduceIte]; rw [hmAdd, hAff1]
    · simp only [h1, ↓reduceIte, gejCmovVal]; have h01 : ((0#64 &&& 1#64) == 1#64) = false := by decide
      simp only [h01, Bool.false_eq_true, ↓reduceIte]; exact hAff1
  exact ⟨nbd + ncd + nbadd + ncadd + nbcm + nccm, scm,
    (((((rbd.append rcd).append rbadd).append rcadd).append rbcm).append rccm),
    hAtcm, hFrcm, hPcm, ⟨_, hAcc2, gejCanonical_cmov hCA1 hCTmp, hAff2⟩,
    (hCScm 21 (by omega) (by omega)).trans ((hUbcm (by decide) (by decide) (by decide) (by decide)).trans hx21_add),
    (hCScm 22 (by omega) (by omega)).trans ((hUbcm (by decide) (by decide) (by decide) (by decide)).trans hLimbadd),
    (hCScm 23 (by omega) (by omega)).trans ((hUbcm (by decide) (by decide) (by decide) (by decide)).trans hShadd),
    fun q hq => (hAgcm q ⟨hq.1, ⟨hq.1, Or.inr hq.2⟩⟩).trans ((hAgbcm q hq.1).trans (hEadd q hq))⟩

private theorem ecm_limb0_run {E : Env} [FL : FieldLaw Fp]
    {α : Type} (M : AddMonoidLaw α) (embed : α → AffPt Fp) (hadd : ∀ a b, embed (M.add a b) = affAdd (embed a) (embed b))
    (good : E.Safe) (det : CodeDet E.code)
    {base rPtr pPtr kPtr gejDoublePC gejAddGePC gejCmovPC limb : BitVec 64}
    {dblStack addGeStack cmovStack : Nat}
    {dblPre : BitVec 64 → BitVec 64 → State → Prop}
    {addGePre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop}
    {cmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (sites : EcmultSites E base gejDoublePC gejAddGePC gejCmovPC)
    (hDbl  : GejDoubleCalleeContract E gejDoublePC dblStack dblPre)
    (hAdd  : GejAddGeCalleeContract E gejAddGePC addGeStack addGePre)
    (hCmov : GejCmovCalleeContract E gejCmovPC cmovStack cmovPre)
    (s₀ : State) (p : GeVal) (hCP : GeCanonical p) (point : α) (hp : embed point = p.toAffPt) (accInit : α)
    (hPre : EcmultPre E base dblStack addGeStack cmovStack dblPre addGePre cmovPre rPtr pPtr kPtr s₀)
    (rem k : Nat) (hsum : k + rem = 63) :
    ∀ (s : State) (acc : GejVal), GejCanonical acc →
      acc.toJacPt.toAff = embed (ecmultInner M point limb accInit k) →
      EcmFrame s₀ rPtr pPtr s → GeMemAt s pPtr p → GejMemAt s (s₀.regs.SP_EL0 - 160#64) acc →
      gprAt s 21 = kPtr → gprAt s 22 = limb → gprAt s 23 = BitVec.ofNat 64 rem →
      Contract E (pcAt base 18) (pcAt base 33) (fun s' => s' = s)
        (fun t => EcmFrame s₀ rPtr pPtr t ∧
          GeMemAt t pPtr p ∧
          (∃ acc' : GejVal, GejMemAt t (s₀.regs.SP_EL0 - 160#64) acc' ∧ GejCanonical acc' ∧
            acc'.toJacPt.toAff = embed (ecmultInner M point limb accInit 64)) ∧
          gprAt t 21 = kPtr ∧ MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (256 + ecmultCalleeStack dblStack addGeStack cmovStack) q) s t) := by
  induction rem generalizing k with
  | zero =>
    intro s acc hCA hAff hFr hP hAcc hx21 hLimb hSh s' hAt heq; subst s'
    obtain ⟨nb, s1, rb, hAt1, hFr1, hP1, ⟨acc1, hAcc1, hCA1, hm1⟩, hx21_1, hLimb1, hSh1, hEb⟩ :=
      ecm_limb0_body good det hCode sites hDbl hAdd hCmov s₀ s 0 (by omega) p acc hCP hCA hPre hFr hP hAcc hx21 hLimb hSh s hAt rfl
    have hS1 : atState s₀ s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)) s1 := atState_of_walk hFr1.walk
    have hCond : condHolds (⟨524274, 1⟩ : Branch.BCond.Fields).cond (b4_fl_32 base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1))) = false := by
      unfold b4_fl_32
      have hsub : (b4_g_31 base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)))[23] = 0#64 - 1#64 := by
        unfold b4_g_31; rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 30) _ _ 23 23 1 (by decide)]
        have hs' : s1.regs.gpr[(23 : BitVec 5).toNat] = BitVec.ofNat 64 0 := by rw [← gprAt_eq_getElem (by decide)]; exact hSh1
        rw [hs', ecm_sub1_zero]
      exact ecm_cmn1_ne_false (pcAt base 31) s1.regs.SP_EL0 _ 23#5 (by decide) hsub
    obtain ⟨nf, t, rf, hAtF, hTF⟩ := block4_fall E good det s₀ base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)) hCode ⟨trivial⟩ hPre.brLow32 hCond s1 hAt1 hS1
    dsimp only [atSnap, block4_out] at hTF
    have hAgf : MemAgreeOn (fun q => Untagged q) s1 t := fun q hu => by rw [el0ReadByte_of_atState hTF hu, el0ReadByte_seeReset]
    have hUf : ∀ {i : Nat} (hi : i < 31), i ≠ 23 → gprAt t i = gprAt s1 i := by
      intro i hi hne; rw [gprAt_of_atState hTF hi, gprAt_eq_getElem hi]; unfold b4_g_32 b4_g_31
      rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]
    have hk63 : k = 63 := by omega
    subst hk63
    have hAff1 : acc1.toJacPt.toAff = embed (ecmultInner M point limb accInit 64) := by
      change acc1.toJacPt.toAff = embed (if limbBit limb 63 = 1 then M.add (dbl M (ecmultInner M point limb accInit 63)) point else dbl M (ecmultInner M point limb accInit 63))
      rw [hm1, hAff]; split <;> simp only [dbl, hadd, hp, ecm_affAdd_self]
    exact ⟨nb + nf, t, rb.append rf, hAtF,
      ecmFrame_step_reg hFr1 hPre.spGe256 hPre.spLow hTF.1 hTF.2.2.1 (hUf (by decide) (by decide)) (hUf (by decide) (by decide)) (fun i hlo hhi => hUf (by omega) (by omega)) hAgf,
      ecm_geMemAt_of_memAgree hP1 hAgf (fun _ h => untagged_of_inRange hPre.pLow h),
      ⟨acc1, ecm_gejMemAt_of_memAgree hAcc1 hAgf (fun _ h => untagged_of_inRange (ecm_acc_low hPre.spGe256 hPre.spLow) h), hCA1, hAff1⟩,
      (hUf (by decide) (by decide)).trans hx21_1,
      fun q hq => (hAgf q hq.1).trans (hEb q hq)⟩
  | succ r ih =>
    intro s acc hCA hAff hFr hP hAcc hx21 hLimb hSh s' hAt heq; subst s'
    obtain ⟨nb, s1, rb, hAt1, hFr1, hP1, ⟨acc1, hAcc1, hCA1, hm1⟩, hx21_1, hLimb1, hSh1, hEb⟩ :=
      ecm_limb0_body good det hCode sites hDbl hAdd hCmov s₀ s (r + 1) (by omega) p acc hCP hCA hPre hFr hP hAcc hx21 hLimb hSh s hAt rfl
    have hS1 : atState s₀ s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)) s1 := atState_of_walk hFr1.walk
    have hsub : (b4_g_31 base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)))[23] = BitVec.ofNat 64 r := by
      unfold b4_g_31; rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 30) _ _ 23 23 1 (by decide)]
      have hs' : s1.regs.gpr[(23 : BitVec 5).toNat] = BitVec.ofNat 64 (r + 1) := by rw [← gprAt_eq_getElem (by decide)]; exact hSh1
      rw [hs', ecm_sub1_step]
    have hCond : condHolds (⟨524274, 1⟩ : Branch.BCond.Fields).cond (b4_fl_32 base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1))) = true := by
      unfold b4_fl_32
      exact ecm_cmn1_ne_true (pcAt base 31) s1.regs.SP_EL0 _ 23#5 (by decide) r (by omega) hsub
    obtain ⟨nt, s2, rt, hAt2, hTT⟩ := block4_taken E good det s₀ base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)) hCode ⟨trivial⟩ hPre.brLow32 hCond s1 hAt1 hS1
    dsimp only [atSnap, block4_out] at hTT
    have hAgt : MemAgreeOn (fun q => Untagged q) s1 s2 := fun q hu => by rw [el0ReadByte_of_atState hTT hu, el0ReadByte_seeReset]
    have hUt : ∀ {i : Nat} (hi : i < 31), i ≠ 23 → gprAt s2 i = gprAt s1 i := by
      intro i hi hne; rw [gprAt_of_atState hTT hi, gprAt_eq_getElem hi]; unfold b4_g_32 b4_g_31
      rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]
    have hFr2 := ecmFrame_step_reg hFr1 hPre.spGe256 hPre.spLow hTT.1 hTT.2.2.1 (hUt (by decide) (by decide)) (hUt (by decide) (by decide)) (fun i hlo hhi => hUt (by omega) (by omega)) hAgt
    have hP2   := ecm_geMemAt_of_memAgree hP1 hAgt (fun _ h => untagged_of_inRange hPre.pLow h)
    have hAcc2 := ecm_gejMemAt_of_memAgree hAcc1 hAgt (fun _ h => untagged_of_inRange (ecm_acc_low hPre.spGe256 hPre.spLow) h)
    have hSh2 : gprAt s2 23 = BitVec.ofNat 64 r := by
      rw [gprAt_of_atState hTT (by decide)]; unfold b4_g_32
      rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]; exact hsub
    have hAff1 : acc1.toJacPt.toAff = embed (ecmultInner M point limb accInit (k + 1)) := by
      change acc1.toJacPt.toAff = embed (if limbBit limb k = 1 then M.add (dbl M (ecmultInner M point limb accInit k)) point else dbl M (ecmultInner M point limb accInit k))
      have hk_eq : 63 - (r + 1) = k := by omega
      rw [hm1, hk_eq, hAff]; split <;> simp only [dbl, hadd, hp, ecm_affAdd_self]
    obtain ⟨nrec, t, rrec, hAtF, hFrF, hPF, hOutF, hx21_F, hErec⟩ :=
      ih (k + 1) (by omega) s2 acc1 hCA1 hAff1 hFr2 hP2 hAcc2 ((hUt (by decide) (by decide)).trans hx21_1) ((hUt (by decide) (by decide)).trans hLimb1) hSh2 s2 hAt2 rfl
    exact ⟨nb + nt + nrec, t, (rb.append rt).append rrec, hAtF, hFrF, hPF, hOutF, hx21_F, fun q hq => (hErec q hq).trans ((hAgt q hq.1).trans (hEb q hq))⟩


/-! ## Block 5 Summary (`[33 .. 35)`): Load `k.d2` & Set Shift = 63 -/

private theorem ecm_b5_off : LoadStore.LdrImmU.offset (⟨1, 2, 21, 22⟩) = 16#64 := by decide
private theorem ecm_b5_db  : IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrImmU.dsz (⟨1, 2, 21, 22⟩)) = 8 := by decide

private theorem ecm_b5_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr pPtr kPtr : BitVec 64} {dblStack addGeStack cmovStack : Nat}
    {dblPre : BitVec 64 → BitVec 64 → State → Prop}
    {addGePre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop}
    {cmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (s₀ s : State) (k : Limbs4)
    (hPre : EcmultPre E base dblStack addGeStack cmovStack dblPre addGePre cmovPre rPtr pPtr kPtr s₀)
    (hFr : EcmFrame s₀ rPtr pPtr s) (hx21 : gprAt s 21 = kPtr) (hK : FeMemAt s kPtr k) :
    Contract E (pcAt base 33) (pcAt base 35) (fun s' => s' = s)
      (fun t => EcmFrame s₀ rPtr pPtr t ∧
        gprAt t 21 = kPtr ∧ gprAt t 22 = k.d2 ∧
        gprAt t 23 = BitVec.ofNat 64 63 ∧
        MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hFr.walk
  have hg21 : g[21] = kPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hx21
  let d : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrImmU.dsz (⟨1, 2, 21, 22⟩)) * 8) :=
    k.d2.cast (by decide)
  have hOk : Block5Ok E s₀ base g sp none V d := by
    refine ⟨?_, ?_⟩
    · rw [baseOf_gpr _ _ 21#5 (by decide), show g[(21#5).toNat] = kPtr from hg21, ecm_b5_off]
      refine { low := by rw [ecm_b5_db, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hPre.kLow; omega)]; have := hPre.kLow; omega
               normal := fun j hj => by rw [ecm_b5_db] at hj; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hPre.kNormal (16 + j) (by omega)
               bytes := fun j hj => by
                 rw [ecm_b5_db] at hj
                 dsimp only [V]; rw [el0ReadByte_seeReset]
                 have hd : d.extractLsb' (8 * j) 8 = k.d2.extractLsb' (8 * j) 8 := rfl
                 rw [hd]; exact hK.2.2.1 j hj }
    · rw [baseOf_gpr _ _ 21#5 (by decide), show g[(21#5).toNat] = kPtr from hg21, ecm_b5_off, ecm_b5_db]
      exact hPre.kAl 16 (by decide)
  obtain ⟨n, t, r, hAt', hT⟩ := block5 E good det s₀ base g sp none V d hCode hOk s hAt hS
  dsimp only [atSnap, block5_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := fun q hu => by
    rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have hUnt : ∀ {i : Nat} (hi : i < 31), i ≠ 22 → i ≠ 23 → gprAt t i = gprAt s i := by
    intro i hi h1 h2; rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b5_g_35 b5_g_34
    rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]
  refine ⟨n, t, r, hAt',
    ecmFrame_step_reg hFr hPre.spGe256 hPre.spLow hT.1 hT.2.2.1
      (hUnt (by decide) (by decide) (by decide)) (hUnt (by decide) (by decide) (by decide))
      (fun i hlo hhi => hUnt (by omega) (by omega) (by omega)) hAg,
    ?_, ?_, ?_, hAg⟩
  · exact (hUnt (by decide) (by decide) (by decide)).trans hx21
  · rw [gprAt_of_atState hT (by decide)]; unfold b5_g_35 b5_g_34
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
    exact loadVal_64_id (d.cast (by decide))
  · rw [gprAt_of_atState hT (by decide)]; unfold b5_g_35
    rw [getElem_setIfInBounds_eq _ (by decide), ecm_movz_63 23 _]


/-! ## Limb 1 Loop (`[35 .. 50)`): 64 Bits -/

private theorem ecm_limb1_body {E : Env} [FL : FieldLaw Fp]
    (good : E.Safe) (det : CodeDet E.code)
    {base rPtr pPtr kPtr gejDoublePC gejAddGePC gejCmovPC limb : BitVec 64}
    {dblStack addGeStack cmovStack : Nat}
    {dblPre : BitVec 64 → BitVec 64 → State → Prop}
    {addGePre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop}
    {cmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (sites : EcmultSites E base gejDoublePC gejAddGePC gejCmovPC)
    (hDbl  : GejDoubleCalleeContract E gejDoublePC dblStack dblPre)
    (hAdd  : GejAddGeCalleeContract E gejAddGePC addGeStack addGePre)
    (hCmov : GejCmovCalleeContract E gejCmovPC cmovStack cmovPre)
    (s₀ s : State) (rem : Nat) (hrem : rem < 64) (p : GeVal) (acc : GejVal) (hCP : GeCanonical p) (hCA : GejCanonical acc)
    (hPre : EcmultPre E base dblStack addGeStack cmovStack dblPre addGePre cmovPre rPtr pPtr kPtr s₀)
    (hFr : EcmFrame s₀ rPtr pPtr s) (hP : GeMemAt s pPtr p) (hAcc : GejMemAt s (s₀.regs.SP_EL0 - 160#64) acc)
    (hx21 : gprAt s 21 = kPtr) (hLimb : gprAt s 22 = limb) (hSh : gprAt s 23 = BitVec.ofNat 64 rem) :
    Contract E (pcAt base 35) (pcAt base 47) (fun s' => s' = s)
      (fun t => EcmFrame s₀ rPtr pPtr t ∧
        GeMemAt t pPtr p ∧
        (∃ acc' : GejVal, GejMemAt t (s₀.regs.SP_EL0 - 160#64) acc' ∧ GejCanonical acc' ∧
          acc'.toJacPt.toAff = if limbBit limb (63 - rem) = 1 then affAdd (affDouble acc.toJacPt.toAff) p.toAffPt else affDouble acc.toJacPt.toAff) ∧
        gprAt t 21 = kPtr ∧ gprAt t 22 = limb ∧ gprAt t 23 = BitVec.ofNat 64 rem ∧
        MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (256 + ecmultCalleeStack dblStack addGeStack cmovStack) q) s t) := by
  intro s' hAt heq; subst s'
  let maxD := ecmultCalleeStack dblStack addGeStack cmovStack
  have hDblLe  : dblStack ≤ maxD  := Nat.le_max_left _ _
  have hAddLe  : addGeStack ≤ maxD  := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hCmovLe : cmovStack ≤ maxD := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have hPNotS : ∀ q, InRange pPtr 72 q → ¬ InStackScratch s₀.regs.SP_EL0 (256 + maxD) q := fun _ hq => ecm_ptr_notStack hPre hPre.pDisjFrame hPre.pDisjScratch hq
  -- Double: block6 + bl37
  have hSd : atState s₀ s.regs.gpr s.regs.SP_EL0 none (el0ReadByte? (seeReset s)) s := atState_of_walk hFr.walk
  obtain ⟨nbd, sd', rbd, hAtd', hTd⟩ := block6 E good det s₀ base s.regs.gpr s.regs.SP_EL0 none (el0ReadByte? (seeReset s)) hCode ⟨trivial⟩ s hAt hSd
  dsimp only [atSnap, block6_out] at hTd
  have hAgbd : MemAgreeOn (fun q => Untagged q) s sd' := fun q hu => by rw [el0ReadByte_of_atState hTd hu, el0ReadByte_seeReset]
  have hUbd : ∀ {k : Nat} (hk : k < 31), k ≠ 0 → k ≠ 1 → gprAt sd' k = gprAt s k := by
    intro k hk h0 h1; rw [gprAt_of_atState hTd hk, gprAt_eq_getElem hk]; unfold b6_g_37 b6_g_36
    rw [getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega)]
  have hFrd' := ecmFrame_step_reg hFr hPre.spGe256 hPre.spLow hTd.1 hTd.2.2.1 (hUbd (by decide) (by decide) (by decide)) (hUbd (by decide) (by decide) (by decide)) (fun k hlo hhi => hUbd (by omega) (by omega) (by omega)) hAgbd
  have hPd'   := ecm_geMemAt_of_memAgree hP hAgbd (fun _ h => untagged_of_inRange hPre.pLow h)
  have hAccd' := ecm_gejMemAt_of_memAgree hAcc hAgbd (fun _ h => untagged_of_inRange (ecm_acc_low hPre.spGe256 hPre.spLow) h)
  have hx0_d : gprAt sd' 0 = s₀.regs.SP_EL0 - 160#64 := by
    rw [gprAt_of_atState hTd (by decide)]; unfold b6_g_37 b6_g_36
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 35) _ _ 0 96, hFr.sp, ecm_sp_add96]
  have hx1_d : gprAt sd' 1 = s₀.regs.SP_EL0 - 160#64 := by
    rw [gprAt_of_atState hTd (by decide)]; unfold b6_g_37
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 36) _ _ 1 96, hFr.sp, ecm_sp_add96]
  obtain ⟨ncd, sd, rcd, hAtd, hWd, ⟨acc1, hAcc1, hCA1, hmD⟩, hSpd, hCSd, hAgd⟩ :=
    call_gej_double good det sites.bl37 hDbl s₀ sd' (s₀.regs.SP_EL0 - 160#64) (s₀.regs.SP_EL0 - 160#64) acc hCA
      (EcmAccP s₀.regs.SP_EL0 maxD) hFrd'.walk (ecm_acc_low hPre.spGe256 hPre.spLow) (ecm_acc_low hPre.spGe256 hPre.spLow)
      (fun _ h => ecm_accP_notAcc hPre.spGe256 hPre.spLow hPre.stackSplit h)
      (fun _ h => by rw [hFrd'.sp]; exact ecm_accP_notScr hPre hDblLe h)
      (fun sp hW hLR hsp => (hPre.calleePre sp hW hLR (hsp.trans hFrd'.sp)).1)
      hx0_d hx1_d hAccd' sd' hAtd' rfl
  rw [ecm_pcAt_step] at hAtd
  have hFrd := ecmFrame_step_call hFrd' hWd hSpd hCSd hAgd (fun _ h => ⟨untagged_of_inRange (ecm_save_low hPre.spGe256 hPre.spLow) h, ⟨untagged_of_inRange (ecm_save_low hPre.spGe256 hPre.spLow) h, Or.inl h⟩⟩)
  have hPd  := ecm_geMemAt_of_memAgree hPd' hAgd (fun q hq => ⟨untagged_of_inRange hPre.pLow hq, ⟨untagged_of_inRange hPre.pLow hq, Or.inr (hPNotS q hq)⟩⟩)
  have hLimbd : gprAt sd 22 = limb := (hCSd 22 (by omega) (by omega)).trans ((hUbd (by decide) (by decide) (by decide)).trans hLimb)
  have hShd : gprAt sd 23 = BitVec.ofNat 64 rem := (hCSd 23 (by omega) (by omega)).trans ((hUbd (by decide) (by decide) (by decide)).trans hSh)
  have hx21_d : gprAt sd 21 = kPtr := (hCSd 21 (by omega) (by omega)).trans ((hUbd (by decide) (by decide) (by decide)).trans hx21)
  have hEd : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (256 + maxD) q) s sd :=
    fun q hq => (hAgd q ⟨hq.1, ⟨hq.1, Or.inr hq.2⟩⟩).trans (hAgbd q hq.1)
  -- Add + lsrv: block7 + bl42
  have hSadd : atState s₀ sd.regs.gpr sd.regs.SP_EL0 none (el0ReadByte? (seeReset sd)) sd := atState_of_walk hFrd.walk
  obtain ⟨nbadd, sadd', rbadd, hAtadd', hTadd⟩ := block7 E good det s₀ base sd.regs.gpr sd.regs.SP_EL0 none (el0ReadByte? (seeReset sd)) hCode ⟨trivial⟩ sd hAtd hSadd
  dsimp only [atSnap, block7_out] at hTadd
  have hAgbadd : MemAgreeOn (fun q => Untagged q) sd sadd' := fun q hu => by rw [el0ReadByte_of_atState hTadd hu, el0ReadByte_seeReset]
  have hUbadd : ∀ {k : Nat} (hk : k < 31), k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 24 → gprAt sadd' k = gprAt sd k := by
    intro k hk h0 h1 h2 hb; rw [gprAt_of_atState hTadd hk, gprAt_eq_getElem hk]
    unfold b7_g_42 b7_g_41 b7_g_40 b7_g_39
    rw [getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by change 2 ≠ k; omega),
        getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega)]
  have hFradd' := ecmFrame_step_reg hFrd hPre.spGe256 hPre.spLow hTadd.1 hTadd.2.2.1 (hUbadd (by decide) (by decide) (by decide) (by decide) (by decide)) (hUbadd (by decide) (by decide) (by decide) (by decide) (by decide)) (fun k hlo hhi => hUbadd (by omega) (by omega) (by omega) (by omega) (by omega)) hAgbadd
  have hPadd'   := ecm_geMemAt_of_memAgree hPd hAgbadd (fun _ h => untagged_of_inRange hPre.pLow h)
  have hAccadd' := ecm_gejMemAt_of_memAgree hAcc1 hAgbadd (fun _ h => untagged_of_inRange (ecm_acc_low hPre.spGe256 hPre.spLow) h)
  have hx0_add : gprAt sadd' 0 = s₀.regs.SP_EL0 - 256#64 := by
    rw [gprAt_of_atState hTadd (by decide)]; unfold b7_g_42 b7_g_41 b7_g_40 b7_g_39
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide),
        addImm_sp_val (pcAt base 38) _ _ 0 0, hFrd.sp, ecm_sp_add0]
  have hx1_add : gprAt sadd' 1 = s₀.regs.SP_EL0 - 160#64 := by
    rw [gprAt_of_atState hTadd (by decide)]; unfold b7_g_42 b7_g_41 b7_g_40
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 39) _ _ 1 96, hFrd.sp, ecm_sp_add96]
  have hx2_add : gprAt sadd' 2 = pPtr := by
    rw [gprAt_of_atState hTadd (by decide)]; unfold b7_g_42 b7_g_41
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    generalize hgp : b7_g_40 base sd.regs.gpr sd.regs.SP_EL0 none (el0ReadByte? (seeReset sd)) = gp
    have h20' : gp[20] = pPtr := by
      rw [← hgp]; unfold b7_g_40 b7_g_39
      rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), ← gprAt_eq_getElem (by decide)]; exact hFrd.x20
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val gp 20 2 (by decide)]; exact h20'
  have hBit_add' : gprAt sadd' 24 = limb >>> ((BitVec.ofNat 64 rem).toNat % 64) := by
    rw [gprAt_of_atState hTadd (by decide)]; unfold b7_g_42
    rw [getElem_setIfInBounds_eq _ (by decide), ecm_lsrv_val 23 22 24 (by decide) (by decide)]
    unfold b7_g_41 b7_g_40 b7_g_39
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    have hL' : sd.regs.gpr[(22 : BitVec 5).toNat] = limb := by rw [← gprAt_eq_getElem (by decide)]; exact hLimbd
    have hS' : sd.regs.gpr[(23 : BitVec 5).toNat] = BitVec.ofNat 64 rem := by rw [← gprAt_eq_getElem (by decide)]; exact hShd
    rw [hL', hS']
  obtain ⟨ncadd, sadd, rcadd, hAtadd, hWadd, ⟨tmp, hTmp, hCTmp, hmAdd⟩, hSpadd, hCSadd, hAgadd⟩ :=
    call_gej_add_ge good det sites.bl42 hAdd s₀ sadd' acc1 p hCA1 hCP
      (EcmTmpP s₀.regs.SP_EL0 maxD) hFradd'.walk (ecm_acc_low hPre.spGe256 hPre.spLow) hPre.pLow (fun _ h => h.1)
      (fun _ h => ecm_tmpP_notTmp hPre.spGe256 hPre.spLow hPre.stackSplit h)
      (fun _ h => by rw [hFradd'.sp]; exact ecm_tmpP_notScr hPre hAddLe h)
      (fun sp hW hLR hsp => (hPre.calleePre sp hW hLR (hsp.trans hFradd'.sp)).2.1)
      hx0_add hx1_add hx2_add hAccadd' hPadd' sadd' hAtadd' rfl
  rw [ecm_pcAt_step] at hAtadd
  have hFradd := ecmFrame_step_call hFradd' hWadd hSpadd hCSadd hAgadd (fun _ h => ⟨untagged_of_inRange (ecm_save_low hPre.spGe256 hPre.spLow) h, Or.inr (Or.inl h)⟩)
  have hPadd   := ecm_geMemAt_of_memAgree hPadd' hAgadd (fun q hq => ⟨untagged_of_inRange hPre.pLow hq, Or.inr (Or.inr (hPNotS q hq))⟩)
  have hAccadd := ecm_gejMemAt_of_memAgree hAccadd' hAgadd (fun _ h => ⟨untagged_of_inRange (ecm_acc_low hPre.spGe256 hPre.spLow) h, Or.inl h⟩)
  have hBit_add : gprAt sadd 24 = limb >>> ((BitVec.ofNat 64 rem).toNat % 64) := (hCSadd 24 (by omega) (by omega)).trans hBit_add'
  have hLimbadd : gprAt sadd 22 = limb := (hCSadd 22 (by omega) (by omega)).trans ((hUbadd (by decide) (by decide) (by decide) (by decide) (by decide)).trans hLimbd)
  have hShadd : gprAt sadd 23 = BitVec.ofNat 64 rem := (hCSadd 23 (by omega) (by omega)).trans ((hUbadd (by decide) (by decide) (by decide) (by decide) (by decide)).trans hShd)
  have hx21_add : gprAt sadd 21 = kPtr := (hCSadd 21 (by omega) (by omega)).trans ((hUbadd (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx21_d)
  have hEadd : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (256 + maxD) q) s sadd :=
    fun q hq => (hAgadd q ⟨hq.1, Or.inr (Or.inr hq.2)⟩).trans ((hAgbadd q hq.1).trans (hEd q hq))
  -- Cmov: block8 + bl46
  have hScm : atState s₀ sadd.regs.gpr sadd.regs.SP_EL0 none (el0ReadByte? (seeReset sadd)) sadd := atState_of_walk hFradd.walk
  obtain ⟨nbcm, scm', rbcm, hAtcm', hTcm⟩ := block8 E good det s₀ base sadd.regs.gpr sadd.regs.SP_EL0 none (el0ReadByte? (seeReset sadd)) hCode ⟨trivial⟩ sadd hAtadd hScm
  dsimp only [atSnap, block8_out] at hTcm
  have hAgbcm : MemAgreeOn (fun q => Untagged q) sadd scm' := fun q hu => by rw [el0ReadByte_of_atState hTcm hu, el0ReadByte_seeReset]
  have hUbcm : ∀ {k : Nat} (hk : k < 31), k ≠ 0 → k ≠ 1 → k ≠ 2 → gprAt scm' k = gprAt sadd k := by
    intro k hk h0 h1 h2; rw [gprAt_of_atState hTcm hk, gprAt_eq_getElem hk]; unfold b8_g_46 b8_g_45 b8_g_44
    rw [getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega)]
  have hFrcm' := ecmFrame_step_reg hFradd hPre.spGe256 hPre.spLow hTcm.1 hTcm.2.2.1 (hUbcm (by decide) (by decide) (by decide) (by decide)) (hUbcm (by decide) (by decide) (by decide) (by decide)) (fun k hlo hhi => hUbcm (by omega) (by omega) (by omega) (by omega)) hAgbcm
  have hPcm'   := ecm_geMemAt_of_memAgree hPadd hAgbcm (fun _ h => untagged_of_inRange hPre.pLow h)
  have hAcccm' := ecm_gejMemAt_of_memAgree hAccadd hAgbcm (fun _ h => untagged_of_inRange (ecm_acc_low hPre.spGe256 hPre.spLow) h)
  have hTmpcm' := ecm_gejMemAt_of_memAgree hTmp hAgbcm (fun _ h => untagged_of_inRange (ecm_tmp_low hPre.spGe256 hPre.spLow) h)
  have hx0_cm : gprAt scm' 0 = s₀.regs.SP_EL0 - 160#64 := by
    rw [gprAt_of_atState hTcm (by decide)]; unfold b8_g_46 b8_g_45 b8_g_44
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 43) _ _ 0 96, hFradd.sp, ecm_sp_add96]
  have hx1_cm : gprAt scm' 1 = s₀.regs.SP_EL0 - 256#64 := by
    rw [gprAt_of_atState hTcm (by decide)]; unfold b8_g_46 b8_g_45
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 44) _ _ 1 0, hFradd.sp, ecm_sp_add0]
  have hx2_cm : gprAt scm' 2 = if limbBit limb (63 - rem) = 1 then 1#64 else 0#64 := by
    rw [gprAt_of_atState hTcm (by decide)]; unfold b8_g_46
    rw [getElem_setIfInBounds_eq _ (by decide), ecm_and1_val_24]
    unfold b8_g_45 b8_g_44
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    have hb' : sadd.regs.gpr[24] = limb >>> ((BitVec.ofNat 64 rem).toNat % 64) := by
      rw [← gprAt_eq_getElem (by decide)]; exact hBit_add
    rw [hb', ecm_bit_eq limb rem hrem]
  obtain ⟨nccm, scm, rccm, hAtcm, hWcm, hAcc2, hSpcm, hCScm, hAgcm⟩ :=
    call_gej_cmov good det sites.bl46 hCmov s₀ scm' (s₀.regs.SP_EL0 - 160#64) (s₀.regs.SP_EL0 - 256#64)
      (if limbBit limb (63 - rem) = 1 then 1#64 else 0#64) acc1 tmp
      (EcmAccP s₀.regs.SP_EL0 maxD) hFrcm'.walk (ecm_acc_low hPre.spGe256 hPre.spLow) (ecm_tmp_low hPre.spGe256 hPre.spLow)
      (fun _ h => ecm_accP_notAcc hPre.spGe256 hPre.spLow hPre.stackSplit h)
      (fun _ h => by rw [hFrcm'.sp]; exact ecm_accP_notScr hPre hCmovLe h)
      (fun sp hW hLR hsp => (hPre.calleePre sp hW hLR (hsp.trans hFrcm'.sp)).2.2)
      hx0_cm hx1_cm hx2_cm hAcccm' hTmpcm' scm' hAtcm' rfl
  rw [ecm_pcAt_step] at hAtcm
  have hFrcm := ecmFrame_step_call hFrcm' hWcm hSpcm hCScm hAgcm (fun _ h => ⟨untagged_of_inRange (ecm_save_low hPre.spGe256 hPre.spLow) h, ⟨untagged_of_inRange (ecm_save_low hPre.spGe256 hPre.spLow) h, Or.inl h⟩⟩)
  have hPcm  := ecm_geMemAt_of_memAgree hPcm' hAgcm (fun q hq => ⟨untagged_of_inRange hPre.pLow hq, ⟨untagged_of_inRange hPre.pLow hq, Or.inr (hPNotS q hq)⟩⟩)
  have hAff1 : acc1.toJacPt.toAff = affDouble acc.toJacPt.toAff := by rw [hmD, jacDouble_sound]
  have hAff2 : (gejCmovVal acc1 tmp (if limbBit limb (63 - rem) = 1 then 1#64 else 0#64)).toJacPt.toAff =
      if limbBit limb (63 - rem) = 1 then affAdd (affDouble acc.toJacPt.toAff) p.toAffPt else affDouble acc.toJacPt.toAff := by
    by_cases h1 : limbBit limb (63 - rem) = 1
    · simp only [h1, ↓reduceIte, gejCmovVal]; have h11 : ((1#64 &&& 1#64) == 1#64) = true := by decide
      simp only [h11, ↓reduceIte]; rw [hmAdd, hAff1]
    · simp only [h1, ↓reduceIte, gejCmovVal]; have h01 : ((0#64 &&& 1#64) == 1#64) = false := by decide
      simp only [h01, Bool.false_eq_true, ↓reduceIte]; exact hAff1
  exact ⟨nbd + ncd + nbadd + ncadd + nbcm + nccm, scm,
    (((((rbd.append rcd).append rbadd).append rcadd).append rbcm).append rccm),
    hAtcm, hFrcm, hPcm, ⟨_, hAcc2, gejCanonical_cmov hCA1 hCTmp, hAff2⟩,
    (hCScm 21 (by omega) (by omega)).trans ((hUbcm (by decide) (by decide) (by decide) (by decide)).trans hx21_add),
    (hCScm 22 (by omega) (by omega)).trans ((hUbcm (by decide) (by decide) (by decide) (by decide)).trans hLimbadd),
    (hCScm 23 (by omega) (by omega)).trans ((hUbcm (by decide) (by decide) (by decide) (by decide)).trans hShadd),
    fun q hq => (hAgcm q ⟨hq.1, ⟨hq.1, Or.inr hq.2⟩⟩).trans ((hAgbcm q hq.1).trans (hEadd q hq))⟩

private theorem ecm_limb1_run {E : Env} [FL : FieldLaw Fp]
    {α : Type} (M : AddMonoidLaw α) (embed : α → AffPt Fp) (hadd : ∀ a b, embed (M.add a b) = affAdd (embed a) (embed b))
    (good : E.Safe) (det : CodeDet E.code)
    {base rPtr pPtr kPtr gejDoublePC gejAddGePC gejCmovPC limb : BitVec 64}
    {dblStack addGeStack cmovStack : Nat}
    {dblPre : BitVec 64 → BitVec 64 → State → Prop}
    {addGePre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop}
    {cmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (sites : EcmultSites E base gejDoublePC gejAddGePC gejCmovPC)
    (hDbl  : GejDoubleCalleeContract E gejDoublePC dblStack dblPre)
    (hAdd  : GejAddGeCalleeContract E gejAddGePC addGeStack addGePre)
    (hCmov : GejCmovCalleeContract E gejCmovPC cmovStack cmovPre)
    (s₀ : State) (p : GeVal) (hCP : GeCanonical p) (point : α) (hp : embed point = p.toAffPt) (accInit : α)
    (hPre : EcmultPre E base dblStack addGeStack cmovStack dblPre addGePre cmovPre rPtr pPtr kPtr s₀)
    (rem k : Nat) (hsum : k + rem = 63) :
    ∀ (s : State) (acc : GejVal), GejCanonical acc →
      acc.toJacPt.toAff = embed (ecmultInner M point limb accInit k) →
      EcmFrame s₀ rPtr pPtr s → GeMemAt s pPtr p → GejMemAt s (s₀.regs.SP_EL0 - 160#64) acc →
      gprAt s 21 = kPtr → gprAt s 22 = limb → gprAt s 23 = BitVec.ofNat 64 rem →
      Contract E (pcAt base 35) (pcAt base 50) (fun s' => s' = s)
        (fun t => EcmFrame s₀ rPtr pPtr t ∧
          GeMemAt t pPtr p ∧
          (∃ acc' : GejVal, GejMemAt t (s₀.regs.SP_EL0 - 160#64) acc' ∧ GejCanonical acc' ∧
            acc'.toJacPt.toAff = embed (ecmultInner M point limb accInit 64)) ∧
          gprAt t 21 = kPtr ∧ MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (256 + ecmultCalleeStack dblStack addGeStack cmovStack) q) s t) := by
  induction rem generalizing k with
  | zero =>
    intro s acc hCA hAff hFr hP hAcc hx21 hLimb hSh s' hAt heq; subst s'
    obtain ⟨nb, s1, rb, hAt1, hFr1, hP1, ⟨acc1, hAcc1, hCA1, hm1⟩, hx21_1, hLimb1, hSh1, hEb⟩ :=
      ecm_limb1_body good det hCode sites hDbl hAdd hCmov s₀ s 0 (by omega) p acc hCP hCA hPre hFr hP hAcc hx21 hLimb hSh s hAt rfl
    have hS1 : atState s₀ s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)) s1 := atState_of_walk hFr1.walk
    have hCond : condHolds (⟨524274, 1⟩ : Branch.BCond.Fields).cond (b9_fl_49 base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1))) = false := by
      unfold b9_fl_49
      have hsub : (b9_g_48 base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)))[23] = 0#64 - 1#64 := by
        unfold b9_g_48; rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 47) _ _ 23 23 1 (by decide)]
        have hs' : s1.regs.gpr[(23 : BitVec 5).toNat] = BitVec.ofNat 64 0 := by rw [← gprAt_eq_getElem (by decide)]; exact hSh1
        rw [hs', ecm_sub1_zero]
      exact ecm_cmn1_ne_false (pcAt base 48) s1.regs.SP_EL0 _ 23#5 (by decide) hsub
    obtain ⟨nf, t, rf, hAtF, hTF⟩ := block9_fall E good det s₀ base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)) hCode ⟨trivial⟩ hPre.brLow49 hCond s1 hAt1 hS1
    dsimp only [atSnap, block9_out] at hTF
    have hAgf : MemAgreeOn (fun q => Untagged q) s1 t := fun q hu => by rw [el0ReadByte_of_atState hTF hu, el0ReadByte_seeReset]
    have hUf : ∀ {i : Nat} (hi : i < 31), i ≠ 23 → gprAt t i = gprAt s1 i := by
      intro i hi hne; rw [gprAt_of_atState hTF hi, gprAt_eq_getElem hi]; unfold b9_g_49 b9_g_48
      rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]
    have hk63 : k = 63 := by omega
    subst hk63
    have hAff1 : acc1.toJacPt.toAff = embed (ecmultInner M point limb accInit 64) := by
      change acc1.toJacPt.toAff = embed (if limbBit limb 63 = 1 then M.add (dbl M (ecmultInner M point limb accInit 63)) point else dbl M (ecmultInner M point limb accInit 63))
      rw [hm1, hAff]; split <;> simp only [dbl, hadd, hp, ecm_affAdd_self]
    exact ⟨nb + nf, t, rb.append rf, hAtF,
      ecmFrame_step_reg hFr1 hPre.spGe256 hPre.spLow hTF.1 hTF.2.2.1 (hUf (by decide) (by decide)) (hUf (by decide) (by decide)) (fun i hlo hhi => hUf (by omega) (by omega)) hAgf,
      ecm_geMemAt_of_memAgree hP1 hAgf (fun _ h => untagged_of_inRange hPre.pLow h),
      ⟨acc1, ecm_gejMemAt_of_memAgree hAcc1 hAgf (fun _ h => untagged_of_inRange (ecm_acc_low hPre.spGe256 hPre.spLow) h), hCA1, hAff1⟩,
      (hUf (by decide) (by decide)).trans hx21_1,
      fun q hq => (hAgf q hq.1).trans (hEb q hq)⟩
  | succ r ih =>
    intro s acc hCA hAff hFr hP hAcc hx21 hLimb hSh s' hAt heq; subst s'
    obtain ⟨nb, s1, rb, hAt1, hFr1, hP1, ⟨acc1, hAcc1, hCA1, hm1⟩, hx21_1, hLimb1, hSh1, hEb⟩ :=
      ecm_limb1_body good det hCode sites hDbl hAdd hCmov s₀ s (r + 1) (by omega) p acc hCP hCA hPre hFr hP hAcc hx21 hLimb hSh s hAt rfl
    have hS1 : atState s₀ s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)) s1 := atState_of_walk hFr1.walk
    have hsub : (b9_g_48 base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)))[23] = BitVec.ofNat 64 r := by
      unfold b9_g_48; rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 47) _ _ 23 23 1 (by decide)]
      have hs' : s1.regs.gpr[(23 : BitVec 5).toNat] = BitVec.ofNat 64 (r + 1) := by rw [← gprAt_eq_getElem (by decide)]; exact hSh1
      rw [hs', ecm_sub1_step]
    have hCond : condHolds (⟨524274, 1⟩ : Branch.BCond.Fields).cond (b9_fl_49 base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1))) = true := by
      unfold b9_fl_49
      exact ecm_cmn1_ne_true (pcAt base 48) s1.regs.SP_EL0 _ 23#5 (by decide) r (by omega) hsub
    obtain ⟨nt, s2, rt, hAt2, hTT⟩ := block9_taken E good det s₀ base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)) hCode ⟨trivial⟩ hPre.brLow49 hCond s1 hAt1 hS1
    dsimp only [atSnap, block9_out] at hTT
    have hAgt : MemAgreeOn (fun q => Untagged q) s1 s2 := fun q hu => by rw [el0ReadByte_of_atState hTT hu, el0ReadByte_seeReset]
    have hUt : ∀ {i : Nat} (hi : i < 31), i ≠ 23 → gprAt s2 i = gprAt s1 i := by
      intro i hi hne; rw [gprAt_of_atState hTT hi, gprAt_eq_getElem hi]; unfold b9_g_49 b9_g_48
      rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]
    have hFr2 := ecmFrame_step_reg hFr1 hPre.spGe256 hPre.spLow hTT.1 hTT.2.2.1 (hUt (by decide) (by decide)) (hUt (by decide) (by decide)) (fun i hlo hhi => hUt (by omega) (by omega)) hAgt
    have hP2   := ecm_geMemAt_of_memAgree hP1 hAgt (fun _ h => untagged_of_inRange hPre.pLow h)
    have hAcc2 := ecm_gejMemAt_of_memAgree hAcc1 hAgt (fun _ h => untagged_of_inRange (ecm_acc_low hPre.spGe256 hPre.spLow) h)
    have hSh2 : gprAt s2 23 = BitVec.ofNat 64 r := by
      rw [gprAt_of_atState hTT (by decide)]; unfold b9_g_49
      rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]; exact hsub
    have hAff1 : acc1.toJacPt.toAff = embed (ecmultInner M point limb accInit (k + 1)) := by
      change acc1.toJacPt.toAff = embed (if limbBit limb k = 1 then M.add (dbl M (ecmultInner M point limb accInit k)) point else dbl M (ecmultInner M point limb accInit k))
      have hk_eq : 63 - (r + 1) = k := by omega
      rw [hm1, hk_eq, hAff]; split <;> simp only [dbl, hadd, hp, ecm_affAdd_self]
    obtain ⟨nrec, t, rrec, hAtF, hFrF, hPF, hOutF, hx21_F, hErec⟩ :=
      ih (k + 1) (by omega) s2 acc1 hCA1 hAff1 hFr2 hP2 hAcc2 ((hUt (by decide) (by decide)).trans hx21_1) ((hUt (by decide) (by decide)).trans hLimb1) hSh2 s2 hAt2 rfl
    exact ⟨nb + nt + nrec, t, (rb.append rt).append rrec, hAtF, hFrF, hPF, hOutF, hx21_F, fun q hq => (hErec q hq).trans ((hAgt q hq.1).trans (hEb q hq))⟩


/-! ## Block 10 Summary (`[50 .. 52)`): Load `k.d1` & Set Shift = 63 -/

private theorem ecm_b10_off : LoadStore.LdrImmU.offset (⟨1, 1, 21, 22⟩) = 8#64 := by decide
private theorem ecm_b10_db  : IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrImmU.dsz (⟨1, 1, 21, 22⟩)) = 8 := by decide

private theorem ecm_b10_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr pPtr kPtr : BitVec 64} {dblStack addGeStack cmovStack : Nat}
    {dblPre : BitVec 64 → BitVec 64 → State → Prop}
    {addGePre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop}
    {cmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (s₀ s : State) (k : Limbs4)
    (hPre : EcmultPre E base dblStack addGeStack cmovStack dblPre addGePre cmovPre rPtr pPtr kPtr s₀)
    (hFr : EcmFrame s₀ rPtr pPtr s) (hx21 : gprAt s 21 = kPtr) (hK : FeMemAt s kPtr k) :
    Contract E (pcAt base 50) (pcAt base 52) (fun s' => s' = s)
      (fun t => EcmFrame s₀ rPtr pPtr t ∧
        gprAt t 21 = kPtr ∧ gprAt t 22 = k.d1 ∧
        gprAt t 23 = BitVec.ofNat 64 63 ∧
        MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hFr.walk
  have hg21 : g[21] = kPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hx21
  let d : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrImmU.dsz (⟨1, 1, 21, 22⟩)) * 8) :=
    k.d1.cast (by decide)
  have hOk : Block10Ok E s₀ base g sp none V d := by
    refine ⟨?_, ?_⟩
    · rw [baseOf_gpr _ _ 21#5 (by decide), show g[(21#5).toNat] = kPtr from hg21, ecm_b10_off]
      refine { low := by rw [ecm_b10_db, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hPre.kLow; omega)]; have := hPre.kLow; omega
               normal := fun j hj => by rw [ecm_b10_db] at hj; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hPre.kNormal (8 + j) (by omega)
               bytes := fun j hj => by
                 rw [ecm_b10_db] at hj
                 dsimp only [V]; rw [el0ReadByte_seeReset]
                 have hd : d.extractLsb' (8 * j) 8 = k.d1.extractLsb' (8 * j) 8 := rfl
                 rw [hd]; exact hK.2.1 j hj }
    · rw [baseOf_gpr _ _ 21#5 (by decide), show g[(21#5).toNat] = kPtr from hg21, ecm_b10_off, ecm_b10_db]
      exact hPre.kAl 8 (by decide)
  obtain ⟨n, t, r, hAt', hT⟩ := block10 E good det s₀ base g sp none V d hCode hOk s hAt hS
  dsimp only [atSnap, block10_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := fun q hu => by
    rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have hUnt : ∀ {i : Nat} (hi : i < 31), i ≠ 22 → i ≠ 23 → gprAt t i = gprAt s i := by
    intro i hi h1 h2; rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b10_g_52 b10_g_51
    rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]
  refine ⟨n, t, r, hAt',
    ecmFrame_step_reg hFr hPre.spGe256 hPre.spLow hT.1 hT.2.2.1
      (hUnt (by decide) (by decide) (by decide)) (hUnt (by decide) (by decide) (by decide))
      (fun i hlo hhi => hUnt (by omega) (by omega) (by omega)) hAg,
    ?_, ?_, ?_, hAg⟩
  · exact (hUnt (by decide) (by decide) (by decide)).trans hx21
  · rw [gprAt_of_atState hT (by decide)]; unfold b10_g_52 b10_g_51
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
    exact loadVal_64_id (d.cast (by decide))
  · rw [gprAt_of_atState hT (by decide)]; unfold b10_g_52
    rw [getElem_setIfInBounds_eq _ (by decide), ecm_movz_63 23 _]


/-! ## Limb 2 Loop (`[52 .. 67)`): 64 Bits -/

private theorem ecm_limb2_body {E : Env} [FL : FieldLaw Fp]
    (good : E.Safe) (det : CodeDet E.code)
    {base rPtr pPtr kPtr gejDoublePC gejAddGePC gejCmovPC limb : BitVec 64}
    {dblStack addGeStack cmovStack : Nat}
    {dblPre : BitVec 64 → BitVec 64 → State → Prop}
    {addGePre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop}
    {cmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (sites : EcmultSites E base gejDoublePC gejAddGePC gejCmovPC)
    (hDbl  : GejDoubleCalleeContract E gejDoublePC dblStack dblPre)
    (hAdd  : GejAddGeCalleeContract E gejAddGePC addGeStack addGePre)
    (hCmov : GejCmovCalleeContract E gejCmovPC cmovStack cmovPre)
    (s₀ s : State) (rem : Nat) (hrem : rem < 64) (p : GeVal) (acc : GejVal) (hCP : GeCanonical p) (hCA : GejCanonical acc)
    (hPre : EcmultPre E base dblStack addGeStack cmovStack dblPre addGePre cmovPre rPtr pPtr kPtr s₀)
    (hFr : EcmFrame s₀ rPtr pPtr s) (hP : GeMemAt s pPtr p) (hAcc : GejMemAt s (s₀.regs.SP_EL0 - 160#64) acc)
    (hx21 : gprAt s 21 = kPtr) (hLimb : gprAt s 22 = limb) (hSh : gprAt s 23 = BitVec.ofNat 64 rem) :
    Contract E (pcAt base 52) (pcAt base 64) (fun s' => s' = s)
      (fun t => EcmFrame s₀ rPtr pPtr t ∧
        GeMemAt t pPtr p ∧
        (∃ acc' : GejVal, GejMemAt t (s₀.regs.SP_EL0 - 160#64) acc' ∧ GejCanonical acc' ∧
          acc'.toJacPt.toAff = if limbBit limb (63 - rem) = 1 then affAdd (affDouble acc.toJacPt.toAff) p.toAffPt else affDouble acc.toJacPt.toAff) ∧
        gprAt t 21 = kPtr ∧ gprAt t 22 = limb ∧ gprAt t 23 = BitVec.ofNat 64 rem ∧
        MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (256 + ecmultCalleeStack dblStack addGeStack cmovStack) q) s t) := by
  intro s' hAt heq; subst s'
  let maxD := ecmultCalleeStack dblStack addGeStack cmovStack
  have hDblLe  : dblStack ≤ maxD  := Nat.le_max_left _ _
  have hAddLe  : addGeStack ≤ maxD  := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hCmovLe : cmovStack ≤ maxD := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have hPNotS : ∀ q, InRange pPtr 72 q → ¬ InStackScratch s₀.regs.SP_EL0 (256 + maxD) q := fun _ hq => ecm_ptr_notStack hPre hPre.pDisjFrame hPre.pDisjScratch hq
  -- Double: block11 + bl54
  have hSd : atState s₀ s.regs.gpr s.regs.SP_EL0 none (el0ReadByte? (seeReset s)) s := atState_of_walk hFr.walk
  obtain ⟨nbd, sd', rbd, hAtd', hTd⟩ := block11 E good det s₀ base s.regs.gpr s.regs.SP_EL0 none (el0ReadByte? (seeReset s)) hCode ⟨trivial⟩ s hAt hSd
  dsimp only [atSnap, block11_out] at hTd
  have hAgbd : MemAgreeOn (fun q => Untagged q) s sd' := fun q hu => by rw [el0ReadByte_of_atState hTd hu, el0ReadByte_seeReset]
  have hUbd : ∀ {k : Nat} (hk : k < 31), k ≠ 0 → k ≠ 1 → gprAt sd' k = gprAt s k := by
    intro k hk h0 h1; rw [gprAt_of_atState hTd hk, gprAt_eq_getElem hk]; unfold b11_g_54 b11_g_53
    rw [getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega)]
  have hFrd' := ecmFrame_step_reg hFr hPre.spGe256 hPre.spLow hTd.1 hTd.2.2.1 (hUbd (by decide) (by decide) (by decide)) (hUbd (by decide) (by decide) (by decide)) (fun k hlo hhi => hUbd (by omega) (by omega) (by omega)) hAgbd
  have hPd'   := ecm_geMemAt_of_memAgree hP hAgbd (fun _ h => untagged_of_inRange hPre.pLow h)
  have hAccd' := ecm_gejMemAt_of_memAgree hAcc hAgbd (fun _ h => untagged_of_inRange (ecm_acc_low hPre.spGe256 hPre.spLow) h)
  have hx0_d : gprAt sd' 0 = s₀.regs.SP_EL0 - 160#64 := by
    rw [gprAt_of_atState hTd (by decide)]; unfold b11_g_54 b11_g_53
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 52) _ _ 0 96, hFr.sp, ecm_sp_add96]
  have hx1_d : gprAt sd' 1 = s₀.regs.SP_EL0 - 160#64 := by
    rw [gprAt_of_atState hTd (by decide)]; unfold b11_g_54
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 53) _ _ 1 96, hFr.sp, ecm_sp_add96]
  obtain ⟨ncd, sd, rcd, hAtd, hWd, ⟨acc1, hAcc1, hCA1, hmD⟩, hSpd, hCSd, hAgd⟩ :=
    call_gej_double good det sites.bl54 hDbl s₀ sd' (s₀.regs.SP_EL0 - 160#64) (s₀.regs.SP_EL0 - 160#64) acc hCA
      (EcmAccP s₀.regs.SP_EL0 maxD) hFrd'.walk (ecm_acc_low hPre.spGe256 hPre.spLow) (ecm_acc_low hPre.spGe256 hPre.spLow)
      (fun _ h => ecm_accP_notAcc hPre.spGe256 hPre.spLow hPre.stackSplit h)
      (fun _ h => by rw [hFrd'.sp]; exact ecm_accP_notScr hPre hDblLe h)
      (fun sp hW hLR hsp => (hPre.calleePre sp hW hLR (hsp.trans hFrd'.sp)).1)
      hx0_d hx1_d hAccd' sd' hAtd' rfl
  rw [ecm_pcAt_step] at hAtd
  have hFrd := ecmFrame_step_call hFrd' hWd hSpd hCSd hAgd (fun _ h => ⟨untagged_of_inRange (ecm_save_low hPre.spGe256 hPre.spLow) h, ⟨untagged_of_inRange (ecm_save_low hPre.spGe256 hPre.spLow) h, Or.inl h⟩⟩)
  have hPd  := ecm_geMemAt_of_memAgree hPd' hAgd (fun q hq => ⟨untagged_of_inRange hPre.pLow hq, ⟨untagged_of_inRange hPre.pLow hq, Or.inr (hPNotS q hq)⟩⟩)
  have hLimbd : gprAt sd 22 = limb := (hCSd 22 (by omega) (by omega)).trans ((hUbd (by decide) (by decide) (by decide)).trans hLimb)
  have hShd : gprAt sd 23 = BitVec.ofNat 64 rem := (hCSd 23 (by omega) (by omega)).trans ((hUbd (by decide) (by decide) (by decide)).trans hSh)
  have hx21_d : gprAt sd 21 = kPtr := (hCSd 21 (by omega) (by omega)).trans ((hUbd (by decide) (by decide) (by decide)).trans hx21)
  have hEd : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (256 + maxD) q) s sd :=
    fun q hq => (hAgd q ⟨hq.1, ⟨hq.1, Or.inr hq.2⟩⟩).trans (hAgbd q hq.1)
  -- Add + lsrv: block12 + bl59
  have hSadd : atState s₀ sd.regs.gpr sd.regs.SP_EL0 none (el0ReadByte? (seeReset sd)) sd := atState_of_walk hFrd.walk
  obtain ⟨nbadd, sadd', rbadd, hAtadd', hTadd⟩ := block12 E good det s₀ base sd.regs.gpr sd.regs.SP_EL0 none (el0ReadByte? (seeReset sd)) hCode ⟨trivial⟩ sd hAtd hSadd
  dsimp only [atSnap, block12_out] at hTadd
  have hAgbadd : MemAgreeOn (fun q => Untagged q) sd sadd' := fun q hu => by rw [el0ReadByte_of_atState hTadd hu, el0ReadByte_seeReset]
  have hUbadd : ∀ {k : Nat} (hk : k < 31), k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 24 → gprAt sadd' k = gprAt sd k := by
    intro k hk h0 h1 h2 hb; rw [gprAt_of_atState hTadd hk, gprAt_eq_getElem hk]
    unfold b12_g_59 b12_g_58 b12_g_57 b12_g_56
    rw [getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by change 2 ≠ k; omega),
        getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega)]
  have hFradd' := ecmFrame_step_reg hFrd hPre.spGe256 hPre.spLow hTadd.1 hTadd.2.2.1 (hUbadd (by decide) (by decide) (by decide) (by decide) (by decide)) (hUbadd (by decide) (by decide) (by decide) (by decide) (by decide)) (fun k hlo hhi => hUbadd (by omega) (by omega) (by omega) (by omega) (by omega)) hAgbadd
  have hPadd'   := ecm_geMemAt_of_memAgree hPd hAgbadd (fun _ h => untagged_of_inRange hPre.pLow h)
  have hAccadd' := ecm_gejMemAt_of_memAgree hAcc1 hAgbadd (fun _ h => untagged_of_inRange (ecm_acc_low hPre.spGe256 hPre.spLow) h)
  have hx0_add : gprAt sadd' 0 = s₀.regs.SP_EL0 - 256#64 := by
    rw [gprAt_of_atState hTadd (by decide)]; unfold b12_g_59 b12_g_58 b12_g_57 b12_g_56
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide),
        addImm_sp_val (pcAt base 55) _ _ 0 0, hFrd.sp, ecm_sp_add0]
  have hx1_add : gprAt sadd' 1 = s₀.regs.SP_EL0 - 160#64 := by
    rw [gprAt_of_atState hTadd (by decide)]; unfold b12_g_59 b12_g_58 b12_g_57
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 56) _ _ 1 96, hFrd.sp, ecm_sp_add96]
  have hx2_add : gprAt sadd' 2 = pPtr := by
    rw [gprAt_of_atState hTadd (by decide)]; unfold b12_g_59 b12_g_58
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    generalize hgp : b12_g_57 base sd.regs.gpr sd.regs.SP_EL0 none (el0ReadByte? (seeReset sd)) = gp
    have h20' : gp[20] = pPtr := by
      rw [← hgp]; unfold b12_g_57 b12_g_56
      rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), ← gprAt_eq_getElem (by decide)]; exact hFrd.x20
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val gp 20 2 (by decide)]; exact h20'
  have hBit_add' : gprAt sadd' 24 = limb >>> ((BitVec.ofNat 64 rem).toNat % 64) := by
    rw [gprAt_of_atState hTadd (by decide)]; unfold b12_g_59
    rw [getElem_setIfInBounds_eq _ (by decide), ecm_lsrv_val 23 22 24 (by decide) (by decide)]
    unfold b12_g_58 b12_g_57 b12_g_56
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    have hL' : sd.regs.gpr[(22 : BitVec 5).toNat] = limb := by rw [← gprAt_eq_getElem (by decide)]; exact hLimbd
    have hS' : sd.regs.gpr[(23 : BitVec 5).toNat] = BitVec.ofNat 64 rem := by rw [← gprAt_eq_getElem (by decide)]; exact hShd
    rw [hL', hS']
  obtain ⟨ncadd, sadd, rcadd, hAtadd, hWadd, ⟨tmp, hTmp, hCTmp, hmAdd⟩, hSpadd, hCSadd, hAgadd⟩ :=
    call_gej_add_ge good det sites.bl59 hAdd s₀ sadd' acc1 p hCA1 hCP
      (EcmTmpP s₀.regs.SP_EL0 maxD) hFradd'.walk (ecm_acc_low hPre.spGe256 hPre.spLow) hPre.pLow (fun _ h => h.1)
      (fun _ h => ecm_tmpP_notTmp hPre.spGe256 hPre.spLow hPre.stackSplit h)
      (fun _ h => by rw [hFradd'.sp]; exact ecm_tmpP_notScr hPre hAddLe h)
      (fun sp hW hLR hsp => (hPre.calleePre sp hW hLR (hsp.trans hFradd'.sp)).2.1)
      hx0_add hx1_add hx2_add hAccadd' hPadd' sadd' hAtadd' rfl
  rw [ecm_pcAt_step] at hAtadd
  have hFradd := ecmFrame_step_call hFradd' hWadd hSpadd hCSadd hAgadd (fun _ h => ⟨untagged_of_inRange (ecm_save_low hPre.spGe256 hPre.spLow) h, Or.inr (Or.inl h)⟩)
  have hPadd   := ecm_geMemAt_of_memAgree hPadd' hAgadd (fun q hq => ⟨untagged_of_inRange hPre.pLow hq, Or.inr (Or.inr (hPNotS q hq))⟩)
  have hAccadd := ecm_gejMemAt_of_memAgree hAccadd' hAgadd (fun _ h => ⟨untagged_of_inRange (ecm_acc_low hPre.spGe256 hPre.spLow) h, Or.inl h⟩)
  have hBit_add : gprAt sadd 24 = limb >>> ((BitVec.ofNat 64 rem).toNat % 64) := (hCSadd 24 (by omega) (by omega)).trans hBit_add'
  have hLimbadd : gprAt sadd 22 = limb := (hCSadd 22 (by omega) (by omega)).trans ((hUbadd (by decide) (by decide) (by decide) (by decide) (by decide)).trans hLimbd)
  have hShadd : gprAt sadd 23 = BitVec.ofNat 64 rem := (hCSadd 23 (by omega) (by omega)).trans ((hUbadd (by decide) (by decide) (by decide) (by decide) (by decide)).trans hShd)
  have hx21_add : gprAt sadd 21 = kPtr := (hCSadd 21 (by omega) (by omega)).trans ((hUbadd (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx21_d)
  have hEadd : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (256 + maxD) q) s sadd :=
    fun q hq => (hAgadd q ⟨hq.1, Or.inr (Or.inr hq.2)⟩).trans ((hAgbadd q hq.1).trans (hEd q hq))
  -- Cmov: block13 + bl63
  have hScm : atState s₀ sadd.regs.gpr sadd.regs.SP_EL0 none (el0ReadByte? (seeReset sadd)) sadd := atState_of_walk hFradd.walk
  obtain ⟨nbcm, scm', rbcm, hAtcm', hTcm⟩ := block13 E good det s₀ base sadd.regs.gpr sadd.regs.SP_EL0 none (el0ReadByte? (seeReset sadd)) hCode ⟨trivial⟩ sadd hAtadd hScm
  dsimp only [atSnap, block13_out] at hTcm
  have hAgbcm : MemAgreeOn (fun q => Untagged q) sadd scm' := fun q hu => by rw [el0ReadByte_of_atState hTcm hu, el0ReadByte_seeReset]
  have hUbcm : ∀ {k : Nat} (hk : k < 31), k ≠ 0 → k ≠ 1 → k ≠ 2 → gprAt scm' k = gprAt sadd k := by
    intro k hk h0 h1 h2; rw [gprAt_of_atState hTcm hk, gprAt_eq_getElem hk]; unfold b13_g_63 b13_g_62 b13_g_61
    rw [getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega)]
  have hFrcm' := ecmFrame_step_reg hFradd hPre.spGe256 hPre.spLow hTcm.1 hTcm.2.2.1 (hUbcm (by decide) (by decide) (by decide) (by decide)) (hUbcm (by decide) (by decide) (by decide) (by decide)) (fun k hlo hhi => hUbcm (by omega) (by omega) (by omega) (by omega)) hAgbcm
  have hPcm'   := ecm_geMemAt_of_memAgree hPadd hAgbcm (fun _ h => untagged_of_inRange hPre.pLow h)
  have hAcccm' := ecm_gejMemAt_of_memAgree hAccadd hAgbcm (fun _ h => untagged_of_inRange (ecm_acc_low hPre.spGe256 hPre.spLow) h)
  have hTmpcm' := ecm_gejMemAt_of_memAgree hTmp hAgbcm (fun _ h => untagged_of_inRange (ecm_tmp_low hPre.spGe256 hPre.spLow) h)
  have hx0_cm : gprAt scm' 0 = s₀.regs.SP_EL0 - 160#64 := by
    rw [gprAt_of_atState hTcm (by decide)]; unfold b13_g_63 b13_g_62 b13_g_61
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 60) _ _ 0 96, hFradd.sp, ecm_sp_add96]
  have hx1_cm : gprAt scm' 1 = s₀.regs.SP_EL0 - 256#64 := by
    rw [gprAt_of_atState hTcm (by decide)]; unfold b13_g_63 b13_g_62
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 61) _ _ 1 0, hFradd.sp, ecm_sp_add0]
  have hx2_cm : gprAt scm' 2 = if limbBit limb (63 - rem) = 1 then 1#64 else 0#64 := by
    rw [gprAt_of_atState hTcm (by decide)]; unfold b13_g_63
    rw [getElem_setIfInBounds_eq _ (by decide), ecm_and1_val_24]
    unfold b13_g_62 b13_g_61
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    have hb' : sadd.regs.gpr[24] = limb >>> ((BitVec.ofNat 64 rem).toNat % 64) := by
      rw [← gprAt_eq_getElem (by decide)]; exact hBit_add
    rw [hb', ecm_bit_eq limb rem hrem]
  obtain ⟨nccm, scm, rccm, hAtcm, hWcm, hAcc2, hSpcm, hCScm, hAgcm⟩ :=
    call_gej_cmov good det sites.bl63 hCmov s₀ scm' (s₀.regs.SP_EL0 - 160#64) (s₀.regs.SP_EL0 - 256#64)
      (if limbBit limb (63 - rem) = 1 then 1#64 else 0#64) acc1 tmp
      (EcmAccP s₀.regs.SP_EL0 maxD) hFrcm'.walk (ecm_acc_low hPre.spGe256 hPre.spLow) (ecm_tmp_low hPre.spGe256 hPre.spLow)
      (fun _ h => ecm_accP_notAcc hPre.spGe256 hPre.spLow hPre.stackSplit h)
      (fun _ h => by rw [hFrcm'.sp]; exact ecm_accP_notScr hPre hCmovLe h)
      (fun sp hW hLR hsp => (hPre.calleePre sp hW hLR (hsp.trans hFrcm'.sp)).2.2)
      hx0_cm hx1_cm hx2_cm hAcccm' hTmpcm' scm' hAtcm' rfl
  rw [ecm_pcAt_step] at hAtcm
  have hFrcm := ecmFrame_step_call hFrcm' hWcm hSpcm hCScm hAgcm (fun _ h => ⟨untagged_of_inRange (ecm_save_low hPre.spGe256 hPre.spLow) h, ⟨untagged_of_inRange (ecm_save_low hPre.spGe256 hPre.spLow) h, Or.inl h⟩⟩)
  have hPcm  := ecm_geMemAt_of_memAgree hPcm' hAgcm (fun q hq => ⟨untagged_of_inRange hPre.pLow hq, ⟨untagged_of_inRange hPre.pLow hq, Or.inr (hPNotS q hq)⟩⟩)
  have hAff1 : acc1.toJacPt.toAff = affDouble acc.toJacPt.toAff := by rw [hmD, jacDouble_sound]
  have hAff2 : (gejCmovVal acc1 tmp (if limbBit limb (63 - rem) = 1 then 1#64 else 0#64)).toJacPt.toAff =
      if limbBit limb (63 - rem) = 1 then affAdd (affDouble acc.toJacPt.toAff) p.toAffPt else affDouble acc.toJacPt.toAff := by
    by_cases h1 : limbBit limb (63 - rem) = 1
    · simp only [h1, ↓reduceIte, gejCmovVal]; have h11 : ((1#64 &&& 1#64) == 1#64) = true := by decide
      simp only [h11, ↓reduceIte]; rw [hmAdd, hAff1]
    · simp only [h1, ↓reduceIte, gejCmovVal]; have h01 : ((0#64 &&& 1#64) == 1#64) = false := by decide
      simp only [h01, Bool.false_eq_true, ↓reduceIte]; exact hAff1
  exact ⟨nbd + ncd + nbadd + ncadd + nbcm + nccm, scm,
    (((((rbd.append rcd).append rbadd).append rcadd).append rbcm).append rccm),
    hAtcm, hFrcm, hPcm, ⟨_, hAcc2, gejCanonical_cmov hCA1 hCTmp, hAff2⟩,
    (hCScm 21 (by omega) (by omega)).trans ((hUbcm (by decide) (by decide) (by decide) (by decide)).trans hx21_add),
    (hCScm 22 (by omega) (by omega)).trans ((hUbcm (by decide) (by decide) (by decide) (by decide)).trans hLimbadd),
    (hCScm 23 (by omega) (by omega)).trans ((hUbcm (by decide) (by decide) (by decide) (by decide)).trans hShadd),
    fun q hq => (hAgcm q ⟨hq.1, ⟨hq.1, Or.inr hq.2⟩⟩).trans ((hAgbcm q hq.1).trans (hEadd q hq))⟩

private theorem ecm_limb2_run {E : Env} [FL : FieldLaw Fp]
    {α : Type} (M : AddMonoidLaw α) (embed : α → AffPt Fp) (hadd : ∀ a b, embed (M.add a b) = affAdd (embed a) (embed b))
    (good : E.Safe) (det : CodeDet E.code)
    {base rPtr pPtr kPtr gejDoublePC gejAddGePC gejCmovPC limb : BitVec 64}
    {dblStack addGeStack cmovStack : Nat}
    {dblPre : BitVec 64 → BitVec 64 → State → Prop}
    {addGePre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop}
    {cmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (sites : EcmultSites E base gejDoublePC gejAddGePC gejCmovPC)
    (hDbl  : GejDoubleCalleeContract E gejDoublePC dblStack dblPre)
    (hAdd  : GejAddGeCalleeContract E gejAddGePC addGeStack addGePre)
    (hCmov : GejCmovCalleeContract E gejCmovPC cmovStack cmovPre)
    (s₀ : State) (p : GeVal) (hCP : GeCanonical p) (point : α) (hp : embed point = p.toAffPt) (accInit : α)
    (hPre : EcmultPre E base dblStack addGeStack cmovStack dblPre addGePre cmovPre rPtr pPtr kPtr s₀)
    (rem k : Nat) (hsum : k + rem = 63) :
    ∀ (s : State) (acc : GejVal), GejCanonical acc →
      acc.toJacPt.toAff = embed (ecmultInner M point limb accInit k) →
      EcmFrame s₀ rPtr pPtr s → GeMemAt s pPtr p → GejMemAt s (s₀.regs.SP_EL0 - 160#64) acc →
      gprAt s 21 = kPtr → gprAt s 22 = limb → gprAt s 23 = BitVec.ofNat 64 rem →
      Contract E (pcAt base 52) (pcAt base 67) (fun s' => s' = s)
        (fun t => EcmFrame s₀ rPtr pPtr t ∧
          GeMemAt t pPtr p ∧
          (∃ acc' : GejVal, GejMemAt t (s₀.regs.SP_EL0 - 160#64) acc' ∧ GejCanonical acc' ∧
            acc'.toJacPt.toAff = embed (ecmultInner M point limb accInit 64)) ∧
          gprAt t 21 = kPtr ∧ MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (256 + ecmultCalleeStack dblStack addGeStack cmovStack) q) s t) := by
  induction rem generalizing k with
  | zero =>
    intro s acc hCA hAff hFr hP hAcc hx21 hLimb hSh s' hAt heq; subst s'
    obtain ⟨nb, s1, rb, hAt1, hFr1, hP1, ⟨acc1, hAcc1, hCA1, hm1⟩, hx21_1, hLimb1, hSh1, hEb⟩ :=
      ecm_limb2_body good det hCode sites hDbl hAdd hCmov s₀ s 0 (by omega) p acc hCP hCA hPre hFr hP hAcc hx21 hLimb hSh s hAt rfl
    have hS1 : atState s₀ s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)) s1 := atState_of_walk hFr1.walk
    have hCond : condHolds (⟨524274, 1⟩ : Branch.BCond.Fields).cond (b14_fl_66 base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1))) = false := by
      unfold b14_fl_66
      have hsub : (b14_g_65 base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)))[23] = 0#64 - 1#64 := by
        unfold b14_g_65; rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 64) _ _ 23 23 1 (by decide)]
        have hs' : s1.regs.gpr[(23 : BitVec 5).toNat] = BitVec.ofNat 64 0 := by rw [← gprAt_eq_getElem (by decide)]; exact hSh1
        rw [hs', ecm_sub1_zero]
      exact ecm_cmn1_ne_false (pcAt base 65) s1.regs.SP_EL0 _ 23#5 (by decide) hsub
    obtain ⟨nf, t, rf, hAtF, hTF⟩ := block14_fall E good det s₀ base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)) hCode ⟨trivial⟩ hPre.brLow66 hCond s1 hAt1 hS1
    dsimp only [atSnap, block14_out] at hTF
    have hAgf : MemAgreeOn (fun q => Untagged q) s1 t := fun q hu => by rw [el0ReadByte_of_atState hTF hu, el0ReadByte_seeReset]
    have hUf : ∀ {i : Nat} (hi : i < 31), i ≠ 23 → gprAt t i = gprAt s1 i := by
      intro i hi hne; rw [gprAt_of_atState hTF hi, gprAt_eq_getElem hi]; unfold b14_g_66 b14_g_65
      rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]
    have hk63 : k = 63 := by omega
    subst hk63
    have hAff1 : acc1.toJacPt.toAff = embed (ecmultInner M point limb accInit 64) := by
      change acc1.toJacPt.toAff = embed (if limbBit limb 63 = 1 then M.add (dbl M (ecmultInner M point limb accInit 63)) point else dbl M (ecmultInner M point limb accInit 63))
      rw [hm1, hAff]; split <;> simp only [dbl, hadd, hp, ecm_affAdd_self]
    exact ⟨nb + nf, t, rb.append rf, hAtF,
      ecmFrame_step_reg hFr1 hPre.spGe256 hPre.spLow hTF.1 hTF.2.2.1 (hUf (by decide) (by decide)) (hUf (by decide) (by decide)) (fun i hlo hhi => hUf (by omega) (by omega)) hAgf,
      ecm_geMemAt_of_memAgree hP1 hAgf (fun _ h => untagged_of_inRange hPre.pLow h),
      ⟨acc1, ecm_gejMemAt_of_memAgree hAcc1 hAgf (fun _ h => untagged_of_inRange (ecm_acc_low hPre.spGe256 hPre.spLow) h), hCA1, hAff1⟩,
      (hUf (by decide) (by decide)).trans hx21_1,
      fun q hq => (hAgf q hq.1).trans (hEb q hq)⟩
  | succ r ih =>
    intro s acc hCA hAff hFr hP hAcc hx21 hLimb hSh s' hAt heq; subst s'
    obtain ⟨nb, s1, rb, hAt1, hFr1, hP1, ⟨acc1, hAcc1, hCA1, hm1⟩, hx21_1, hLimb1, hSh1, hEb⟩ :=
      ecm_limb2_body good det hCode sites hDbl hAdd hCmov s₀ s (r + 1) (by omega) p acc hCP hCA hPre hFr hP hAcc hx21 hLimb hSh s hAt rfl
    have hS1 : atState s₀ s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)) s1 := atState_of_walk hFr1.walk
    have hsub : (b14_g_65 base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)))[23] = BitVec.ofNat 64 r := by
      unfold b14_g_65; rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 64) _ _ 23 23 1 (by decide)]
      have hs' : s1.regs.gpr[(23 : BitVec 5).toNat] = BitVec.ofNat 64 (r + 1) := by rw [← gprAt_eq_getElem (by decide)]; exact hSh1
      rw [hs', ecm_sub1_step]
    have hCond : condHolds (⟨524274, 1⟩ : Branch.BCond.Fields).cond (b14_fl_66 base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1))) = true := by
      unfold b14_fl_66
      exact ecm_cmn1_ne_true (pcAt base 65) s1.regs.SP_EL0 _ 23#5 (by decide) r (by omega) hsub
    obtain ⟨nt, s2, rt, hAt2, hTT⟩ := block14_taken E good det s₀ base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)) hCode ⟨trivial⟩ hPre.brLow66 hCond s1 hAt1 hS1
    dsimp only [atSnap, block14_out] at hTT
    have hAgt : MemAgreeOn (fun q => Untagged q) s1 s2 := fun q hu => by rw [el0ReadByte_of_atState hTT hu, el0ReadByte_seeReset]
    have hUt : ∀ {i : Nat} (hi : i < 31), i ≠ 23 → gprAt s2 i = gprAt s1 i := by
      intro i hi hne; rw [gprAt_of_atState hTT hi, gprAt_eq_getElem hi]; unfold b14_g_66 b14_g_65
      rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]
    have hFr2 := ecmFrame_step_reg hFr1 hPre.spGe256 hPre.spLow hTT.1 hTT.2.2.1 (hUt (by decide) (by decide)) (hUt (by decide) (by decide)) (fun i hlo hhi => hUt (by omega) (by omega)) hAgt
    have hP2   := ecm_geMemAt_of_memAgree hP1 hAgt (fun _ h => untagged_of_inRange hPre.pLow h)
    have hAcc2 := ecm_gejMemAt_of_memAgree hAcc1 hAgt (fun _ h => untagged_of_inRange (ecm_acc_low hPre.spGe256 hPre.spLow) h)
    have hSh2 : gprAt s2 23 = BitVec.ofNat 64 r := by
      rw [gprAt_of_atState hTT (by decide)]; unfold b14_g_66
      rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]; exact hsub
    have hAff1 : acc1.toJacPt.toAff = embed (ecmultInner M point limb accInit (k + 1)) := by
      change acc1.toJacPt.toAff = embed (if limbBit limb k = 1 then M.add (dbl M (ecmultInner M point limb accInit k)) point else dbl M (ecmultInner M point limb accInit k))
      have hk_eq : 63 - (r + 1) = k := by omega
      rw [hm1, hk_eq, hAff]; split <;> simp only [dbl, hadd, hp, ecm_affAdd_self]
    obtain ⟨nrec, t, rrec, hAtF, hFrF, hPF, hOutF, hx21_F, hErec⟩ :=
      ih (k + 1) (by omega) s2 acc1 hCA1 hAff1 hFr2 hP2 hAcc2 ((hUt (by decide) (by decide)).trans hx21_1) ((hUt (by decide) (by decide)).trans hLimb1) hSh2 s2 hAt2 rfl
    exact ⟨nb + nt + nrec, t, (rb.append rt).append rrec, hAtF, hFrF, hPF, hOutF, hx21_F, fun q hq => (hErec q hq).trans ((hAgt q hq.1).trans (hEb q hq))⟩


/-! ## Block 15 Summary (`[67 .. 69)`): Load `k.d0` & Set Shift = 63 -/

private theorem ecm_b15_off : LoadStore.LdrImmU.offset (⟨1, 0, 21, 21⟩) = 0#64 := by decide
private theorem ecm_b15_db  : IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrImmU.dsz (⟨1, 0, 21, 21⟩)) = 8 := by decide

private theorem ecm_b15_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr pPtr kPtr : BitVec 64} {dblStack addGeStack cmovStack : Nat}
    {dblPre : BitVec 64 → BitVec 64 → State → Prop}
    {addGePre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop}
    {cmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (s₀ s : State) (k : Limbs4)
    (hPre : EcmultPre E base dblStack addGeStack cmovStack dblPre addGePre cmovPre rPtr pPtr kPtr s₀)
    (hFr : EcmFrame s₀ rPtr pPtr s) (hx21 : gprAt s 21 = kPtr) (hK : FeMemAt s kPtr k) :
    Contract E (pcAt base 67) (pcAt base 69) (fun s' => s' = s)
      (fun t => EcmFrame s₀ rPtr pPtr t ∧
        gprAt t 21 = k.d0 ∧
        gprAt t 22 = BitVec.ofNat 64 63 ∧
        MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hFr.walk
  have hg21 : g[21] = kPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hx21
  let d : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrImmU.dsz (⟨1, 0, 21, 21⟩)) * 8) :=
    k.d0.cast (by decide)
  have hOk : Block15Ok E s₀ base g sp none V d := by
    refine ⟨?_, ?_⟩
    · rw [baseOf_gpr _ _ 21#5 (by decide), show g[(21#5).toNat] = kPtr from hg21, ecm_b15_off]
      refine { low := by rw [ecm_b15_db, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hPre.kLow; omega)]; have := hPre.kLow; omega
               normal := fun j hj => by rw [ecm_b15_db] at hj; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hPre.kNormal (0 + j) (by omega)
               bytes := fun j hj => by
                 rw [ecm_b15_db] at hj
                 dsimp only [V]; rw [el0ReadByte_seeReset]
                 have hd : d.extractLsb' (8 * j) 8 = k.d0.extractLsb' (8 * j) 8 := rfl
                 rw [hd]; rw [BitVec.add_zero]; exact hK.1 j hj }
    · rw [baseOf_gpr _ _ 21#5 (by decide), show g[(21#5).toNat] = kPtr from hg21, ecm_b15_off, ecm_b15_db]
      exact hPre.kAl 0 (by decide)
  obtain ⟨n, t, r, hAt', hT⟩ := block15 E good det s₀ base g sp none V d hCode hOk s hAt hS
  dsimp only [atSnap, block15_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := fun q hu => by
    rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have hUnt : ∀ {i : Nat} (hi : i < 31), i ≠ 21 → i ≠ 22 → gprAt t i = gprAt s i := by
    intro i hi h1 h2; rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b15_g_69 b15_g_68
    rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]
  refine ⟨n, t, r, hAt',
    ecmFrame_step_reg hFr hPre.spGe256 hPre.spLow hT.1 hT.2.2.1
      (hUnt (by decide) (by decide) (by decide)) (hUnt (by decide) (by decide) (by decide))
      (fun i hlo hhi => hUnt (by omega) (by omega) (by omega)) hAg,
    ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]; unfold b15_g_69 b15_g_68
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
    exact loadVal_64_id (d.cast (by decide))
  · rw [gprAt_of_atState hT (by decide)]; unfold b15_g_69
    rw [getElem_setIfInBounds_eq _ (by decide), ecm_movz_63 22 _]


/-! ## Limb 3 Loop (`[69 .. 84)`): 64 Bits -/

private theorem ecm_limb3_body {E : Env} [FL : FieldLaw Fp]
    (good : E.Safe) (det : CodeDet E.code)
    {base rPtr pPtr kPtr gejDoublePC gejAddGePC gejCmovPC limb : BitVec 64}
    {dblStack addGeStack cmovStack : Nat}
    {dblPre : BitVec 64 → BitVec 64 → State → Prop}
    {addGePre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop}
    {cmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (sites : EcmultSites E base gejDoublePC gejAddGePC gejCmovPC)
    (hDbl  : GejDoubleCalleeContract E gejDoublePC dblStack dblPre)
    (hAdd  : GejAddGeCalleeContract E gejAddGePC addGeStack addGePre)
    (hCmov : GejCmovCalleeContract E gejCmovPC cmovStack cmovPre)
    (s₀ s : State) (rem : Nat) (hrem : rem < 64) (p : GeVal) (acc : GejVal) (hCP : GeCanonical p) (hCA : GejCanonical acc)
    (hPre : EcmultPre E base dblStack addGeStack cmovStack dblPre addGePre cmovPre rPtr pPtr kPtr s₀)
    (hFr : EcmFrame s₀ rPtr pPtr s) (hP : GeMemAt s pPtr p) (hAcc : GejMemAt s (s₀.regs.SP_EL0 - 160#64) acc)
    (hLimb : gprAt s 21 = limb) (hSh : gprAt s 22 = BitVec.ofNat 64 rem) :
    Contract E (pcAt base 69) (pcAt base 81) (fun s' => s' = s)
      (fun t => EcmFrame s₀ rPtr pPtr t ∧
        GeMemAt t pPtr p ∧
        (∃ acc' : GejVal, GejMemAt t (s₀.regs.SP_EL0 - 160#64) acc' ∧ GejCanonical acc' ∧
          acc'.toJacPt.toAff = if limbBit limb (63 - rem) = 1 then affAdd (affDouble acc.toJacPt.toAff) p.toAffPt else affDouble acc.toJacPt.toAff) ∧
        gprAt t 21 = limb ∧ gprAt t 22 = BitVec.ofNat 64 rem ∧
        MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (256 + ecmultCalleeStack dblStack addGeStack cmovStack) q) s t) := by
  intro s' hAt heq; subst s'
  let maxD := ecmultCalleeStack dblStack addGeStack cmovStack
  have hDblLe  : dblStack ≤ maxD  := Nat.le_max_left _ _
  have hAddLe  : addGeStack ≤ maxD  := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hCmovLe : cmovStack ≤ maxD := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have hPNotS : ∀ q, InRange pPtr 72 q → ¬ InStackScratch s₀.regs.SP_EL0 (256 + maxD) q := fun _ hq => ecm_ptr_notStack hPre hPre.pDisjFrame hPre.pDisjScratch hq
  -- Double: block16 + bl71
  have hSd : atState s₀ s.regs.gpr s.regs.SP_EL0 none (el0ReadByte? (seeReset s)) s := atState_of_walk hFr.walk
  obtain ⟨nbd, sd', rbd, hAtd', hTd⟩ := block16 E good det s₀ base s.regs.gpr s.regs.SP_EL0 none (el0ReadByte? (seeReset s)) hCode ⟨trivial⟩ s hAt hSd
  dsimp only [atSnap, block16_out] at hTd
  have hAgbd : MemAgreeOn (fun q => Untagged q) s sd' := fun q hu => by rw [el0ReadByte_of_atState hTd hu, el0ReadByte_seeReset]
  have hUbd : ∀ {k : Nat} (hk : k < 31), k ≠ 0 → k ≠ 1 → gprAt sd' k = gprAt s k := by
    intro k hk h0 h1; rw [gprAt_of_atState hTd hk, gprAt_eq_getElem hk]; unfold b16_g_71 b16_g_70
    rw [getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega)]
  have hFrd' := ecmFrame_step_reg hFr hPre.spGe256 hPre.spLow hTd.1 hTd.2.2.1 (hUbd (by decide) (by decide) (by decide)) (hUbd (by decide) (by decide) (by decide)) (fun k hlo hhi => hUbd (by omega) (by omega) (by omega)) hAgbd
  have hPd'   := ecm_geMemAt_of_memAgree hP hAgbd (fun _ h => untagged_of_inRange hPre.pLow h)
  have hAccd' := ecm_gejMemAt_of_memAgree hAcc hAgbd (fun _ h => untagged_of_inRange (ecm_acc_low hPre.spGe256 hPre.spLow) h)
  have hx0_d : gprAt sd' 0 = s₀.regs.SP_EL0 - 160#64 := by
    rw [gprAt_of_atState hTd (by decide)]; unfold b16_g_71 b16_g_70
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 69) _ _ 0 96, hFr.sp, ecm_sp_add96]
  have hx1_d : gprAt sd' 1 = s₀.regs.SP_EL0 - 160#64 := by
    rw [gprAt_of_atState hTd (by decide)]; unfold b16_g_71
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 70) _ _ 1 96, hFr.sp, ecm_sp_add96]
  obtain ⟨ncd, sd, rcd, hAtd, hWd, ⟨acc1, hAcc1, hCA1, hmD⟩, hSpd, hCSd, hAgd⟩ :=
    call_gej_double good det sites.bl71 hDbl s₀ sd' (s₀.regs.SP_EL0 - 160#64) (s₀.regs.SP_EL0 - 160#64) acc hCA
      (EcmAccP s₀.regs.SP_EL0 maxD) hFrd'.walk (ecm_acc_low hPre.spGe256 hPre.spLow) (ecm_acc_low hPre.spGe256 hPre.spLow)
      (fun _ h => ecm_accP_notAcc hPre.spGe256 hPre.spLow hPre.stackSplit h)
      (fun _ h => by rw [hFrd'.sp]; exact ecm_accP_notScr hPre hDblLe h)
      (fun sp hW hLR hsp => (hPre.calleePre sp hW hLR (hsp.trans hFrd'.sp)).1)
      hx0_d hx1_d hAccd' sd' hAtd' rfl
  rw [ecm_pcAt_step] at hAtd
  have hFrd := ecmFrame_step_call hFrd' hWd hSpd hCSd hAgd (fun _ h => ⟨untagged_of_inRange (ecm_save_low hPre.spGe256 hPre.spLow) h, ⟨untagged_of_inRange (ecm_save_low hPre.spGe256 hPre.spLow) h, Or.inl h⟩⟩)
  have hPd  := ecm_geMemAt_of_memAgree hPd' hAgd (fun q hq => ⟨untagged_of_inRange hPre.pLow hq, ⟨untagged_of_inRange hPre.pLow hq, Or.inr (hPNotS q hq)⟩⟩)
  have hLimbd : gprAt sd 21 = limb := (hCSd 21 (by omega) (by omega)).trans ((hUbd (by decide) (by decide) (by decide)).trans hLimb)
  have hShd : gprAt sd 22 = BitVec.ofNat 64 rem := (hCSd 22 (by omega) (by omega)).trans ((hUbd (by decide) (by decide) (by decide)).trans hSh)

  have hEd : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (256 + maxD) q) s sd :=
    fun q hq => (hAgd q ⟨hq.1, ⟨hq.1, Or.inr hq.2⟩⟩).trans (hAgbd q hq.1)
  -- Add + lsrv: block17 + bl76
  have hSadd : atState s₀ sd.regs.gpr sd.regs.SP_EL0 none (el0ReadByte? (seeReset sd)) sd := atState_of_walk hFrd.walk
  obtain ⟨nbadd, sadd', rbadd, hAtadd', hTadd⟩ := block17 E good det s₀ base sd.regs.gpr sd.regs.SP_EL0 none (el0ReadByte? (seeReset sd)) hCode ⟨trivial⟩ sd hAtd hSadd
  dsimp only [atSnap, block17_out] at hTadd
  have hAgbadd : MemAgreeOn (fun q => Untagged q) sd sadd' := fun q hu => by rw [el0ReadByte_of_atState hTadd hu, el0ReadByte_seeReset]
  have hUbadd : ∀ {k : Nat} (hk : k < 31), k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 23 → gprAt sadd' k = gprAt sd k := by
    intro k hk h0 h1 h2 hb; rw [gprAt_of_atState hTadd hk, gprAt_eq_getElem hk]
    unfold b17_g_76 b17_g_75 b17_g_74 b17_g_73
    rw [getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by change 2 ≠ k; omega),
        getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega)]
  have hFradd' := ecmFrame_step_reg hFrd hPre.spGe256 hPre.spLow hTadd.1 hTadd.2.2.1 (hUbadd (by decide) (by decide) (by decide) (by decide) (by decide)) (hUbadd (by decide) (by decide) (by decide) (by decide) (by decide)) (fun k hlo hhi => hUbadd (by omega) (by omega) (by omega) (by omega) (by omega)) hAgbadd
  have hPadd'   := ecm_geMemAt_of_memAgree hPd hAgbadd (fun _ h => untagged_of_inRange hPre.pLow h)
  have hAccadd' := ecm_gejMemAt_of_memAgree hAcc1 hAgbadd (fun _ h => untagged_of_inRange (ecm_acc_low hPre.spGe256 hPre.spLow) h)
  have hx0_add : gprAt sadd' 0 = s₀.regs.SP_EL0 - 256#64 := by
    rw [gprAt_of_atState hTadd (by decide)]; unfold b17_g_76 b17_g_75 b17_g_74 b17_g_73
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide),
        addImm_sp_val (pcAt base 72) _ _ 0 0, hFrd.sp, ecm_sp_add0]
  have hx1_add : gprAt sadd' 1 = s₀.regs.SP_EL0 - 160#64 := by
    rw [gprAt_of_atState hTadd (by decide)]; unfold b17_g_76 b17_g_75 b17_g_74
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 73) _ _ 1 96, hFrd.sp, ecm_sp_add96]
  have hx2_add : gprAt sadd' 2 = pPtr := by
    rw [gprAt_of_atState hTadd (by decide)]; unfold b17_g_76 b17_g_75
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]
    generalize hgp : b17_g_74 base sd.regs.gpr sd.regs.SP_EL0 none (el0ReadByte? (seeReset sd)) = gp
    have h20' : gp[20] = pPtr := by
      rw [← hgp]; unfold b17_g_74 b17_g_73
      rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), ← gprAt_eq_getElem (by decide)]; exact hFrd.x20
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val gp 20 2 (by decide)]; exact h20'
  have hBit_add' : gprAt sadd' 23 = limb >>> ((BitVec.ofNat 64 rem).toNat % 64) := by
    rw [gprAt_of_atState hTadd (by decide)]; unfold b17_g_76
    rw [getElem_setIfInBounds_eq _ (by decide), ecm_lsrv_val 22 21 23 (by decide) (by decide)]
    unfold b17_g_75 b17_g_74 b17_g_73
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    have hL' : sd.regs.gpr[(21 : BitVec 5).toNat] = limb := by rw [← gprAt_eq_getElem (by decide)]; exact hLimbd
    have hS' : sd.regs.gpr[(22 : BitVec 5).toNat] = BitVec.ofNat 64 rem := by rw [← gprAt_eq_getElem (by decide)]; exact hShd
    rw [hL', hS']
  obtain ⟨ncadd, sadd, rcadd, hAtadd, hWadd, ⟨tmp, hTmp, hCTmp, hmAdd⟩, hSpadd, hCSadd, hAgadd⟩ :=
    call_gej_add_ge good det sites.bl76 hAdd s₀ sadd' acc1 p hCA1 hCP
      (EcmTmpP s₀.regs.SP_EL0 maxD) hFradd'.walk (ecm_acc_low hPre.spGe256 hPre.spLow) hPre.pLow (fun _ h => h.1)
      (fun _ h => ecm_tmpP_notTmp hPre.spGe256 hPre.spLow hPre.stackSplit h)
      (fun _ h => by rw [hFradd'.sp]; exact ecm_tmpP_notScr hPre hAddLe h)
      (fun sp hW hLR hsp => (hPre.calleePre sp hW hLR (hsp.trans hFradd'.sp)).2.1)
      hx0_add hx1_add hx2_add hAccadd' hPadd' sadd' hAtadd' rfl
  rw [ecm_pcAt_step] at hAtadd
  have hFradd := ecmFrame_step_call hFradd' hWadd hSpadd hCSadd hAgadd (fun _ h => ⟨untagged_of_inRange (ecm_save_low hPre.spGe256 hPre.spLow) h, Or.inr (Or.inl h)⟩)
  have hPadd   := ecm_geMemAt_of_memAgree hPadd' hAgadd (fun q hq => ⟨untagged_of_inRange hPre.pLow hq, Or.inr (Or.inr (hPNotS q hq))⟩)
  have hAccadd := ecm_gejMemAt_of_memAgree hAccadd' hAgadd (fun _ h => ⟨untagged_of_inRange (ecm_acc_low hPre.spGe256 hPre.spLow) h, Or.inl h⟩)
  have hBit_add : gprAt sadd 23 = limb >>> ((BitVec.ofNat 64 rem).toNat % 64) := (hCSadd 23 (by omega) (by omega)).trans hBit_add'
  have hLimbadd : gprAt sadd 21 = limb := (hCSadd 21 (by omega) (by omega)).trans ((hUbadd (by decide) (by decide) (by decide) (by decide) (by decide)).trans hLimbd)
  have hShadd : gprAt sadd 22 = BitVec.ofNat 64 rem := (hCSadd 22 (by omega) (by omega)).trans ((hUbadd (by decide) (by decide) (by decide) (by decide) (by decide)).trans hShd)

  have hEadd : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (256 + maxD) q) s sadd :=
    fun q hq => (hAgadd q ⟨hq.1, Or.inr (Or.inr hq.2)⟩).trans ((hAgbadd q hq.1).trans (hEd q hq))
  -- Cmov: block18 + bl80
  have hScm : atState s₀ sadd.regs.gpr sadd.regs.SP_EL0 none (el0ReadByte? (seeReset sadd)) sadd := atState_of_walk hFradd.walk
  obtain ⟨nbcm, scm', rbcm, hAtcm', hTcm⟩ := block18 E good det s₀ base sadd.regs.gpr sadd.regs.SP_EL0 none (el0ReadByte? (seeReset sadd)) hCode ⟨trivial⟩ sadd hAtadd hScm
  dsimp only [atSnap, block18_out] at hTcm
  have hAgbcm : MemAgreeOn (fun q => Untagged q) sadd scm' := fun q hu => by rw [el0ReadByte_of_atState hTcm hu, el0ReadByte_seeReset]
  have hUbcm : ∀ {k : Nat} (hk : k < 31), k ≠ 0 → k ≠ 1 → k ≠ 2 → gprAt scm' k = gprAt sadd k := by
    intro k hk h0 h1 h2; rw [gprAt_of_atState hTcm hk, gprAt_eq_getElem hk]; unfold b18_g_80 b18_g_79 b18_g_78
    rw [getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega)]
  have hFrcm' := ecmFrame_step_reg hFradd hPre.spGe256 hPre.spLow hTcm.1 hTcm.2.2.1 (hUbcm (by decide) (by decide) (by decide) (by decide)) (hUbcm (by decide) (by decide) (by decide) (by decide)) (fun k hlo hhi => hUbcm (by omega) (by omega) (by omega) (by omega)) hAgbcm
  have hPcm'   := ecm_geMemAt_of_memAgree hPadd hAgbcm (fun _ h => untagged_of_inRange hPre.pLow h)
  have hAcccm' := ecm_gejMemAt_of_memAgree hAccadd hAgbcm (fun _ h => untagged_of_inRange (ecm_acc_low hPre.spGe256 hPre.spLow) h)
  have hTmpcm' := ecm_gejMemAt_of_memAgree hTmp hAgbcm (fun _ h => untagged_of_inRange (ecm_tmp_low hPre.spGe256 hPre.spLow) h)
  have hx0_cm : gprAt scm' 0 = s₀.regs.SP_EL0 - 160#64 := by
    rw [gprAt_of_atState hTcm (by decide)]; unfold b18_g_80 b18_g_79 b18_g_78
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 77) _ _ 0 96, hFradd.sp, ecm_sp_add96]
  have hx1_cm : gprAt scm' 1 = s₀.regs.SP_EL0 - 256#64 := by
    rw [gprAt_of_atState hTcm (by decide)]; unfold b18_g_80 b18_g_79
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 78) _ _ 1 0, hFradd.sp, ecm_sp_add0]
  have hx2_cm : gprAt scm' 2 = if limbBit limb (63 - rem) = 1 then 1#64 else 0#64 := by
    rw [gprAt_of_atState hTcm (by decide)]; unfold b18_g_80
    rw [getElem_setIfInBounds_eq _ (by decide), ecm_and1_val_23]
    unfold b18_g_79 b18_g_78
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    have hb' : sadd.regs.gpr[23] = limb >>> ((BitVec.ofNat 64 rem).toNat % 64) := by
      rw [← gprAt_eq_getElem (by decide)]; exact hBit_add
    rw [hb', ecm_bit_eq limb rem hrem]
  obtain ⟨nccm, scm, rccm, hAtcm, hWcm, hAcc2, hSpcm, hCScm, hAgcm⟩ :=
    call_gej_cmov good det sites.bl80 hCmov s₀ scm' (s₀.regs.SP_EL0 - 160#64) (s₀.regs.SP_EL0 - 256#64)
      (if limbBit limb (63 - rem) = 1 then 1#64 else 0#64) acc1 tmp
      (EcmAccP s₀.regs.SP_EL0 maxD) hFrcm'.walk (ecm_acc_low hPre.spGe256 hPre.spLow) (ecm_tmp_low hPre.spGe256 hPre.spLow)
      (fun _ h => ecm_accP_notAcc hPre.spGe256 hPre.spLow hPre.stackSplit h)
      (fun _ h => by rw [hFrcm'.sp]; exact ecm_accP_notScr hPre hCmovLe h)
      (fun sp hW hLR hsp => (hPre.calleePre sp hW hLR (hsp.trans hFrcm'.sp)).2.2)
      hx0_cm hx1_cm hx2_cm hAcccm' hTmpcm' scm' hAtcm' rfl
  rw [ecm_pcAt_step] at hAtcm
  have hFrcm := ecmFrame_step_call hFrcm' hWcm hSpcm hCScm hAgcm (fun _ h => ⟨untagged_of_inRange (ecm_save_low hPre.spGe256 hPre.spLow) h, ⟨untagged_of_inRange (ecm_save_low hPre.spGe256 hPre.spLow) h, Or.inl h⟩⟩)
  have hPcm  := ecm_geMemAt_of_memAgree hPcm' hAgcm (fun q hq => ⟨untagged_of_inRange hPre.pLow hq, ⟨untagged_of_inRange hPre.pLow hq, Or.inr (hPNotS q hq)⟩⟩)
  have hAff1 : acc1.toJacPt.toAff = affDouble acc.toJacPt.toAff := by rw [hmD, jacDouble_sound]
  have hAff2 : (gejCmovVal acc1 tmp (if limbBit limb (63 - rem) = 1 then 1#64 else 0#64)).toJacPt.toAff =
      if limbBit limb (63 - rem) = 1 then affAdd (affDouble acc.toJacPt.toAff) p.toAffPt else affDouble acc.toJacPt.toAff := by
    by_cases h1 : limbBit limb (63 - rem) = 1
    · simp only [h1, ↓reduceIte, gejCmovVal]; have h11 : ((1#64 &&& 1#64) == 1#64) = true := by decide
      simp only [h11, ↓reduceIte]; rw [hmAdd, hAff1]
    · simp only [h1, ↓reduceIte, gejCmovVal]; have h01 : ((0#64 &&& 1#64) == 1#64) = false := by decide
      simp only [h01, Bool.false_eq_true, ↓reduceIte]; exact hAff1
  exact ⟨nbd + ncd + nbadd + ncadd + nbcm + nccm, scm,
    (((((rbd.append rcd).append rbadd).append rcadd).append rbcm).append rccm),
    hAtcm, hFrcm, hPcm, ⟨_, hAcc2, gejCanonical_cmov hCA1 hCTmp, hAff2⟩,

    (hCScm 21 (by omega) (by omega)).trans ((hUbcm (by decide) (by decide) (by decide) (by decide)).trans hLimbadd),
    (hCScm 22 (by omega) (by omega)).trans ((hUbcm (by decide) (by decide) (by decide) (by decide)).trans hShadd),
    fun q hq => (hAgcm q ⟨hq.1, ⟨hq.1, Or.inr hq.2⟩⟩).trans ((hAgbcm q hq.1).trans (hEadd q hq))⟩

private theorem ecm_limb3_run {E : Env} [FL : FieldLaw Fp]
    {α : Type} (M : AddMonoidLaw α) (embed : α → AffPt Fp) (hadd : ∀ a b, embed (M.add a b) = affAdd (embed a) (embed b))
    (good : E.Safe) (det : CodeDet E.code)
    {base rPtr pPtr kPtr gejDoublePC gejAddGePC gejCmovPC limb : BitVec 64}
    {dblStack addGeStack cmovStack : Nat}
    {dblPre : BitVec 64 → BitVec 64 → State → Prop}
    {addGePre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop}
    {cmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (sites : EcmultSites E base gejDoublePC gejAddGePC gejCmovPC)
    (hDbl  : GejDoubleCalleeContract E gejDoublePC dblStack dblPre)
    (hAdd  : GejAddGeCalleeContract E gejAddGePC addGeStack addGePre)
    (hCmov : GejCmovCalleeContract E gejCmovPC cmovStack cmovPre)
    (s₀ : State) (p : GeVal) (hCP : GeCanonical p) (point : α) (hp : embed point = p.toAffPt) (accInit : α)
    (hPre : EcmultPre E base dblStack addGeStack cmovStack dblPre addGePre cmovPre rPtr pPtr kPtr s₀)
    (rem k : Nat) (hsum : k + rem = 63) :
    ∀ (s : State) (acc : GejVal), GejCanonical acc →
      acc.toJacPt.toAff = embed (ecmultInner M point limb accInit k) →
      EcmFrame s₀ rPtr pPtr s → GeMemAt s pPtr p → GejMemAt s (s₀.regs.SP_EL0 - 160#64) acc →
      gprAt s 21 = limb → gprAt s 22 = BitVec.ofNat 64 rem →
      Contract E (pcAt base 69) (pcAt base 84) (fun s' => s' = s)
        (fun t => EcmFrame s₀ rPtr pPtr t ∧
          GeMemAt t pPtr p ∧
          (∃ acc' : GejVal, GejMemAt t (s₀.regs.SP_EL0 - 160#64) acc' ∧ GejCanonical acc' ∧
            acc'.toJacPt.toAff = embed (ecmultInner M point limb accInit 64)) ∧
          MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (256 + ecmultCalleeStack dblStack addGeStack cmovStack) q) s t) := by
  induction rem generalizing k with
  | zero =>
    intro s acc hCA hAff hFr hP hAcc hLimb hSh s' hAt heq; subst s'
    obtain ⟨nb, s1, rb, hAt1, hFr1, hP1, ⟨acc1, hAcc1, hCA1, hm1⟩, hLimb1, hSh1, hEb⟩ :=
      ecm_limb3_body good det hCode sites hDbl hAdd hCmov s₀ s 0 (by omega) p acc hCP hCA hPre hFr hP hAcc hLimb hSh s hAt rfl
    have hS1 : atState s₀ s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)) s1 := atState_of_walk hFr1.walk
    have hCond : condHolds (⟨524274, 1⟩ : Branch.BCond.Fields).cond (b19_fl_83 base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1))) = false := by
      unfold b19_fl_83
      have hsub : (b19_g_82 base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)))[22] = 0#64 - 1#64 := by
        unfold b19_g_82; rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 81) _ _ 22 22 1 (by decide)]
        have hs' : s1.regs.gpr[(22 : BitVec 5).toNat] = BitVec.ofNat 64 0 := by rw [← gprAt_eq_getElem (by decide)]; exact hSh1
        rw [hs', ecm_sub1_zero]
      exact ecm_cmn1_ne_false (pcAt base 82) s1.regs.SP_EL0 _ 22#5 (by decide) hsub
    obtain ⟨nf, t, rf, hAtF, hTF⟩ := block19_fall E good det s₀ base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)) hCode ⟨trivial⟩ hPre.brLow83 hCond s1 hAt1 hS1
    dsimp only [atSnap, block19_out] at hTF
    have hAgf : MemAgreeOn (fun q => Untagged q) s1 t := fun q hu => by rw [el0ReadByte_of_atState hTF hu, el0ReadByte_seeReset]
    have hUf : ∀ {i : Nat} (hi : i < 31), i ≠ 22 → gprAt t i = gprAt s1 i := by
      intro i hi hne; rw [gprAt_of_atState hTF hi, gprAt_eq_getElem hi]; unfold b19_g_83 b19_g_82
      rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]
    have hk63 : k = 63 := by omega
    subst hk63
    have hAff1 : acc1.toJacPt.toAff = embed (ecmultInner M point limb accInit 64) := by
      change acc1.toJacPt.toAff = embed (if limbBit limb 63 = 1 then M.add (dbl M (ecmultInner M point limb accInit 63)) point else dbl M (ecmultInner M point limb accInit 63))
      rw [hm1, hAff]; split <;> simp only [dbl, hadd, hp, ecm_affAdd_self]
    exact ⟨nb + nf, t, rb.append rf, hAtF,
      ecmFrame_step_reg hFr1 hPre.spGe256 hPre.spLow hTF.1 hTF.2.2.1 (hUf (by decide) (by decide)) (hUf (by decide) (by decide)) (fun i hlo hhi => hUf (by omega) (by omega)) hAgf,
      ecm_geMemAt_of_memAgree hP1 hAgf (fun _ h => untagged_of_inRange hPre.pLow h),
      ⟨acc1, ecm_gejMemAt_of_memAgree hAcc1 hAgf (fun _ h => untagged_of_inRange (ecm_acc_low hPre.spGe256 hPre.spLow) h), hCA1, hAff1⟩,

      fun q hq => (hAgf q hq.1).trans (hEb q hq)⟩
  | succ r ih =>
    intro s acc hCA hAff hFr hP hAcc hLimb hSh s' hAt heq; subst s'
    obtain ⟨nb, s1, rb, hAt1, hFr1, hP1, ⟨acc1, hAcc1, hCA1, hm1⟩, hLimb1, hSh1, hEb⟩ :=
      ecm_limb3_body good det hCode sites hDbl hAdd hCmov s₀ s (r + 1) (by omega) p acc hCP hCA hPre hFr hP hAcc hLimb hSh s hAt rfl
    have hS1 : atState s₀ s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)) s1 := atState_of_walk hFr1.walk
    have hsub : (b19_g_82 base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)))[22] = BitVec.ofNat 64 r := by
      unfold b19_g_82; rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 81) _ _ 22 22 1 (by decide)]
      have hs' : s1.regs.gpr[(22 : BitVec 5).toNat] = BitVec.ofNat 64 (r + 1) := by rw [← gprAt_eq_getElem (by decide)]; exact hSh1
      rw [hs', ecm_sub1_step]
    have hCond : condHolds (⟨524274, 1⟩ : Branch.BCond.Fields).cond (b19_fl_83 base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1))) = true := by
      unfold b19_fl_83
      exact ecm_cmn1_ne_true (pcAt base 82) s1.regs.SP_EL0 _ 22#5 (by decide) r (by omega) hsub
    obtain ⟨nt, s2, rt, hAt2, hTT⟩ := block19_taken E good det s₀ base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)) hCode ⟨trivial⟩ hPre.brLow83 hCond s1 hAt1 hS1
    dsimp only [atSnap, block19_out] at hTT
    have hAgt : MemAgreeOn (fun q => Untagged q) s1 s2 := fun q hu => by rw [el0ReadByte_of_atState hTT hu, el0ReadByte_seeReset]
    have hUt : ∀ {i : Nat} (hi : i < 31), i ≠ 22 → gprAt s2 i = gprAt s1 i := by
      intro i hi hne; rw [gprAt_of_atState hTT hi, gprAt_eq_getElem hi]; unfold b19_g_83 b19_g_82
      rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]
    have hFr2 := ecmFrame_step_reg hFr1 hPre.spGe256 hPre.spLow hTT.1 hTT.2.2.1 (hUt (by decide) (by decide)) (hUt (by decide) (by decide)) (fun i hlo hhi => hUt (by omega) (by omega)) hAgt
    have hP2   := ecm_geMemAt_of_memAgree hP1 hAgt (fun _ h => untagged_of_inRange hPre.pLow h)
    have hAcc2 := ecm_gejMemAt_of_memAgree hAcc1 hAgt (fun _ h => untagged_of_inRange (ecm_acc_low hPre.spGe256 hPre.spLow) h)
    have hSh2 : gprAt s2 22 = BitVec.ofNat 64 r := by
      rw [gprAt_of_atState hTT (by decide)]; unfold b19_g_83
      rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]; exact hsub
    have hAff1 : acc1.toJacPt.toAff = embed (ecmultInner M point limb accInit (k + 1)) := by
      change acc1.toJacPt.toAff = embed (if limbBit limb k = 1 then M.add (dbl M (ecmultInner M point limb accInit k)) point else dbl M (ecmultInner M point limb accInit k))
      have hk_eq : 63 - (r + 1) = k := by omega
      rw [hm1, hk_eq, hAff]; split <;> simp only [dbl, hadd, hp, ecm_affAdd_self]
    obtain ⟨nrec, t, rrec, hAtF, hFrF, hPF, hOutF, hErec⟩ :=
      ih (k + 1) (by omega) s2 acc1 hCA1 hAff1 hFr2 hP2 hAcc2 ((hUt (by decide) (by decide)).trans hLimb1) hSh2 s2 hAt2 rfl
    exact ⟨nb + nt + nrec, t, (rb.append rt).append rrec, hAtF, hFrF, hPF, hOutF, fun q hq => (hErec q hq).trans ((hAgt q hq.1).trans (hEb q hq))⟩


/-! ## Block 20 + `ret` Summary (`[84 .. 101)` + `ret`): Copy `acc` to `rPtr`, Restore, Return -/

private theorem ecm_b20_ldp84 : LoadStore.LdpOffset.offset (⟨1, 20, 9, 31, 8⟩)   = 160#64 := by decide
private theorem ecm_b20_ldp85 : LoadStore.LdpOffset.offset (⟨1, 28, 21, 31, 22⟩) = 224#64 := by decide
private theorem ecm_b20_ldp86 : LoadStore.LdpOffset.offset (⟨1, 26, 23, 31, 24⟩) = 208#64 := by decide
private theorem ecm_b20_stp87 : LoadStore.StpOffset.offset (⟨1, 8, 9, 19, 8⟩)    = 64#64  := by decide
private theorem ecm_b20_ldp88 : LoadStore.LdpOffset.offset (⟨1, 22, 10, 31, 8⟩)  = 176#64 := by decide
private theorem ecm_b20_ldp89 : LoadStore.LdpOffset.offset (⟨1, 24, 30, 31, 29⟩) = 192#64 := by decide
private theorem ecm_b20_stp90 : LoadStore.StpOffset.offset (⟨1, 10, 10, 19, 8⟩)  = 80#64  := by decide
private theorem ecm_b20_ldp91 : LoadStore.LdpOffset.offset (⟨1, 16, 8, 31, 9⟩)   = 128#64 := by decide
private theorem ecm_b20_stp92 : LoadStore.StpOffset.offset (⟨1, 4, 8, 19, 9⟩)    = 32#64  := by decide
private theorem ecm_b20_ldp93 : LoadStore.LdpOffset.offset (⟨1, 18, 8, 31, 10⟩)  = 144#64 := by decide
private theorem ecm_b20_stp94 : LoadStore.StpOffset.offset (⟨1, 6, 8, 19, 10⟩)   = 48#64  := by decide
private theorem ecm_b20_ldp95 : LoadStore.LdpOffset.offset (⟨1, 12, 8, 31, 9⟩)   = 96#64  := by decide
private theorem ecm_b20_stp96 : LoadStore.StpOffset.offset (⟨1, 0, 8, 19, 9⟩)    = 0#64   := by decide
private theorem ecm_b20_ldp97 : LoadStore.LdpOffset.offset (⟨1, 14, 8, 31, 10⟩)  = 112#64 := by decide
private theorem ecm_b20_stp98 : LoadStore.StpOffset.offset (⟨1, 2, 8, 19, 10⟩)   = 16#64  := by decide
private theorem ecm_b20_ldp99 : LoadStore.LdpOffset.offset (⟨1, 30, 19, 31, 20⟩) = 240#64 := by decide

private theorem ecm_b20_regs (base sp : BitVec 64) (g : Vector (BitVec 64) 31)
    (fl : Option (BitVec 4)) (V : Bytes)
    (lo84 hi84 lo85 hi85 lo86 hi86 lo88 hi88 lo89 hi89 lo91 hi91 lo93 hi93 lo95 hi95 lo97 hi97 lo99 hi99 rPtr : BitVec 64)
    (hg19 : g[19] = rPtr) :
    let g87  := b20_g_87  base g sp fl V lo84 hi84 lo85 hi85 lo86 hi86 lo88 hi88 lo89 hi89 lo91 hi91 lo93 hi93 lo95 hi95 lo97 hi97 lo99 hi99
    let g90  := b20_g_90  base g sp fl V lo84 hi84 lo85 hi85 lo86 hi86 lo88 hi88 lo89 hi89 lo91 hi91 lo93 hi93 lo95 hi95 lo97 hi97 lo99 hi99
    let g92  := b20_g_92  base g sp fl V lo84 hi84 lo85 hi85 lo86 hi86 lo88 hi88 lo89 hi89 lo91 hi91 lo93 hi93 lo95 hi95 lo97 hi97 lo99 hi99
    let g94  := b20_g_94  base g sp fl V lo84 hi84 lo85 hi85 lo86 hi86 lo88 hi88 lo89 hi89 lo91 hi91 lo93 hi93 lo95 hi95 lo97 hi97 lo99 hi99
    let g96  := b20_g_96  base g sp fl V lo84 hi84 lo85 hi85 lo86 hi86 lo88 hi88 lo89 hi89 lo91 hi91 lo93 hi93 lo95 hi95 lo97 hi97 lo99 hi99
    let g98  := b20_g_98  base g sp fl V lo84 hi84 lo85 hi85 lo86 hi86 lo88 hi88 lo89 hi89 lo91 hi91 lo93 hi93 lo95 hi95 lo97 hi97 lo99 hi99
    let g100 := b20_g_100 base g sp fl V lo84 hi84 lo85 hi85 lo86 hi86 lo88 hi88 lo89 hi89 lo91 hi91 lo93 hi93 lo95 hi95 lo97 hi97 lo99 hi99
    g87[19] = rPtr ∧ g87[8] = lo84 ∧ g87[9] = hi84 ∧
    g90[19] = rPtr ∧ g90[8] = lo88 ∧ g90[10] = hi88 ∧
    g92[19] = rPtr ∧ g92[9] = lo91 ∧ g92[8] = hi91 ∧
    g94[19] = rPtr ∧ g94[10] = lo93 ∧ g94[8] = hi93 ∧
    g96[19] = rPtr ∧ g96[9] = lo95 ∧ g96[8] = hi95 ∧
    g98[19] = rPtr ∧ g98[10] = lo97 ∧ g98[8] = hi97 ∧
    g100[19] = hi99 ∧ g100[20] = lo99 ∧ g100[21] = hi85 ∧ g100[22] = lo85 ∧
    g100[23] = hi86 ∧ g100[24] = lo86 ∧ g100[29] = lo89 ∧ g100[30] = hi89 ∧
    (∀ i (hi : i < 31), 25 ≤ i → i ≤ 28 → g100[i] = g[i]) := by
  have h87_19 : (b20_g_87 base g sp fl V lo84 hi84 lo85 hi85 lo86 hi86 lo88 hi88 lo89 hi89 lo91 hi91 lo93 hi93 lo95 hi95 lo97 hi97 lo99 hi99)[19] = rPtr := by
    unfold b20_g_87 b20_g_86 b20_g_85
    simp [hg19]
  have h90_19 : (b20_g_90 base g sp fl V lo84 hi84 lo85 hi85 lo86 hi86 lo88 hi88 lo89 hi89 lo91 hi91 lo93 hi93 lo95 hi95 lo97 hi97 lo99 hi99)[19] = rPtr := by
    unfold b20_g_90 b20_g_89; simp [h87_19]
  have h92_19 : (b20_g_92 base g sp fl V lo84 hi84 lo85 hi85 lo86 hi86 lo88 hi88 lo89 hi89 lo91 hi91 lo93 hi93 lo95 hi95 lo97 hi97 lo99 hi99)[19] = rPtr := by
    unfold b20_g_92; simp [h90_19]
  have h94_19 : (b20_g_94 base g sp fl V lo84 hi84 lo85 hi85 lo86 hi86 lo88 hi88 lo89 hi89 lo91 hi91 lo93 hi93 lo95 hi95 lo97 hi97 lo99 hi99)[19] = rPtr := by
    unfold b20_g_94; simp [h92_19]
  have h96_19 : (b20_g_96 base g sp fl V lo84 hi84 lo85 hi85 lo86 hi86 lo88 hi88 lo89 hi89 lo91 hi91 lo93 hi93 lo95 hi95 lo97 hi97 lo99 hi99)[19] = rPtr := by
    unfold b20_g_96; simp [h94_19]
  have h98_19 : (b20_g_98 base g sp fl V lo84 hi84 lo85 hi85 lo86 hi86 lo88 hi88 lo89 hi89 lo91 hi91 lo93 hi93 lo95 hi95 lo97 hi97 lo99 hi99)[19] = rPtr := by
    unfold b20_g_98; simp [h96_19]
  refine ⟨h87_19, ?_, ?_, h90_19, ?_, ?_, h92_19, ?_, ?_, h94_19, ?_, ?_, h96_19, ?_, ?_, h98_19, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold b20_g_87 b20_g_86 b20_g_85; simp
  · unfold b20_g_87 b20_g_86 b20_g_85; simp
  · unfold b20_g_90 b20_g_89; simp
  · unfold b20_g_90 b20_g_89; simp
  · unfold b20_g_92; simp
  · unfold b20_g_92; simp
  · unfold b20_g_94; simp
  · unfold b20_g_94; simp
  · unfold b20_g_96; simp
  · unfold b20_g_96; simp
  · unfold b20_g_98; simp
  · unfold b20_g_98; simp
  · unfold b20_g_100; simp
  · unfold b20_g_100; simp
  · unfold b20_g_100 b20_g_98 b20_g_96 b20_g_94 b20_g_92 b20_g_90 b20_g_89 b20_g_87 b20_g_86; simp
  · unfold b20_g_100 b20_g_98 b20_g_96 b20_g_94 b20_g_92 b20_g_90 b20_g_89 b20_g_87 b20_g_86; simp
  · unfold b20_g_100 b20_g_98 b20_g_96 b20_g_94 b20_g_92 b20_g_90 b20_g_89 b20_g_87; simp
  · unfold b20_g_100 b20_g_98 b20_g_96 b20_g_94 b20_g_92 b20_g_90 b20_g_89 b20_g_87; simp
  · unfold b20_g_100 b20_g_98 b20_g_96 b20_g_94 b20_g_92 b20_g_90; simp
  · unfold b20_g_100 b20_g_98 b20_g_96 b20_g_94 b20_g_92 b20_g_90; simp
  · intro i hi hlo hhi
    unfold b20_g_100 b20_g_98 b20_g_96 b20_g_94 b20_g_92 b20_g_90 b20_g_89 b20_g_87 b20_g_86 b20_g_85
    rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega),
        getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega),
        getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega),
        getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega),
        getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega),
        getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega),
        getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega),
        getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega),
        getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega),
        getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]

private theorem ecm_b20_mem (base sp : BitVec 64) (g : Vector (BitVec 64) 31)
    (fl : Option (BitVec 4)) (V : Bytes)
    (lo84 hi84 lo85 hi85 lo86 hi86 lo88 hi88 lo89 hi89 lo91 hi91 lo93 hi93 lo95 hi95 lo97 hi97 lo99 hi99 rPtr : BitVec 64)
    (hg19 : g[19] = rPtr) (hrLow : rPtr.toNat + 96 ≤ 2 ^ 55) :
    (∀ q, ¬ InRange rPtr 96 q → b20_V_88 base g sp fl V lo84 hi84 lo85 hi85 lo86 hi86 lo88 hi88 lo89 hi89 lo91 hi91 lo93 hi93 lo95 hi95 lo97 hi97 lo99 hi99 q = V q) ∧
    (∀ q, ¬ InRange rPtr 96 q → b20_V_91 base g sp fl V lo84 hi84 lo85 hi85 lo86 hi86 lo88 hi88 lo89 hi89 lo91 hi91 lo93 hi93 lo95 hi95 lo97 hi97 lo99 hi99 q = V q) ∧
    (∀ q, ¬ InRange rPtr 96 q → b20_V_93 base g sp fl V lo84 hi84 lo85 hi85 lo86 hi86 lo88 hi88 lo89 hi89 lo91 hi91 lo93 hi93 lo95 hi95 lo97 hi97 lo99 hi99 q = V q) ∧
    (∀ q, ¬ InRange rPtr 96 q → b20_V_95 base g sp fl V lo84 hi84 lo85 hi85 lo86 hi86 lo88 hi88 lo89 hi89 lo91 hi91 lo93 hi93 lo95 hi95 lo97 hi97 lo99 hi99 q = V q) ∧
    (∀ q, ¬ InRange rPtr 96 q → b20_V_97 base g sp fl V lo84 hi84 lo85 hi85 lo86 hi86 lo88 hi88 lo89 hi89 lo91 hi91 lo93 hi93 lo95 hi95 lo97 hi97 lo99 hi99 q = V q) ∧
    (∀ q, ¬ InRange rPtr 96 q → b20_V_99 base g sp fl V lo84 hi84 lo85 hi85 lo86 hi86 lo88 hi88 lo89 hi89 lo91 hi91 lo93 hi93 lo95 hi95 lo97 hi97 lo99 hi99 q = V q) ∧
    (∀ j < 16, b20_V_99 base g sp fl V lo84 hi84 lo85 hi85 lo86 hi86 lo88 hi88 lo89 hi89 lo91 hi91 lo93 hi93 lo95 hi95 lo97 hi97 lo99 hi99 (rPtr + BitVec.ofNat 64 j) = some ((IsaWitness.Release.Export.SvebM1b.pair16 lo95 hi95).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b20_V_99 base g sp fl V lo84 hi84 lo85 hi85 lo86 hi86 lo88 hi88 lo89 hi89 lo91 hi91 lo93 hi93 lo95 hi95 lo97 hi97 lo99 hi99 (rPtr + 16#64 + BitVec.ofNat 64 j) = some ((IsaWitness.Release.Export.SvebM1b.pair16 lo97 hi97).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b20_V_99 base g sp fl V lo84 hi84 lo85 hi85 lo86 hi86 lo88 hi88 lo89 hi89 lo91 hi91 lo93 hi93 lo95 hi95 lo97 hi97 lo99 hi99 (rPtr + 32#64 + BitVec.ofNat 64 j) = some ((IsaWitness.Release.Export.SvebM1b.pair16 lo91 hi91).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b20_V_99 base g sp fl V lo84 hi84 lo85 hi85 lo86 hi86 lo88 hi88 lo89 hi89 lo91 hi91 lo93 hi93 lo95 hi95 lo97 hi97 lo99 hi99 (rPtr + 48#64 + BitVec.ofNat 64 j) = some ((IsaWitness.Release.Export.SvebM1b.pair16 lo93 hi93).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b20_V_99 base g sp fl V lo84 hi84 lo85 hi85 lo86 hi86 lo88 hi88 lo89 hi89 lo91 hi91 lo93 hi93 lo95 hi95 lo97 hi97 lo99 hi99 (rPtr + 64#64 + BitVec.ofNat 64 j) = some ((IsaWitness.Release.Export.SvebM1b.pair16 lo84 hi84).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b20_V_99 base g sp fl V lo84 hi84 lo85 hi85 lo86 hi86 lo88 hi88 lo89 hi89 lo91 hi91 lo93 hi93 lo95 hi95 lo97 hi97 lo99 hi99 (rPtr + 80#64 + BitVec.ofNat 64 j) = some ((IsaWitness.Release.Export.SvebM1b.pair16 lo88 hi88).extractLsb' (8 * j) 8)) := by
  have hr := ecm_b20_regs base sp g fl V lo84 hi84 lo85 hi85 lo86 hi86 lo88 hi88 lo89 hi89 lo91 hi91 lo93 hi93 lo95 hi95 lo97 hi97 lo99 hi99 rPtr hg19
  generalize hg87 : b20_g_87 base g sp fl V lo84 hi84 lo85 hi85 lo86 hi86 lo88 hi88 lo89 hi89 lo91 hi91 lo93 hi93 lo95 hi95 lo97 hi97 lo99 hi99 = g87
  generalize hg90 : b20_g_90 base g sp fl V lo84 hi84 lo85 hi85 lo86 hi86 lo88 hi88 lo89 hi89 lo91 hi91 lo93 hi93 lo95 hi95 lo97 hi97 lo99 hi99 = g90
  generalize hg92 : b20_g_92 base g sp fl V lo84 hi84 lo85 hi85 lo86 hi86 lo88 hi88 lo89 hi89 lo91 hi91 lo93 hi93 lo95 hi95 lo97 hi97 lo99 hi99 = g92
  generalize hg94 : b20_g_94 base g sp fl V lo84 hi84 lo85 hi85 lo86 hi86 lo88 hi88 lo89 hi89 lo91 hi91 lo93 hi93 lo95 hi95 lo97 hi97 lo99 hi99 = g94
  generalize hg96 : b20_g_96 base g sp fl V lo84 hi84 lo85 hi85 lo86 hi86 lo88 hi88 lo89 hi89 lo91 hi91 lo93 hi93 lo95 hi95 lo97 hi97 lo99 hi99 = g96
  generalize hg98 : b20_g_98 base g sp fl V lo84 hi84 lo85 hi85 lo86 hi86 lo88 hi88 lo89 hi89 lo91 hi91 lo93 hi93 lo95 hi95 lo97 hi97 lo99 hi99 = g98
  rw [hg87, hg90, hg92, hg94, hg96, hg98] at hr
  have hb87 : baseOf g87 sp 19#5 = rPtr := by rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.1
  have hb90 : baseOf g90 sp 19#5 = rPtr := by rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.1
  have hb92 : baseOf g92 sp 19#5 = rPtr := by rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.2.2.2.1
  have hb94 : baseOf g94 sp 19#5 = rPtr := by rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.2.2.2.2.2.2.1
  have hb96 : baseOf g96 sp 19#5 = rPtr := by rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hb98 : baseOf g98 sp 19#5 = rPtr := by rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsubR : ∀ {k : Nat}, k < 6 → ∀ q, InRange (rPtr + BitVec.ofNat 64 (16 * k)) 16 q → InRange rPtr 96 q :=
    fun {k} hk _ h => inRange_sub (off := 16 * k) (len := 16) (total := 96) (by omega) h
  have hDisjR : ∀ {k1 k2 : Nat}, k1 < 6 → k2 < 6 → k1 ≠ k2 →
      DisjointRange (rPtr + BitVec.ofNat 64 (16 * k1)) 16 (rPtr + BitVec.ofNat 64 (16 * k2)) 16 :=
    fun {k1 k2} h1 h2 hne => range_sub_disj hrLow (off1 := 16 * k1) (len1 := 16) (off2 := 16 * k2) (len2 := 16) (by omega) (by omega) (by omega)
  have h88 : ∀ q, ¬ InRange rPtr 96 q → b20_V_88 base g sp fl V lo84 hi84 lo85 hi85 lo86 hi86 lo88 hi88 lo89 hi89 lo91 hi91 lo93 hi93 lo95 hi95 lo97 hi97 lo99 hi99 q = V q := by
    intro q hq; unfold b20_V_88; rw [hg87, hb87, ecm_b20_stp87]; exact patch_outside (fun h => hq (hsubR (k := 4) (by omega) q h))
  have h91 : ∀ q, ¬ InRange rPtr 96 q → b20_V_91 base g sp fl V lo84 hi84 lo85 hi85 lo86 hi86 lo88 hi88 lo89 hi89 lo91 hi91 lo93 hi93 lo95 hi95 lo97 hi97 lo99 hi99 q = V q := by
    intro q hq; unfold b20_V_91; rw [hg90, hb90, ecm_b20_stp90, patch_outside (fun h => hq (hsubR (k := 5) (by omega) q h))]; exact h88 q hq
  have h93 : ∀ q, ¬ InRange rPtr 96 q → b20_V_93 base g sp fl V lo84 hi84 lo85 hi85 lo86 hi86 lo88 hi88 lo89 hi89 lo91 hi91 lo93 hi93 lo95 hi95 lo97 hi97 lo99 hi99 q = V q := by
    intro q hq; unfold b20_V_93; rw [hg92, hb92, ecm_b20_stp92, patch_outside (fun h => hq (hsubR (k := 2) (by omega) q h))]; exact h91 q hq
  have h95 : ∀ q, ¬ InRange rPtr 96 q → b20_V_95 base g sp fl V lo84 hi84 lo85 hi85 lo86 hi86 lo88 hi88 lo89 hi89 lo91 hi91 lo93 hi93 lo95 hi95 lo97 hi97 lo99 hi99 q = V q := by
    intro q hq; unfold b20_V_95; rw [hg94, hb94, ecm_b20_stp94, patch_outside (fun h => hq (hsubR (k := 3) (by omega) q h))]; exact h93 q hq
  have h97 : ∀ q, ¬ InRange rPtr 96 q → b20_V_97 base g sp fl V lo84 hi84 lo85 hi85 lo86 hi86 lo88 hi88 lo89 hi89 lo91 hi91 lo93 hi93 lo95 hi95 lo97 hi97 lo99 hi99 q = V q := by
    intro q hq; unfold b20_V_97; rw [hg96, hb96, ecm_b20_stp96, patch_outside (fun h => hq (hsubR (k := 0) (by omega) q h))]; exact h95 q hq
  have h99_out : ∀ q, ¬ InRange rPtr 96 q → b20_V_99 base g sp fl V lo84 hi84 lo85 hi85 lo86 hi86 lo88 hi88 lo89 hi89 lo91 hi91 lo93 hi93 lo95 hi95 lo97 hi97 lo99 hi99 q = V q := by
    intro q hq; unfold b20_V_99; rw [hg98, hb98, ecm_b20_stp98, patch_outside (fun h => hq (hsubR (k := 1) (by omega) q h))]; exact h97 q hq
  have h99 : ∀ q, b20_V_99 base g sp fl V lo84 hi84 lo85 hi85 lo86 hi86 lo88 hi88 lo89 hi89 lo91 hi91 lo93 hi93 lo95 hi95 lo97 hi97 lo99 hi99 q =
      patch (patch (patch (patch (patch (patch V
        (rPtr + 64#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 lo84 hi84).extractLsb' (8 * j) 8))
        (rPtr + 80#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 lo88 hi88).extractLsb' (8 * j) 8))
        (rPtr + 32#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 lo91 hi91).extractLsb' (8 * j) 8))
        (rPtr + 48#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 lo93 hi93).extractLsb' (8 * j) 8))
        (rPtr + 0#64)  16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 lo95 hi95).extractLsb' (8 * j) 8))
        (rPtr + 16#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 lo97 hi97).extractLsb' (8 * j) 8) q := by
    intro q; unfold b20_V_99 b20_V_97 b20_V_95 b20_V_93 b20_V_91 b20_V_88
    simp only [hg98, hg96, hg94, hg92, hg90, hg87, hb98, hb96, hb94, hb92, hb90, hb87,
               ecm_b20_stp98, ecm_b20_stp96, ecm_b20_stp94, ecm_b20_stp92, ecm_b20_stp90, ecm_b20_stp87,
               fun g => storeData_64_onGpr g 8#5 (by decide), fun g => storeData_64_onGpr g 9#5 (by decide),
               fun g => storeData_64_onGpr g 10#5 (by decide), stpLE_eq_pair16]
    have e87_8  : g87[(8#5).toNat]  = lo84 := hr.2.1
    have e87_9  : g87[(9#5).toNat]  = hi84 := hr.2.2.1
    have e90_8  : g90[(8#5).toNat]  = lo88 := hr.2.2.2.2.1
    have e90_10 : g90[(10#5).toNat] = hi88 := hr.2.2.2.2.2.1
    have e92_9  : g92[(9#5).toNat]  = lo91 := hr.2.2.2.2.2.2.2.1
    have e92_8  : g92[(8#5).toNat]  = hi91 := hr.2.2.2.2.2.2.2.2.1
    have e94_10 : g94[(10#5).toNat] = lo93 := hr.2.2.2.2.2.2.2.2.2.2.1
    have e94_8  : g94[(8#5).toNat]  = hi93 := hr.2.2.2.2.2.2.2.2.2.2.2.1
    have e96_9  : g96[(9#5).toNat]  = lo95 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have e96_8  : g96[(8#5).toNat]  = hi95 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have e98_10 : g98[(10#5).toNat] = lo97 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have e98_8  : g98[(8#5).toNat]  = hi97 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    simp only [e87_8, e87_9, e90_8, e90_10, e92_9, e92_8, e94_10, e94_8, e96_9, e96_8, e98_10, e98_8]; rfl
  refine ⟨h88, h91, h93, h95, h97, h99_out, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj; rw [h99]
    have hq1 : ¬ InRange (rPtr + 16#64) 16 (rPtr + BitVec.ofNat 64 j) :=
      fun h => hDisjR (k1 := 1) (k2 := 0) (by omega) (by omega) (by omega) _ h ⟨j, hj, by rw [Nat.mul_zero, BitVec.add_zero]⟩
    rw [patch_outside hq1, BitVec.add_zero, patch_inside hj (by decide)]
  · intro j hj; rw [h99]; rw [patch_inside hj (by decide)]
  · intro j hj; rw [h99]
    have hq : ∀ {k}, k < 6 → k ≠ 2 → ¬ InRange (rPtr + BitVec.ofNat 64 (16 * k)) 16 (rPtr + 32#64 + BitVec.ofNat 64 j) :=
      fun hk hne h => hDisjR hk (by omega) hne _ h ⟨j, hj, rfl⟩
    rw [patch_outside (hq (k := 1) (by omega) (by omega)), patch_outside (hq (k := 0) (by omega) (by omega)),
        patch_outside (hq (k := 3) (by omega) (by omega)), patch_inside hj (by decide)]
  · intro j hj; rw [h99]
    have hq : ∀ {k}, k < 6 → k ≠ 3 → ¬ InRange (rPtr + BitVec.ofNat 64 (16 * k)) 16 (rPtr + 48#64 + BitVec.ofNat 64 j) :=
      fun hk hne h => hDisjR hk (by omega) hne _ h ⟨j, hj, rfl⟩
    rw [patch_outside (hq (k := 1) (by omega) (by omega)), patch_outside (hq (k := 0) (by omega) (by omega)),
        patch_inside hj (by decide)]
  · intro j hj; rw [h99]
    have hq : ∀ {k}, k < 6 → k ≠ 4 → ¬ InRange (rPtr + BitVec.ofNat 64 (16 * k)) 16 (rPtr + 64#64 + BitVec.ofNat 64 j) :=
      fun hk hne h => hDisjR hk (by omega) hne _ h ⟨j, hj, rfl⟩
    rw [patch_outside (hq (k := 1) (by omega) (by omega)), patch_outside (hq (k := 0) (by omega) (by omega)),
        patch_outside (hq (k := 3) (by omega) (by omega)), patch_outside (hq (k := 2) (by omega) (by omega)),
        patch_outside (hq (k := 5) (by omega) (by omega)), patch_inside hj (by decide)]
  · intro j hj; rw [h99]
    have hq : ∀ {k}, k < 6 → k ≠ 5 → ¬ InRange (rPtr + BitVec.ofNat 64 (16 * k)) 16 (rPtr + 80#64 + BitVec.ofNat 64 j) :=
      fun hk hne h => hDisjR hk (by omega) hne _ h ⟨j, hj, rfl⟩
    rw [patch_outside (hq (k := 1) (by omega) (by omega)), patch_outside (hq (k := 0) (by omega) (by omega)),
        patch_outside (hq (k := 3) (by omega) (by omega)), patch_outside (hq (k := 2) (by omega) (by omega)),
        patch_inside hj (by decide)]

set_option maxHeartbeats 4000000 in
private theorem ecm_b20_ret_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr pPtr kPtr retPC : BitVec 64} {dblStack addGeStack cmovStack : Nat}
    {dblPre : BitVec 64 → BitVec 64 → State → Prop}
    {addGePre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop}
    {cmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (hRetCode : E.code (pcAt base 101) 0xd65f03c0#32)
    (s₀ s : State) (res : GejVal)
    (hPre : EcmultPre E base dblStack addGeStack cmovStack dblPre addGePre cmovPre rPtr pPtr kPtr s₀)
    (hg30 : gprAt s₀ 30 = retPC)
    (hFr : EcmFrame s₀ rPtr pPtr s) (hRes : GejMemAt s (s₀.regs.SP_EL0 - 160#64) res) :
    Contract E (pcAt base 84) retPC (fun s' => s' = s)
      (fun t =>
        GejMemAt t rPtr res ∧
        CalleeSavedEq s₀ t ∧
        MemAgreeOn (fun q => Untagged q ∧ ¬ InRange rPtr 96 q) s t) := by
  intro s' hAt heq; subst s'
  let g0 := s₀.regs.gpr; let sp0 := s₀.regs.SP_EL0
  let g := s.regs.gpr; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g (sp0 - 256#64) none V s := by rw [← hFr.sp]; exact atState_of_walk hFr.walk
  have hg19 : g[19] = rPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hFr.x19
  have hr := ecm_b20_regs base (sp0 - 256#64) g none V
    res.z.d0 res.z.d1 g0[22] g0[21] g0[24] g0[23] res.z.d2 res.z.d3 g0[29] g0[30] res.y.d0 res.y.d1 res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19] rPtr hg19
  have hm := ecm_b20_mem base (sp0 - 256#64) g none V
    res.z.d0 res.z.d1 g0[22] g0[21] g0[24] g0[23] res.z.d2 res.z.d3 g0[29] g0[30] res.y.d0 res.y.d1 res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19] rPtr hg19 hPre.rLow
  have hNotR : ∀ {off : Nat}, off + 16 ≤ 256 → ∀ j < 16, ¬ InRange rPtr 96 (sp0 - 256#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    intro off ho j hj hrIn; exact hPre.rDisjFrame _ hrIn ⟨off + j, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩
  have hReadFr : ∀ (V' : Bytes), (∀ q, ¬ InRange rPtr 96 q → V' q = V q) →
      ∀ (off : Nat) (ho : off + 16 ≤ 256) (lo hi : BitVec 64),
      (∀ j < 16, el0ReadByte? s (sp0 - 256#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) = some ((IsaWitness.Release.Export.SvebM1b.pair16 lo hi).extractLsb' (8 * j) 8)) →
      ReadOK s₀ V' (sp0 - 256#64 + BitVec.ofNat 64 off) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo hi) := by
    intro V' hV' off ho lo hi hmem
    have hFrLow : (sp0 - 256#64).toNat + 256 ≤ 2 ^ 55 := by rw [sp_sub_toNat hPre.spGe256]; have := hPre.spLow; omega
    refine { low := by rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
             normal := fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hPre.frameNormal (off + j) (by omega)
             bytes := fun j hj => by rw [hV' _ (hNotR ho j hj)]; dsimp only [V]; rw [el0ReadByte_seeReset]; exact hmem j hj }
  have hOk20 : Block20Ok E s₀ base g (sp0 - 256#64) none V
      res.z.d0 res.z.d1 g0[22] g0[21] g0[24] g0[23] res.z.d2 res.z.d3 g0[29] g0[30] res.y.d0 res.y.d1 res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19] := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [baseOf_sp, ecm_b20_ldp84]
      exact hReadFr V (fun _ _ => rfl) 160 (by omega) res.z.d0 res.z.d1 (fun j hj => by rw [← ecm_acc_64]; exact (pair16_of_feMemAt hRes.2.2).1 j hj)
    · exact stackOK_sp hPre.spAl256
    · rw [baseOf_sp, ecm_b20_ldp85]
      exact hReadFr V (fun _ _ => rfl) 224 (by omega) g0[22] g0[21] (fun j hj => by rw [← gprAt_eq_getElem (by decide), ← gprAt_eq_getElem (by decide)]; exact hFr.saved.2.2.1 j hj)
    · exact stackOK_sp hPre.spAl256
    · rw [baseOf_sp, ecm_b20_ldp86]
      exact hReadFr V (fun _ _ => rfl) 208 (by omega) g0[24] g0[23] (fun j hj => by rw [← gprAt_eq_getElem (by decide), ← gprAt_eq_getElem (by decide)]; exact hFr.saved.2.1 j hj)
    · exact stackOK_sp hPre.spAl256
    · rw [baseOf_gpr _ _ 19#5 (by decide), show (b20_g_87 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)[(19#5).toNat] = rPtr from hr.1, ecm_b20_stp87]; exact (hPre.rWr 64 (by decide)).1
    · rw [baseOf_gpr _ _ 19#5 (by decide), show (b20_g_87 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)[(19#5).toNat] = rPtr from hr.1, ecm_b20_stp87]; exact (hPre.rWr 64 (by decide)).2
    · rw [baseOf_sp, ecm_b20_ldp88]
      exact hReadFr _ hm.1 176 (by omega) res.z.d2 res.z.d3 (fun j hj => by rw [← ecm_acc_80]; exact (pair16_of_feMemAt hRes.2.2).2 j hj)
    · exact stackOK_sp hPre.spAl256
    · rw [baseOf_sp, ecm_b20_ldp89]
      exact hReadFr _ hm.1 192 (by omega) g0[29] g0[30] (fun j hj => by rw [← gprAt_eq_getElem (by decide), ← gprAt_eq_getElem (by decide)]; exact hFr.saved.1 j hj)
    · exact stackOK_sp hPre.spAl256
    · rw [baseOf_gpr _ _ 19#5 (by decide), show (b20_g_90 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)[(19#5).toNat] = rPtr from hr.2.2.2.1, ecm_b20_stp90]; exact (hPre.rWr 80 (by decide)).1
    · rw [baseOf_gpr _ _ 19#5 (by decide), show (b20_g_90 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)[(19#5).toNat] = rPtr from hr.2.2.2.1, ecm_b20_stp90]; exact (hPre.rWr 80 (by decide)).2
    · rw [baseOf_sp, ecm_b20_ldp91]
      exact hReadFr _ hm.2.1 128 (by omega) res.y.d0 res.y.d1 (fun j hj => by rw [← ecm_acc_32]; exact (pair16_of_feMemAt hRes.2.1).1 j hj)
    · exact stackOK_sp hPre.spAl256
    · rw [baseOf_gpr _ _ 19#5 (by decide), show (b20_g_92 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)[(19#5).toNat] = rPtr from hr.2.2.2.2.2.2.1, ecm_b20_stp92]; exact (hPre.rWr 32 (by decide)).1
    · rw [baseOf_gpr _ _ 19#5 (by decide), show (b20_g_92 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)[(19#5).toNat] = rPtr from hr.2.2.2.2.2.2.1, ecm_b20_stp92]; exact (hPre.rWr 32 (by decide)).2
    · rw [baseOf_sp, ecm_b20_ldp93]
      exact hReadFr _ hm.2.2.1 144 (by omega) res.y.d2 res.y.d3 (fun j hj => by rw [← ecm_acc_48]; exact (pair16_of_feMemAt hRes.2.1).2 j hj)
    · exact stackOK_sp hPre.spAl256
    · rw [baseOf_gpr _ _ 19#5 (by decide), show (b20_g_94 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)[(19#5).toNat] = rPtr from hr.2.2.2.2.2.2.2.2.2.1, ecm_b20_stp94]; exact (hPre.rWr 48 (by decide)).1
    · rw [baseOf_gpr _ _ 19#5 (by decide), show (b20_g_94 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)[(19#5).toNat] = rPtr from hr.2.2.2.2.2.2.2.2.2.1, ecm_b20_stp94]; exact (hPre.rWr 48 (by decide)).2
    · rw [baseOf_sp, ecm_b20_ldp95]
      exact hReadFr _ hm.2.2.2.1 96 (by omega) res.x.d0 res.x.d1 (fun j hj => by rw [← ecm_acc_0]; exact (pair16_of_feMemAt hRes.1).1 j hj)
    · exact stackOK_sp hPre.spAl256
    · rw [baseOf_gpr _ _ 19#5 (by decide), show (b20_g_96 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)[(19#5).toNat] = rPtr from hr.2.2.2.2.2.2.2.2.2.2.2.2.1, ecm_b20_stp96]; exact (hPre.rWr 0 (by decide)).1
    · rw [baseOf_gpr _ _ 19#5 (by decide), show (b20_g_96 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)[(19#5).toNat] = rPtr from hr.2.2.2.2.2.2.2.2.2.2.2.2.1, ecm_b20_stp96]; exact (hPre.rWr 0 (by decide)).2
    · rw [baseOf_sp, ecm_b20_ldp97]
      exact hReadFr _ hm.2.2.2.2.1 112 (by omega) res.x.d2 res.x.d3 (fun j hj => by rw [← ecm_acc_16]; exact (pair16_of_feMemAt hRes.1).2 j hj)
    · exact stackOK_sp hPre.spAl256
    · rw [baseOf_gpr _ _ 19#5 (by decide), show (b20_g_98 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)[(19#5).toNat] = rPtr from hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ecm_b20_stp98]; exact (hPre.rWr 16 (by decide)).1
    · rw [baseOf_gpr _ _ 19#5 (by decide), show (b20_g_98 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)[(19#5).toNat] = rPtr from hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ecm_b20_stp98]; exact (hPre.rWr 16 (by decide)).2
    · rw [baseOf_sp, ecm_b20_ldp99]
      exact hReadFr _ hm.2.2.2.2.2.1 240 (by omega) g0[20] g0[19] (fun j hj => by rw [← gprAt_eq_getElem (by decide), ← gprAt_eq_getElem (by decide)]; exact hFr.saved.2.2.2 j hj)
    · exact stackOK_sp hPre.spAl256
  obtain ⟨nb, sb, rb, hAtB, hStB⟩ := block20 E good det s₀ base g (sp0 - 256#64) none V
    res.z.d0 res.z.d1 g0[22] g0[21] g0[24] g0[23] res.z.d2 res.z.d3 g0[29] g0[30] res.y.d0 res.y.d1 res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19] hCode hOk20 s hAt hS
  dsimp only [atSnap, block20_out] at hStB
  have hRet30 : (b20_g_100 base g (sp0 - 256#64) none V res.z.d0 res.z.d1 g0[22] g0[21] g0[24] g0[23] res.z.d2 res.z.d3 g0[29] g0[30] res.y.d0 res.y.d1 res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19])[30] = retPC :=
    hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by rw [← gprAt_eq_getElem (by decide)]; exact hg30)
  obtain ⟨retW, hRetW⟩ : ∃ retW, E.code retPC retW := by rw [← hg30]; exact hPre.retMapped
  obtain ⟨nr, t, rr, hAtRet, hStRet⟩ := stepRetSnap good det hRetCode hRetW hRet30 sb hAtB hStB
  have hRU : ∀ {off : Nat}, off + 16 ≤ 96 → ∀ j < 16, Untagged (rPtr + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    intro off ho j hj; exact untagged_of_inRange hPre.rLow ⟨off + j, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩
  refine ⟨nb + nr, t, rb.append rr, hAtRet,
    ⟨feMemAt_of_pair16
      (fun j hj => by rw [el0ReadByte_of_atState hStRet (untagged_of_inRange hPre.rLow ⟨j, by omega, rfl⟩)]; exact hm.2.2.2.2.2.2.1 j hj)
      (fun j hj => by rw [el0ReadByte_of_atState hStRet (hRU (off := 16) (by omega) j hj)]; exact hm.2.2.2.2.2.2.2.1 j hj),
     feMemAt_of_pair16
      (fun j hj => by rw [el0ReadByte_of_atState hStRet (hRU (off := 32) (by omega) j hj)]; exact hm.2.2.2.2.2.2.2.2.1 j hj)
      (fun j hj => by rw [ecm_r32_16, el0ReadByte_of_atState hStRet (hRU (off := 48) (by omega) j hj)]; exact hm.2.2.2.2.2.2.2.2.2.1 j hj),
     feMemAt_of_pair16
      (fun j hj => by rw [el0ReadByte_of_atState hStRet (hRU (off := 64) (by omega) j hj)]; exact hm.2.2.2.2.2.2.2.2.2.2.1 j hj)
      (fun j hj => by rw [ecm_r64_16, el0ReadByte_of_atState hStRet (hRU (off := 80) (by omega) j hj)]; exact hm.2.2.2.2.2.2.2.2.2.2.2 j hj)⟩,
    ⟨?_, ?_⟩, ?_⟩
  · intro i hlo hhi
    have hi : i < 31 := by omega
    rw [gprAt_of_atState hStRet hi, gprAt_eq_getElem hi]
    by_cases h19 : i = 19
    · subst h19; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    by_cases h20 : i = 20
    · subst h20; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    by_cases h21 : i = 21
    · subst h21; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    by_cases h22 : i = 22
    · subst h22; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    by_cases h23 : i = 23
    · subst h23; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    by_cases h24 : i = 24
    · subst h24; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    by_cases h29 : i = 29
    · subst h29; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    by_cases h30 : i = 30
    · subst h30; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact (hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i hi (by omega) (by omega)).trans
      (by rw [← gprAt_eq_getElem hi, ← gprAt_eq_getElem hi]; exact hFr.csHi i (by omega) (by omega))
  · rw [hStRet.2.2.1]; unfold b20_sp_101
    rw [addImm_sp_val (pcAt base 100) (sp0 - 256#64) _ 31 256, ecm_sp_add256]
  · intro q ⟨hu, hq⟩; rw [el0ReadByte_of_atState hStRet hu, hm.2.2.2.2.2.1 q hq]; dsimp only [V]; rw [el0ReadByte_seeReset]

/-! ## Main Theorem: `ct_ecmult_contract` -/

/-- Binary→math functional correctness of `ct_ecmult` (102 words):
computes `out.toJacPt.toAff = embed (smul M k.val point)` in constant time
via 4 unrolled 64-bit loops, preserving `GejCanonical`, all callee-saved registers,
and all untagged memory outside `rPtr` (96B) and `256 + ecmultCalleeStack` stack scratch. -/
theorem ct_ecmult_contract {E : Env} [FL : FieldLaw Fp] (hc : FpCompat FL)
    {α : Type} (M : AddMonoidLaw α) (embed : α → AffPt Fp) (hzero : embed M.zero = .inf) (hadd : ∀ a b, embed (M.add a b) = affAdd (embed a) (embed b))
    (good : E.Safe) (det : CodeDet E.code)
    {base gejDoublePC gejAddGePC gejCmovPC : BitVec 64}
    {dblStack addGeStack cmovStack : Nat}
    {dblPre : BitVec 64 → BitVec 64 → State → Prop}
    {addGePre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop}
    {cmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (hRetCode : E.code (pcAt base 101) 0xd65f03c0#32)
    (sites : EcmultSites E base gejDoublePC gejAddGePC gejCmovPC)
    (hDbl  : GejDoubleCalleeContract E gejDoublePC dblStack dblPre)
    (hAdd  : GejAddGeCalleeContract E gejAddGePC addGeStack addGePre)
    (hCmov : GejCmovCalleeContract E gejCmovPC cmovStack cmovPre) :
    ∀ (s₀ : State) (retPC rPtr pPtr kPtr : BitVec 64) (p : GeVal) (k : Limbs4) (P : BitVec 64 → Prop),
      GeCanonical p → ∀ point : α, embed point = p.toAffPt →
      (∀ va, P va → Untagged va) →
      (∀ va, P va → ¬ InRange rPtr 96 va) →
      (∀ va, P va → ¬ InStackScratch s₀.regs.SP_EL0 (256 + ecmultCalleeStack dblStack addGeStack cmovStack) va) →
      Contract E (pcAt base 0) retPC
        (fun s =>
          s = s₀ ∧
          EcmultPre E base dblStack addGeStack cmovStack dblPre addGePre cmovPre rPtr pPtr kPtr s ∧
          gprAt s 0 = rPtr ∧ gprAt s 1 = pPtr ∧ gprAt s 2 = kPtr ∧ gprAt s 30 = retPC ∧
          GeMemAt s pPtr p ∧ FeMemAt s kPtr k)
        (fun t =>
          (∃ out : GejVal,
            GejMemAt t rPtr out ∧
            GejCanonical out ∧
            out.toJacPt.toAff = embed (smul M k.val point)) ∧
          CalleeSavedEq s₀ t ∧
          MemAgreeOn P s₀ t) := by
  intro s₀ retPC rPtr pPtr kPtr p k P hCP point hp hP_unt hP_r hP_scr s hAt ⟨heq, hPre, hg0, hg1, hg2, hg30, hP0, hK0⟩
  subst s
  have hKNotS : ∀ q, InRange kPtr 32 q → ¬ InStackScratch s₀.regs.SP_EL0 (256 + ecmultCalleeStack dblStack addGeStack cmovStack) q := fun _ hq => ecm_ptr_notStack hPre hPre.kDisjFrame hPre.kDisjScratch hq
  -- Block 0: prologue + load k.d3 + init acc0
  obtain ⟨n0, s1, r0, hAt1, hFr1, hAcc1, hx21_1, hL1, hS1, hAg0⟩ :=
    ecm_b0_summary good det hCode s₀ k hPre hg0 hg1 hg2 hK0 s₀ hAt rfl
  have hP1 := ecm_geMemAt_of_memAgree hP0 hAg0 (fun q hq => ⟨untagged_of_inRange hPre.pLow hq, fun hf => hPre.pDisjFrame q hq hf⟩)
  have hK1 := feMemAt_of_memAgree_all hK0 hAg0 (fun q hq => ⟨untagged_of_inRange hPre.kLow hq, fun hf => hPre.kDisjFrame q hq hf⟩)
  -- Limb 0 (k.d3)
  have hAff0 : ecmAccInit.toJacPt.toAff = embed (ecmultInner M point k.d3 (ecmultOuter M point k 0) 0) := by
    change ecmAccInit.toJacPt.toAff = embed M.zero; rw [hzero, ecmAccInit_toAff hc]
  obtain ⟨nl0, s2, rl0, hAt2, hFr2, hP2, ⟨acc2, hAcc2, hCA2, hAff2⟩, hx21_2, hEl0⟩ :=
    ecm_limb0_run M embed hadd good det hCode sites hDbl hAdd hCmov s₀ p hCP point hp _ hPre 63 0 rfl s1 ecmAccInit ecmAccInit_canonical hAff0 hFr1 hP1 hAcc1 hx21_1 hL1 hS1 s1 hAt1 rfl
  have hK2 := feMemAt_of_memAgree_all hK1 hEl0 (fun q hq => ⟨untagged_of_inRange hPre.kLow hq, hKNotS q hq⟩)
  -- Block 5 + Limb 1 (k.d2)
  obtain ⟨nb5, s2', rb5, hAt2', hFr2', hx21_2', hL2, hS2, hAg5⟩ :=
    ecm_b5_summary good det hCode s₀ s2 k hPre hFr2 hx21_2 hK2 s2 hAt2 rfl
  have hP2'   := ecm_geMemAt_of_memAgree hP2 hAg5 (fun _ h => untagged_of_inRange hPre.pLow h)
  have hAcc2' := ecm_gejMemAt_of_memAgree hAcc2 hAg5 (fun _ h => untagged_of_inRange (ecm_acc_low hPre.spGe256 hPre.spLow) h)
  have hK2'   := feMemAt_of_memAgree_all hK2 hAg5 (fun _ h => untagged_of_inRange hPre.kLow h)
  obtain ⟨nl1, s3, rl1, hAt3, hFr3, hP3, ⟨acc3, hAcc3, hCA3, hAff3⟩, hx21_3, hEl1⟩ :=
    ecm_limb1_run M embed hadd good det hCode sites hDbl hAdd hCmov s₀ p hCP point hp _ hPre 63 0 rfl s2' acc2 hCA2 hAff2 hFr2' hP2' hAcc2' hx21_2' hL2 hS2 s2' hAt2' rfl
  have hK3 := feMemAt_of_memAgree_all hK2' hEl1 (fun q hq => ⟨untagged_of_inRange hPre.kLow hq, hKNotS q hq⟩)
  -- Block 10 + Limb 2 (k.d1)
  obtain ⟨nb10, s3', rb10, hAt3', hFr3', hx21_3', hL3, hS3, hAg10⟩ :=
    ecm_b10_summary good det hCode s₀ s3 k hPre hFr3 hx21_3 hK3 s3 hAt3 rfl
  have hP3'   := ecm_geMemAt_of_memAgree hP3 hAg10 (fun _ h => untagged_of_inRange hPre.pLow h)
  have hAcc3' := ecm_gejMemAt_of_memAgree hAcc3 hAg10 (fun _ h => untagged_of_inRange (ecm_acc_low hPre.spGe256 hPre.spLow) h)
  have hK3'   := feMemAt_of_memAgree_all hK3 hAg10 (fun _ h => untagged_of_inRange hPre.kLow h)
  obtain ⟨nl2, s4, rl2, hAt4, hFr4, hP4, ⟨acc4, hAcc4, hCA4, hAff4⟩, hx21_4, hEl2⟩ :=
    ecm_limb2_run M embed hadd good det hCode sites hDbl hAdd hCmov s₀ p hCP point hp _ hPre 63 0 rfl s3' acc3 hCA3 hAff3 hFr3' hP3' hAcc3' hx21_3' hL3 hS3 s3' hAt3' rfl
  have hK4 := feMemAt_of_memAgree_all hK3' hEl2 (fun q hq => ⟨untagged_of_inRange hPre.kLow hq, hKNotS q hq⟩)
  -- Block 15 + Limb 3 (k.d0)
  obtain ⟨nb15, s4', rb15, hAt4', hFr4', hL4, hS4, hAg15⟩ :=
    ecm_b15_summary good det hCode s₀ s4 k hPre hFr4 hx21_4 hK4 s4 hAt4 rfl
  have hP4'   := ecm_geMemAt_of_memAgree hP4 hAg15 (fun _ h => untagged_of_inRange hPre.pLow h)
  have hAcc4' := ecm_gejMemAt_of_memAgree hAcc4 hAg15 (fun _ h => untagged_of_inRange (ecm_acc_low hPre.spGe256 hPre.spLow) h)
  obtain ⟨nl3, s5, rl3, hAt5, hFr5, _, ⟨acc5, hAcc5, hCA5, hAff5⟩, hEl3⟩ :=
    ecm_limb3_run M embed hadd good det hCode sites hDbl hAdd hCmov s₀ p hCP point hp _ hPre 63 0 rfl s4' acc4 hCA4 hAff4 hFr4' hP4' hAcc4' hL4 hS4 s4' hAt4' rfl
  -- Block 20 + ret
  obtain ⟨nr, t, rret, hAtRet, hGejR, hCS, hAgRet⟩ :=
    ecm_b20_ret_summary good det hCode hRetCode s₀ s5 acc5 hPre hg30 hFr5 hAcc5 s5 hAt5 rfl
  have hFinal : acc5.toJacPt.toAff = embed (smul M k.val point) := by
    rw [hAff5]
    exact congrArg embed (ecmult_4limb_sound M point k)
  refine ⟨n0 + nl0 + nb5 + nl1 + nb10 + nl2 + nb15 + nl3 + nr, t,
    ((((((((r0.append rl0).append rb5).append rl1).append rb10).append rl2).append rb15).append rl3).append rret),
    hAtRet, ⟨acc5, hGejR, hCA5, hFinal⟩, hCS, ?_⟩
  intro q hq
  have hu := hP_unt q hq
  have hns := hP_scr q hq
  exact (hAgRet q ⟨hu, hP_r q hq⟩).trans
    ((hEl3 q ⟨hu, hns⟩).trans ((hAg15 q hu).trans
    ((hEl2 q ⟨hu, hns⟩).trans ((hAg10 q hu).trans
    ((hEl1 q ⟨hu, hns⟩).trans ((hAg5 q hu).trans
    ((hEl0 q ⟨hu, hns⟩).trans (hAg0 q ⟨hu, fun h => hns (hPre.stackSplit q h)⟩))))))))

end CertiFFI.Programs.Signer.Function.CTKernel.EC
end
