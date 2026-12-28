/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Values
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.BlockGlue
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.TableBridge
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtEcmultGenBlocks

/-!
# Binary→Math Functional Proof: `ct_ecmult_gen` (131 words)

Proves that the compiled AArch64 code of `ct_ecmult_gen` (`CtEcmultGenBlocks.block0..block32`,
4 unrolled 16-nibble constant-time loops over the 4 64-bit limbs of `k`, 24 linked `bl` sites:
16× `ct_gej_double`, 4× `ct_table_select`, 4× `ct_gej_add_ge`, 96-byte struct copy to `rPtr`,
and `ret` at index 130) computes `out.toJacPt.toAff = embed (smul M k.val G)`
(via `ecmultGen_4limb_sound`), preserves `GejCanonical`, all callee-saved registers, and
all untagged memory outside `rPtr` (96B) and `224 + ecmultGenCalleeStack` stack scratch.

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
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtEcmultGen
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtEcmultGenBlocks
open KitMem S3Rebuild S3RebuildCfg SvebM1b CycleKeepsUser

set_option autoImplicit false
set_option maxHeartbeats 1500000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore IsaWitness.Release.Export.SveV1Closed.step_StepFacts

/-! ## Callee Contracts, Linked Sites, & 224-Byte Frame Precondition -/

/-- All 24 linked `bl` call sites of `ct_ecmult_gen` (6 per limb × 4 limbs). -/
structure EcmultGenSites (E : Env) (base gejDoublePC tableSelectPC gejAddGePC : BitVec 64) where
  bl18  : BlSite E (pcAt base 18)  gejDoublePC
  bl21  : BlSite E (pcAt base 21)  gejDoublePC
  bl24  : BlSite E (pcAt base 24)  gejDoublePC
  bl27  : BlSite E (pcAt base 27)  gejDoublePC
  bl31  : BlSite E (pcAt base 31)  tableSelectPC
  bl35  : BlSite E (pcAt base 35)  gejAddGePC
  bl43  : BlSite E (pcAt base 43)  gejDoublePC
  bl46  : BlSite E (pcAt base 46)  gejDoublePC
  bl49  : BlSite E (pcAt base 49)  gejDoublePC
  bl52  : BlSite E (pcAt base 52)  gejDoublePC
  bl56  : BlSite E (pcAt base 56)  tableSelectPC
  bl60  : BlSite E (pcAt base 60)  gejAddGePC
  bl68  : BlSite E (pcAt base 68)  gejDoublePC
  bl71  : BlSite E (pcAt base 71)  gejDoublePC
  bl74  : BlSite E (pcAt base 74)  gejDoublePC
  bl77  : BlSite E (pcAt base 77)  gejDoublePC
  bl81  : BlSite E (pcAt base 81)  tableSelectPC
  bl85  : BlSite E (pcAt base 85)  gejAddGePC
  bl93  : BlSite E (pcAt base 93)  gejDoublePC
  bl96  : BlSite E (pcAt base 96)  gejDoublePC
  bl99  : BlSite E (pcAt base 99)  gejDoublePC
  bl102 : BlSite E (pcAt base 102) gejDoublePC
  bl106 : BlSite E (pcAt base 106) tableSelectPC
  bl110 : BlSite E (pcAt base 110) gejAddGePC

/-- Maximum callee stack scratch depth used by `ct_ecmult_gen`. -/
def ecmultGenCalleeStack (dblStack tsStack addGeStack : Nat) : Nat :=
  Nat.max dblStack (Nat.max tsStack addGeStack)

/-- Entry precondition for `ct_ecmult_gen(rPtr, kPtr)`. -/
structure EcmultGenPre (E : Env) (base : BitVec 64)
    (dblStack tsStack addGeStack : Nat)
    (dblPre : BitVec 64 → BitVec 64 → State → Prop)
    (tsPre : BitVec 64 → State → Prop)
    (addGePre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop)
    (rPtr kPtr : BitVec 64) (s₀ : State) : Prop where
  spAl224 : (s₀.regs.SP_EL0 - 224#64 != ArmFull.Functions.Align_bits (s₀.regs.SP_EL0 - 224#64) 16) = false
  spGe224 : 224 ≤ s₀.regs.SP_EL0.toNat
  spLow   : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55
  wrFrame : ∀ off ∈ ([80, 96, 112, 128, 144, 160, 176, 192, 208] : List Nat),
    WriteNormalOK E s₀ (s₀.regs.SP_EL0 - 224#64 + BitVec.ofNat 64 off) 16 ∧
    Mem.Store.isAligned (s₀.regs.SP_EL0 - 224#64 + BitVec.ofNat 64 off) 8 = true
  rLow : rPtr.toNat + 96 ≤ 2 ^ 55
  kLow : kPtr.toNat + 32 ≤ 2 ^ 55
  frameNormal : ∀ j < 224,
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀) (s₀.regs.SP_EL0 - 224#64 + BitVec.ofNat 64 j)
  kNormal : ∀ j < 32,
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s₀) (kPtr + BitVec.ofNat 64 j)
  kAl  : ∀ off ∈ ([0, 8, 16, 24] : List Nat), Mem.Store.isAligned (kPtr + BitVec.ofNat 64 off) 8 = true
  rWr  : ∀ off ∈ ([0, 16, 32, 48, 64, 80] : List Nat),
    WriteNormalOK E s₀ (rPtr + BitVec.ofNat 64 off) 16 ∧
    Mem.Store.isAligned (rPtr + BitVec.ofNat 64 off) 8 = true
  rDisjFrame : DisjointRange rPtr 96 (s₀.regs.SP_EL0 - 224#64) 224
  kDisjFrame : DisjointRange kPtr 32 (s₀.regs.SP_EL0 - 224#64) 224
  kDisjScratch : DisjointRange kPtr 32
    (s₀.regs.SP_EL0 - 224#64 - BitVec.ofNat 64 (ecmultGenCalleeStack dblStack tsStack addGeStack))
    (ecmultGenCalleeStack dblStack tsStack addGeStack)
  frameDisjScratch : DisjointRange (s₀.regs.SP_EL0 - 224#64) 224
    (s₀.regs.SP_EL0 - 224#64 - BitVec.ofNat 64 (ecmultGenCalleeStack dblStack tsStack addGeStack))
    (ecmultGenCalleeStack dblStack tsStack addGeStack)
  brLow38  : (Table.destination (pcAt base 38)  (⟨524266, 1⟩ : Branch.BCond.Fields).imm19).toNat < 2 ^ 55
  brLow63  : (Table.destination (pcAt base 63)  (⟨524266, 1⟩ : Branch.BCond.Fields).imm19).toNat < 2 ^ 55
  brLow88  : (Table.destination (pcAt base 88)  (⟨524266, 1⟩ : Branch.BCond.Fields).imm19).toNat < 2 ^ 55
  brLow113 : (Table.destination (pcAt base 113) (⟨524266, 1⟩ : Branch.BCond.Fields).imm19).toNat < 2 ^ 55
  calleePre : ∀ s, Walks (seeReset s₀) (seeReset s) → (∃ w, E.code (gprAt s 30) w) → s.regs.SP_EL0 = s₀.regs.SP_EL0 - 224#64 →
    dblPre (s₀.regs.SP_EL0 - 144#64) (s₀.regs.SP_EL0 - 144#64) s ∧
    (MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (224 + ecmultGenCalleeStack dblStack tsStack addGeStack) q) s₀ s →
      tsPre (s₀.regs.SP_EL0 - 216#64) s) ∧
    addGePre (s₀.regs.SP_EL0 - 144#64) (s₀.regs.SP_EL0 - 144#64) (s₀.regs.SP_EL0 - 216#64) s
  retMapped : ∃ retW, E.code (gprAt s₀ 30) retW
  stackSplit : ∀ va, InRange (s₀.regs.SP_EL0 - 224#64) 224 va →
    InStackScratch s₀.regs.SP_EL0 (224 + ecmultGenCalleeStack dblStack tsStack addGeStack) va
  scratchSplit : ∀ d ≤ ecmultGenCalleeStack dblStack tsStack addGeStack, ∀ va,
    InStackScratch (s₀.regs.SP_EL0 - 224#64) d va →
    InStackScratch s₀.regs.SP_EL0 (224 + ecmultGenCalleeStack dblStack tsStack addGeStack) va

/-! ## Top-Level BitVec, Frame, & Instruction Helpers (Zero Inline `bv_omega`!) -/

private theorem ecgen_pcAt_step (base : BitVec 64) (i : Nat) :
    pcAt base i + 4#64 = pcAt base (i + 1) := by
  unfold pcAt; rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

private theorem ecgen_sp_sub224 (sp0 : BitVec 64) : sp0 - BitVec.ofNat 64 (224 : BitVec 12).toNat = sp0 - 224#64 := by bv_omega
private theorem ecgen_sp_add224 (sp0 : BitVec 64) : sp0 - 224#64 + BitVec.ofNat 64 (224 : BitVec 12).toNat = sp0 := by bv_omega
private theorem ecgen_sp_add8   (sp0 : BitVec 64) : sp0 - 224#64 + BitVec.ofNat 64 (8 : BitVec 12).toNat = sp0 - 216#64 := by bv_omega
private theorem ecgen_sp_add80  (sp0 : BitVec 64) : sp0 - 224#64 + BitVec.ofNat 64 (80 : BitVec 12).toNat = sp0 - 144#64 := by bv_omega
private theorem ecgen_sp_add176 (sp0 : BitVec 64) : sp0 - 224#64 + BitVec.ofNat 64 (176 : BitVec 12).toNat = sp0 - 48#64 := by bv_omega
private theorem ecgen_acc_0  (sp0 : BitVec 64) : sp0 - 144#64 = sp0 - 224#64 + 80#64 := by bv_omega
private theorem ecgen_acc_16 (sp0 : BitVec 64) : sp0 - 144#64 + 16#64 = sp0 - 224#64 + 96#64 := by bv_omega
private theorem ecgen_acc_32 (sp0 : BitVec 64) : sp0 - 144#64 + 32#64 = sp0 - 224#64 + 112#64 := by bv_omega
private theorem ecgen_acc_48 (sp0 : BitVec 64) : sp0 - 144#64 + 32#64 + 16#64 = sp0 - 224#64 + 128#64 := by bv_omega
private theorem ecgen_acc_64 (sp0 : BitVec 64) : sp0 - 144#64 + 64#64 = sp0 - 224#64 + 144#64 := by bv_omega
private theorem ecgen_acc_80 (sp0 : BitVec 64) : sp0 - 144#64 + 64#64 + 16#64 = sp0 - 224#64 + 160#64 := by bv_omega
private theorem ecgen_r32_16 (r : BitVec 64) : r + 32#64 + 16#64 = r + 48#64 := by bv_omega
private theorem ecgen_r64_16 (r : BitVec 64) : r + 64#64 + 16#64 = r + 80#64 := by bv_omega
private theorem ecgen_sub_add (sp : BitVec 64) (d : Nat) :
    sp - BitVec.ofNat 64 (224 + d) = sp - 224#64 - BitVec.ofNat 64 d := by
  rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 d = x; bv_omega
private theorem ecgen_sub_add_cancel (sp : BitVec 64) (d : Nat) :
    sp - BitVec.ofNat 64 (224 + d) + BitVec.ofNat 64 d = sp - 224#64 := by
  rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 d = x; bv_omega

private theorem ecgen_pt_low {sp0 : BitVec 64} (hGe : 224 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55) :
    (sp0 - 216#64).toNat + 72 ≤ 2 ^ 55 := by rw [sp_sub_toNat (by omega)]; omega

private theorem ecgen_acc_low {sp0 : BitVec 64} (hGe : 224 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55) :
    (sp0 - 144#64).toNat + 96 ≤ 2 ^ 55 := by rw [sp_sub_toNat (by omega)]; omega

private theorem ecgen_save_low {sp0 : BitVec 64} (hGe : 224 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55) :
    (sp0 - 48#64).toNat + 48 ≤ 2 ^ 55 := by rw [sp_sub_toNat (by omega)]; omega

private theorem ecgen_pt_inFrame (sp0 : BitVec 64) {q : BitVec 64} (hq : InRange (sp0 - 216#64) 72 q) :
    InRange (sp0 - 224#64) 224 q := by
  obtain ⟨j, hj, rfl⟩ := hq
  exact ⟨8 + j, by omega, by rw [BitVec.ofNat_add, ← BitVec.add_assoc, show sp0 - 224#64 + 8#64 = sp0 - 216#64 by bv_omega]⟩

private theorem ecgen_acc_inFrame (sp0 : BitVec 64) {q : BitVec 64} (hq : InRange (sp0 - 144#64) 96 q) :
    InRange (sp0 - 224#64) 224 q := by
  obtain ⟨j, hj, rfl⟩ := hq
  exact ⟨80 + j, by omega, by rw [BitVec.ofNat_add, ← BitVec.add_assoc, show sp0 - 224#64 + 80#64 = sp0 - 144#64 by bv_omega]⟩

private theorem ecgen_save_inFrame (sp0 : BitVec 64) {q : BitVec 64} (hq : InRange (sp0 - 48#64) 48 q) :
    InRange (sp0 - 224#64) 224 q := by
  obtain ⟨j, hj, rfl⟩ := hq
  exact ⟨176 + j, by omega, by rw [BitVec.ofNat_add, ← BitVec.add_assoc, show sp0 - 224#64 + 176#64 = sp0 - 48#64 by bv_omega]⟩

private theorem ecgen_disj_pt_acc {sp0 : BitVec 64} (hGe : 224 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55) :
    DisjointRange (sp0 - 216#64) 72 (sp0 - 144#64) 96 := by
  have hFrLow : (sp0 - 224#64).toNat + 224 ≤ 2 ^ 55 := by rw [sp_sub_toNat hGe]; omega
  intro q h1 h2
  exact range_sub_disj hFrLow (off1 := 8) (len1 := 72) (off2 := 80) (len2 := 96) (by omega) (by omega) (by omega) q
    (by rwa [show sp0 - 224#64 + BitVec.ofNat 64 8 = sp0 - 216#64 by bv_omega])
    (by rwa [show sp0 - 224#64 + BitVec.ofNat 64 80 = sp0 - 144#64 by bv_omega])

private theorem ecgen_disj_pt_save {sp0 : BitVec 64} (hGe : 224 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55) :
    DisjointRange (sp0 - 216#64) 72 (sp0 - 48#64) 48 := by
  have hFrLow : (sp0 - 224#64).toNat + 224 ≤ 2 ^ 55 := by rw [sp_sub_toNat hGe]; omega
  intro q h1 h2
  exact range_sub_disj hFrLow (off1 := 8) (len1 := 72) (off2 := 176) (len2 := 48) (by omega) (by omega) (by omega) q
    (by rwa [show sp0 - 224#64 + BitVec.ofNat 64 8 = sp0 - 216#64 by bv_omega])
    (by rwa [show sp0 - 224#64 + BitVec.ofNat 64 176 = sp0 - 48#64 by bv_omega])

private theorem ecgen_disj_acc_save {sp0 : BitVec 64} (hGe : 224 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55) :
    DisjointRange (sp0 - 144#64) 96 (sp0 - 48#64) 48 := by
  have hFrLow : (sp0 - 224#64).toNat + 224 ≤ 2 ^ 55 := by rw [sp_sub_toNat hGe]; omega
  intro q h1 h2
  exact range_sub_disj hFrLow (off1 := 80) (len1 := 96) (off2 := 176) (len2 := 48) (by omega) (by omega) (by omega) q
    (by rwa [show sp0 - 224#64 + BitVec.ofNat 64 80 = sp0 - 144#64 by bv_omega])
    (by rwa [show sp0 - 224#64 + BitVec.ofNat 64 176 = sp0 - 48#64 by bv_omega])

private theorem ecgen_k_notStack {E : Env} {base rPtr kPtr : BitVec 64}
    {dblStack tsStack addGeStack : Nat}
    {dblPre : BitVec 64 → BitVec 64 → State → Prop}
    {tsPre : BitVec 64 → State → Prop}
    {addGePre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop}
    {s₀ : State} (hPre : EcmultGenPre E base dblStack tsStack addGeStack dblPre tsPre addGePre rPtr kPtr s₀)
    {q : BitVec 64} (hq : InRange kPtr 32 q) :
    ¬ InStackScratch s₀.regs.SP_EL0 (224 + ecmultGenCalleeStack dblStack tsStack addGeStack) q := by
  intro ⟨j, hj, hqj⟩
  let d := ecmultGenCalleeStack dblStack tsStack addGeStack
  by_cases hlt : j < d
  · exact hPre.kDisjScratch q hq ⟨j, hlt, by rw [hqj, ecgen_sub_add]⟩
  · refine hPre.kDisjFrame q hq ⟨j - d, by omega, ?_⟩
    rw [hqj]
    have h1 : BitVec.ofNat 64 j = BitVec.ofNat 64 d + BitVec.ofNat 64 (j - d) := by
      rw [← BitVec.ofNat_add, Nat.add_sub_cancel' (by omega)]
    rw [h1, ← BitVec.add_assoc, ecgen_sub_add_cancel]

private theorem ecgen_gejMemAt_of_memAgree {s t : State} {ptr : BitVec 64} {v : GejVal}
    {P : BitVec 64 → Prop} (hg : GejMemAt s ptr v) (hag : MemAgreeOn P s t)
    (hin : ∀ va, InRange ptr 96 va → P va) : GejMemAt t ptr v :=
  ⟨feMemAt_of_memAgree_all hg.1 hag (fun _ h => hin _ (inRange_sub (off := 0) (len := 32) (total := 96) (by omega) (by simpa using h))),
   feMemAt_of_memAgree_all hg.2.1 hag (fun _ h => hin _ (inRange_sub (off := 32) (len := 32) (total := 96) (by omega) h)),
   feMemAt_of_memAgree_all hg.2.2 hag (fun _ h => hin _ (inRange_sub (off := 64) (len := 32) (total := 96) (by omega) h))⟩

private theorem ecgen_geMemAt_of_memAgree {s t : State} {ptr : BitVec 64} {v : GeVal}
    {P : BitVec 64 → Prop} (hg : GeMemAt s ptr v) (hag : MemAgreeOn P s t)
    (hin : ∀ va, InRange ptr 72 va → P va) : GeMemAt t ptr v :=
  ⟨feMemAt_of_memAgree_all hg.1 hag (fun _ h => hin _ (inRange_sub (off := 0) (len := 32) (total := 72) (by omega) (by simpa using h))),
   feMemAt_of_memAgree_all hg.2.1 hag (fun _ h => hin _ (inRange_sub (off := 32) (len := 32) (total := 72) (by omega) h)),
   fun j hj => by rw [hag _ (hin _ ⟨64 + j, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩)]; exact hg.2.2 j hj⟩

/-! ## Instruction Value Lemmas (`movz`, `lsrv`, `and #0xf`, `cmn #4`) -/

private theorem stackOK_sp {sp : BitVec 64}
    (h : (sp != ArmFull.Functions.Align_bits sp 16) = false) : stackOK sp 31#5 :=
  fun _ => h

private theorem storeData_64_xzr (g : Vector (BitVec 64) 31) :
    IsaWitness.Forms.Impl.LdstKit.storeData 64 31#5 (IsaWitness.Release.Export.KitL1.onGpr g) = 0#64 := by
  unfold IsaWitness.Forms.Impl.LdstKit.storeData IsaWitness.Release.Export.KitL1.onGpr Sail.BitVec.castWidth; simp

private theorem ecgen_movz_1 (rd : BitVec 5) (g : Vector (BitVec 64) 31) :
    IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨0, 0, 1, rd⟩ : MoveWide.Fields) g = 1#64 := by
  unfold IsaWitness.Release.Export.KitL1.moveWideG MoveWide.moveResult
  simp only [show ((0 : BitVec 1) = 1#1) ↔ False by decide, show (ArmFull.MoveWideOp.MoveWideOp_Z == ArmFull.MoveWideOp.MoveWideOp_N) = true ↔ False by decide, show (ArmFull.MoveWideOp.MoveWideOp_Z == ArmFull.MoveWideOp.MoveWideOp_K) = true ↔ False by decide, ↓reduceIte]; decide

private theorem ecgen_movz_60 (rd : BitVec 5) (g : Vector (BitVec 64) 31) :
    IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z (⟨0, 0, 60, rd⟩ : MoveWide.Fields) g = BitVec.ofNat 64 (4 * 15) := by
  unfold IsaWitness.Release.Export.KitL1.moveWideG MoveWide.moveResult
  simp only [show ((0 : BitVec 1) = 1#1) ↔ False by decide, show (ArmFull.MoveWideOp.MoveWideOp_Z == ArmFull.MoveWideOp.MoveWideOp_N) = true ↔ False by decide, show (ArmFull.MoveWideOp.MoveWideOp_Z == ArmFull.MoveWideOp.MoveWideOp_K) = true ↔ False by decide, ↓reduceIte]; decide

private theorem ecgen_lsrv_val (rm rn rd : BitVec 5) (hrm : rm.toNat < 31) (hrn : rn.toNat < 31)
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

private theorem ecgen_and15_val (g : Vector (BitVec 64) 31) :
    Sail.BitVec.zeroExtend
      (IsaWitness.Release.Export.KitL1.logicalImmG .LogicalOp_AND 8#5
        ((LogicalImm.masks (⟨1, 1, 0, 3, 8, 1⟩ : MaskImmediate.Fields)).get (by decide +kernel)).1 g) 64 =
    g[8] &&& 15#64 := by
  have hgen : ∀ (w : Nat) (hw : w = 64) (m : BitVec w), m.toNat = 15 →
      Sail.BitVec.zeroExtend (IsaWitness.Release.Export.KitL1.logicalImmG .LogicalOp_AND 8#5 m g) 64 = g[8] &&& 15#64 := by
    intro w hw m hm; subst hw
    have hm15 : m = 15#64 := BitVec.eq_of_toNat_eq hm
    rw [hm15]; unfold IsaWitness.Release.Export.KitL1.logicalImmG Sail.BitVec.zeroExtend IsaWitness.Release.Export.KitL1.logicalOperandG
    simp only [BitVec.setWidth_eq]; rfl
  exact hgen _ (by decide) _ (by decide +kernel)

private theorem ecgen_nibble_lt16 (limb : BitVec 64) (s : Nat) :
    ((limb >>> s) &&& 15#64).toNat < 16 := by
  have h1 : (limb >>> s).toNat &&& 15 ≤ 15 := Nat.and_le_right
  have h2 : ((limb >>> s) &&& 15#64).toNat = (limb >>> s).toNat &&& 15 := by
    rw [BitVec.toNat_and]; rfl
  omega

private theorem ecgen_nibble_eq (limb : BitVec 64) (rem : Nat) (hrem : rem < 16) :
    ((limb >>> ((BitVec.ofNat 64 (4 * rem)).toNat % 64)) &&& 15#64).toNat =
    limbNibble limb (15 - rem) := by
  have hsh : (BitVec.ofNat 64 (4 * rem)).toNat % 64 = 4 * rem := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hsh, limbNibble_eq]
  have h60 : 60 - 4 * (15 - rem) = 4 * rem := by omega
  rw [h60, BitVec.toNat_and, BitVec.toNat_ushiftRight]
  change (limb.toNat >>> (4 * rem)) &&& 15 = (limb.toNat / 2 ^ (4 * rem)) % 16
  rw [Nat.shiftRight_eq_div_pow, show 15 = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

private theorem ecgen_cmn4_ne_true_fin : ∀ rem : Fin 15,
    condHolds (⟨524266, 1⟩ : Branch.BCond.Fields).cond
      (ArmFull.Functions.AddWithCarry (BitVec.ofNat 64 (4 * rem.val)) (AddSubImm.opnd2 false 4#64) (AddSubImm.cin false)).2 = true := by
  decide

private theorem ecgen_cmn4_ne_true (pc sp : BitVec 64) (g : Vector (BitVec 64) 31)
    (r : BitVec 5) (hr : r.toNat < 31) (rem : Nat) (hrem : rem < 15)
    (hgr : g[r.toNat] = BitVec.ofNat 64 (4 * rem)) :
    condHolds (⟨524266, 1⟩ : Branch.BCond.Fields).cond
      (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 31, r, 4, 0⟩ : AddSubImm.Fields) (snapRegs pc g sp 0#4)).2 = true := by
  have hfl : (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 31, r, 4, 0⟩ : AddSubImm.Fields) (snapRegs pc g sp 0#4)).2 =
      (ArmFull.Functions.AddWithCarry (BitVec.ofNat 64 (4 * rem)) (AddSubImm.opnd2 false 4#64) (AddSubImm.cin false)).2 := by
    change (ArmFull.Functions.AddWithCarry (IsaWitness.Release.Export.KitL1.op64U r (snapRegs pc g sp 0#4))
      (AddSubImm.opnd2 false (AddSubImm.immOf 4#12 0#1)) (AddSubImm.cin false)).2 = _
    have hop : IsaWitness.Release.Export.KitL1.op64U r (snapRegs pc g sp 0#4) = BitVec.ofNat 64 (4 * rem) := by
      simp only [IsaWitness.Release.Export.KitL1.op64U, snapRegs, hr, ↓reduceDIte]; exact hgr
    rw [hop]; congr 2
  rw [hfl]; exact ecgen_cmn4_ne_true_fin ⟨rem, hrem⟩

private theorem ecgen_cmn4_ne_false (pc sp : BitVec 64) (g : Vector (BitVec 64) 31)
    (r : BitVec 5) (hr : r.toNat < 31)
    (hgr : g[r.toNat] = 0#64 - 4#64) :
    condHolds (⟨524266, 1⟩ : Branch.BCond.Fields).cond
      (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 31, r, 4, 0⟩ : AddSubImm.Fields) (snapRegs pc g sp 0#4)).2 = false := by
  have hfl : (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, 31, r, 4, 0⟩ : AddSubImm.Fields) (snapRegs pc g sp 0#4)).2 =
      (ArmFull.Functions.AddWithCarry (0#64 - 4#64) (AddSubImm.opnd2 false 4#64) (AddSubImm.cin false)).2 := by
    change (ArmFull.Functions.AddWithCarry (IsaWitness.Release.Export.KitL1.op64U r (snapRegs pc g sp 0#4))
      (AddSubImm.opnd2 false (AddSubImm.immOf 4#12 0#1)) (AddSubImm.cin false)).2 = _
    have hop : IsaWitness.Release.Export.KitL1.op64U r (snapRegs pc g sp 0#4) = 0#64 - 4#64 := by
      simp only [IsaWitness.Release.Export.KitL1.op64U, snapRegs, hr, ↓reduceDIte]; exact hgr
    rw [hop]; congr 2
  rw [hfl]; decide

private theorem ecgen_sub4_step (rem : Nat) :
    BitVec.ofNat 64 (4 * (rem + 1)) - BitVec.ofNat 64 (4 : BitVec 12).toNat = BitVec.ofNat 64 (4 * rem) := by
  have : 4 * (rem + 1) = 4 * rem + 4 := by omega
  rw [this, BitVec.ofNat_add]; change BitVec.ofNat 64 (4 * rem) + 4#64 - 4#64 = _; bv_omega

private theorem ecgen_sub4_zero :
    BitVec.ofNat 64 (4 * 0) - BitVec.ofNat 64 (4 : BitVec 12).toNat = 0#64 - 4#64 := by decide

/-! ## Compact Frame Invariant & Saved Registers -/

/-- Saved callee-saved registers `[sp0 - 48, sp0)` in `ct_ecmult_gen`:
`[sp+176] = (x29, x30)`, `[sp+192] = (x22, x21)`, `[sp+208] = (x20, x19)`. -/
private def EcmultGenSaved (s : State) (sp0 x29 x30 x22 x21 x20 x19 : BitVec 64) : Prop :=
  (∀ j < 16, el0ReadByte? s (sp0 - 224#64 + 176#64 + BitVec.ofNat 64 j) = some ((IsaWitness.Release.Export.SvebM1b.pair16 x29 x30).extractLsb' (8 * j) 8)) ∧
  (∀ j < 16, el0ReadByte? s (sp0 - 224#64 + 192#64 + BitVec.ofNat 64 j) = some ((IsaWitness.Release.Export.SvebM1b.pair16 x22 x21).extractLsb' (8 * j) 8)) ∧
  (∀ j < 16, el0ReadByte? s (sp0 - 224#64 + 208#64 + BitVec.ofNat 64 j) = some ((IsaWitness.Release.Export.SvebM1b.pair16 x20 x19).extractLsb' (8 * j) 8))

private theorem ecgenSaved_of_memAgree {s₀ s t : State} {P : BitVec 64 → Prop}
    (hSv : EcmultGenSaved s s₀.regs.SP_EL0 (gprAt s₀ 29) (gprAt s₀ 30) (gprAt s₀ 22) (gprAt s₀ 21) (gprAt s₀ 20) (gprAt s₀ 19))
    (hAg : MemAgreeOn P s t)
    (hIn : ∀ va, InRange (s₀.regs.SP_EL0 - 48#64) 48 va → P va) :
    EcmultGenSaved t s₀.regs.SP_EL0 (gprAt s₀ 29) (gprAt s₀ 30) (gprAt s₀ 22) (gprAt s₀ 21) (gprAt s₀ 20) (gprAt s₀ 19) := by
  have h1 : ∀ off, off + 16 ≤ 48 → ∀ j < 16, P (s₀.regs.SP_EL0 - 224#64 + BitVec.ofNat 64 (176 + off) + BitVec.ofNat 64 j) := by
    intro off ho j hj
    refine hIn _ ⟨off + j, by omega, ?_⟩
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, show s₀.regs.SP_EL0 - 224#64 + 176#64 = s₀.regs.SP_EL0 - 48#64 by bv_omega,
        BitVec.add_assoc, BitVec.ofNat_add]
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [hAg _ (h1 0 (by omega) j hj)]; exact hSv.1 j hj
  · rw [hAg _ (h1 16 (by omega) j hj)]; exact hSv.2.1 j hj
  · rw [hAg _ (h1 32 (by omega) j hj)]; exact hSv.2.2 j hj

/-- Base frame state preserved across all 4 limb loops. -/
private structure EcGenFrame (s₀ : State) (rPtr : BitVec 64) (s : State) : Prop where
  walk  : Walks (seeReset s₀) (seeReset s)
  sp    : s.regs.SP_EL0 = s₀.regs.SP_EL0 - 224#64
  x19   : gprAt s 19 = rPtr
  saved : EcmultGenSaved s s₀.regs.SP_EL0 (gprAt s₀ 29) (gprAt s₀ 30) (gprAt s₀ 22) (gprAt s₀ 21) (gprAt s₀ 20) (gprAt s₀ 19)
  csHi  : ∀ i, 23 ≤ i → i ≤ 28 → gprAt s i = gprAt s₀ i

/-- Initial accumulator `{ x := 0, y := 1, z := 0 }` (point at infinity). -/
private def accInitVal : GejVal :=
  { x := { d0 := 0#64, d1 := 0#64, d2 := 0#64, d3 := 0#64 }
    y := { d0 := 1#64, d1 := 0#64, d2 := 0#64, d3 := 0#64 }
    z := { d0 := 0#64, d1 := 0#64, d2 := 0#64, d3 := 0#64 } }

private theorem accInitVal_canonical : GejCanonical accInitVal := by
  refine ⟨?_, ?_, ?_⟩ <;> (unfold FeCanonical Math.PseudoMersenne256.Canonical feC accInitVal Limbs4.val; decide)

private theorem affAdd_self_eq_affDouble [FL : FieldLaw Fp] (P : AffPt Fp) :
    affAdd P P = affDouble P := by
  cases P <;> simp [affAdd, affDouble]

private theorem accInitVal_toAff [FL : FieldLaw Fp] (hc : FpCompat FL) :
    accInitVal.toJacPt.toAff = .inf := by
  unfold GejVal.toJacPt JacPt.toAff
  have hz : feToFp accInitVal.z = FL.zero := (toFp_eq_zero_iff hc accInitVal.z).2 (by decide)
  simp [hz]

/-! ## Generic Callee Call Helpers (`ct_gej_double`, `ct_table_select`, `ct_gej_add_ge`) -/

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
      have hA' := ecgen_gejMemAt_of_memAgree hA hagree (fun va h => untagged_of_inRange hALow h)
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

private theorem call_table_select {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {blPC tsPC outPtr idx : BitVec 64} {tbl : Nat → GeVal}
    {tsStack : Nat} {tsPre : BitVec 64 → State → Prop}
    (bl : BlSite E blPC tsPC)
    (hTS : TableSelectCalleeContract E tsPC tbl tsStack tsPre)
    (s₀ s_entry : State) (P : BitVec 64 → Prop)
    (hW : Walks (seeReset s₀) (seeReset s_entry))
    (hidx : idx.toNat < 16)
    (hP_unt : ∀ va, P va → Untagged va)
    (hP_out : ∀ va, P va → ¬ InRange outPtr 72 va)
    (hP_scr : ∀ va, P va → ¬ InStackScratch s_entry.regs.SP_EL0 tsStack va)
    (hPre : ∀ sp, Walks (seeReset s₀) (seeReset sp) → (∃ w, E.code (gprAt sp 30) w) → sp.regs.SP_EL0 = s_entry.regs.SP_EL0 →
      MemAgreeOn Untagged s_entry sp → tsPre outPtr sp)
    (hx0 : gprAt s_entry 0 = outPtr) (hx1 : gprAt s_entry 1 = idx) :
    Contract E blPC (blPC + 4#64) (fun s' => s' = s_entry)
      (fun t => Walks (seeReset s₀) (seeReset t) ∧
        GeMemAt t outPtr (tbl idx.toNat) ∧
        t.regs.SP_EL0 = s_entry.regs.SP_EL0 ∧
        (∀ i, 19 ≤ i → i ≤ 29 → gprAt t i = gprAt s_entry i) ∧
        MemAgreeOn P s_entry t) := by
  intro s' hAt heq; subst s'
  have cCall := stepBlCall good det bl
    (s₀ := s₀) (g := s_entry.regs.gpr) (sp := s_entry.regs.SP_EL0)
    (fl := none) (V := el0ReadByte? (seeReset s_entry))
    (Q := fun s_pre t => GeMemAt t outPtr (tbl idx.toNat) ∧ CalleeSavedEq s_pre t ∧ MemAgreeOn P s_pre t)
    (fun s_pre hSt_pre => by
      have hsp_pre : s_pre.regs.SP_EL0 = s_entry.regs.SP_EL0 := hSt_pre.2.2.1
      have hc := hTS s_pre (blPC + 4#64) outPtr idx P hidx hP_unt hP_out (fun va h => by rw [hsp_pre]; exact hP_scr va h)
      refine Contract.conseq (fun s'' hs'' => ?_) hc (fun _ hq => hq)
      subst s''
      refine ⟨rfl, hPre s_pre hSt_pre.1 (by rw [gprAt_of_atState hSt_pre (by decide), Vector.getElem_set_self]; exact bl.resume) hsp_pre
        (fun q hu => by rw [el0ReadByte_of_atState hSt_pre hu, el0ReadByte_seeReset]), ?_, ?_, ?_⟩
      · rw [gprAt_of_atState hSt_pre (by decide), getElem_set_ne _ (by decide) (by decide) (by decide), ← gprAt_eq_getElem (by decide)]; exact hx0
      · rw [gprAt_of_atState hSt_pre (by decide), getElem_set_ne _ (by decide) (by decide) (by decide), ← gprAt_eq_getElem (by decide)]; exact hx1
      · rw [gprAt_of_atState hSt_pre (by decide)]; simp)
  obtain ⟨nc, t, rc, hAt', s_pre, hSt_pre, ⟨hRes, hCS, hMem⟩, hWt⟩ := cCall s_entry hAt (atState_of_walk hW)
  refine ⟨nc, t, rc, hAt', hWt, hRes, hCS.2.trans hSt_pre.2.2.1, ?_, ?_⟩
  · intro i hlo hhi; have hi : i < 31 := by omega
    have hcs := hCS.1 i hlo (by omega)
    rw [gprAt_of_atState hSt_pre hi, getElem_set_ne _ (by decide) hi (by omega), ← gprAt_eq_getElem hi] at hcs
    exact hcs
  · intro q hq; rw [hMem q hq, el0ReadByte_of_atState hSt_pre (hP_unt q hq), el0ReadByte_seeReset]

private theorem call_gej_add_ge {E : Env} [FL : FieldLaw Fp] (good : E.Safe) (det : CodeDet E.code)
    {blPC addGePC rPtr aPtr bPtr : BitVec 64}
    {addGeStack : Nat} {addGePre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop}
    (bl : BlSite E blPC addGePC)
    (hAG : GejAddGeCalleeContract E addGePC addGeStack addGePre)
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
      have hA' := ecgen_gejMemAt_of_memAgree hA hagree (fun va h => untagged_of_inRange haLow h)
      have hB' := ecgen_geMemAt_of_memAgree hB hagree (fun va h => untagged_of_inRange hbLow h)
      have hc := hAG s_pre (blPC + 4#64) rPtr aPtr bPtr a b P hCA hCB hP_unt hP_r (fun va h => by rw [hsp_pre]; exact hP_scr va h)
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

/-! ## Preservation Predicates for `ct_ecmult_gen` Callees -/

private def EcGenAccP (sp0 : BitVec 64) (maxD : Nat) (va : BitVec 64) : Prop :=
  Untagged va ∧
  (InRange (sp0 - 48#64) 48 va ∨ ¬ InStackScratch sp0 (224 + maxD) va)

private def EcGenPtP (sp0 : BitVec 64) (maxD : Nat) (va : BitVec 64) : Prop :=
  Untagged va ∧
  (InRange (sp0 - 144#64) 96 va ∨ InRange (sp0 - 48#64) 48 va ∨ ¬ InStackScratch sp0 (224 + maxD) va)

private theorem ecgen_accP_notAcc {sp0 : BitVec 64} {maxD : Nat}
    (hGe : 224 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55)
    (hSplit : ∀ q, InRange (sp0 - 224#64) 224 q → InStackScratch sp0 (224 + maxD) q)
    {va : BitVec 64} (h : EcGenAccP sp0 maxD va) : ¬ InRange (sp0 - 144#64) 96 va := by
  intro hin
  rcases h.2 with hsv | hns
  · exact ecgen_disj_acc_save hGe hLow va hin hsv
  · exact hns (hSplit va (ecgen_acc_inFrame sp0 hin))

private theorem ecgen_accP_notScr {E : Env} {base rPtr kPtr : BitVec 64}
    {dblStack tsStack addGeStack d : Nat}
    {dblPre : BitVec 64 → BitVec 64 → State → Prop} {tsPre : BitVec 64 → State → Prop}
    {addGePre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop} {s₀ : State}
    (hPre : EcmultGenPre E base dblStack tsStack addGeStack dblPre tsPre addGePre rPtr kPtr s₀)
    (hd : d ≤ ecmultGenCalleeStack dblStack tsStack addGeStack)
    {va : BitVec 64} (h : EcGenAccP s₀.regs.SP_EL0 (ecmultGenCalleeStack dblStack tsStack addGeStack) va) :
    ¬ InStackScratch (s₀.regs.SP_EL0 - 224#64) d va := by
  intro hin
  rcases h.2 with hsv | hns
  · exact hPre.frameDisjScratch va (ecgen_save_inFrame _ hsv) (inStackScratch_mono hd hin)
  · exact hns (hPre.scratchSplit d hd va hin)

private theorem ecgen_ptP_notPt {sp0 : BitVec 64} {maxD : Nat}
    (hGe : 224 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55)
    (hSplit : ∀ q, InRange (sp0 - 224#64) 224 q → InStackScratch sp0 (224 + maxD) q)
    {va : BitVec 64} (h : EcGenPtP sp0 maxD va) : ¬ InRange (sp0 - 216#64) 72 va := by
  intro hin
  rcases h.2 with hacc | hsv | hns
  · exact ecgen_disj_pt_acc hGe hLow va hin hacc
  · exact ecgen_disj_pt_save hGe hLow va hin hsv
  · exact hns (hSplit va (ecgen_pt_inFrame sp0 hin))

private theorem ecgen_ptP_notScr {E : Env} {base rPtr kPtr : BitVec 64}
    {dblStack tsStack addGeStack d : Nat}
    {dblPre : BitVec 64 → BitVec 64 → State → Prop} {tsPre : BitVec 64 → State → Prop}
    {addGePre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop} {s₀ : State}
    (hPre : EcmultGenPre E base dblStack tsStack addGeStack dblPre tsPre addGePre rPtr kPtr s₀)
    (hd : d ≤ ecmultGenCalleeStack dblStack tsStack addGeStack)
    {va : BitVec 64} (h : EcGenPtP s₀.regs.SP_EL0 (ecmultGenCalleeStack dblStack tsStack addGeStack) va) :
    ¬ InStackScratch (s₀.regs.SP_EL0 - 224#64) d va := by
  intro hin
  rcases h.2 with hacc | hsv | hns
  · exact hPre.frameDisjScratch va (ecgen_acc_inFrame _ hacc) (inStackScratch_mono hd hin)
  · exact hPre.frameDisjScratch va (ecgen_save_inFrame _ hsv) (inStackScratch_mono hd hin)
  · exact hns (hPre.scratchSplit d hd va hin)

private theorem ecGenFrame_step_call {s₀ s t : State} {rPtr : BitVec 64} {P : BitVec 64 → Prop}
    (hFr : EcGenFrame s₀ rPtr s) (hW : Walks (seeReset s₀) (seeReset t))
    (hSp : t.regs.SP_EL0 = s.regs.SP_EL0)
    (hCS : ∀ i, 19 ≤ i → i ≤ 29 → gprAt t i = gprAt s i)
    (hAg : MemAgreeOn P s t)
    (hP_save : ∀ va, InRange (s₀.regs.SP_EL0 - 48#64) 48 va → P va) :
    EcGenFrame s₀ rPtr t :=
  ⟨hW, hSp.trans hFr.sp, (hCS 19 (by omega) (by omega)).trans hFr.x19,
   ecgenSaved_of_memAgree hFr.saved hAg hP_save,
   fun i hlo hhi => (hCS i (by omega) (by omega)).trans (hFr.csHi i hlo hhi)⟩

private theorem ecGenFrame_step_reg {s₀ s t : State} {rPtr : BitVec 64}
    (hFr : EcGenFrame s₀ rPtr s) (hGe : 224 ≤ s₀.regs.SP_EL0.toNat) (hLow : s₀.regs.SP_EL0.toNat ≤ 2 ^ 55)
    (hW : Walks (seeReset s₀) (seeReset t)) (hSp : t.regs.SP_EL0 = s.regs.SP_EL0)
    (h19 : gprAt t 19 = gprAt s 19) (hHi : ∀ i, 23 ≤ i → i ≤ 28 → gprAt t i = gprAt s i)
    (hAg : MemAgreeOn (fun q => Untagged q) s t) :
    EcGenFrame s₀ rPtr t :=
  ⟨hW, hSp.trans hFr.sp, h19.trans hFr.x19,
   ecgenSaved_of_memAgree hFr.saved hAg (fun _ h => untagged_of_inRange (ecgen_save_low hGe hLow) h),
   fun i hlo hhi => (hHi i hlo hhi).trans (hFr.csHi i hlo hhi)⟩


/-! ## Block 0 Summary (`[0 .. 16)`): Prologue, Load `k.d3`, Initialize `acc = inf` -/

private theorem ecgen_b0_off1  : LoadStore.StpOffset.offset (⟨1, 24, 21, 31, 22⟩) = 192#64 := by decide
private theorem ecgen_b0_ldr2  : LoadStore.LdrImmU.offset   (⟨1, 3, 1, 21⟩)       = 24#64  := by decide
private theorem ecgen_b0_db2   : IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrImmU.dsz (⟨1, 3, 1, 21⟩)) = 8 := by decide
private theorem ecgen_b0_off4  : LoadStore.StpOffset.offset (⟨1, 26, 19, 31, 20⟩) = 208#64 := by decide
private theorem ecgen_b0_off8  : LoadStore.StpOffset.offset (⟨1, 22, 30, 31, 29⟩) = 176#64 := by decide
private theorem ecgen_b0_off10 : LoadStore.StpOffset.offset (⟨1, 20, 31, 31, 31⟩) = 160#64 := by decide
private theorem ecgen_b0_off11 : LoadStore.StpOffset.offset (⟨1, 18, 31, 31, 31⟩) = 144#64 := by decide
private theorem ecgen_b0_off12 : LoadStore.StpOffset.offset (⟨1, 16, 31, 31, 31⟩) = 128#64 := by decide
private theorem ecgen_b0_off13 : LoadStore.StpOffset.offset (⟨1, 12, 31, 31, 31⟩) = 96#64  := by decide
private theorem ecgen_b0_off14 : LoadStore.StpOffset.offset (⟨1, 10, 31, 31, 31⟩) = 80#64  := by decide
private theorem ecgen_b0_off15 : LoadStore.StpOffset.offset (⟨1, 14, 31, 31, 8⟩)  = 112#64 := by decide

private theorem ecgen_b0_mem (base sp0 : BitVec 64) (g0 : Vector (BitVec 64) 31)
    (fl : Option (BitVec 4)) (V0 : Bytes)
    (d2 : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrImmU.dsz (⟨1, 3, 1, 21⟩)) * 8))
    (hGe : 224 ≤ sp0.toNat) (hLow : sp0.toNat ≤ 2 ^ 55) :
    (∀ q, ¬ InRange (sp0 - 224#64) 224 q → b0_V_2 base g0 sp0 fl V0 d2 q = V0 q) ∧
    (∀ q, ¬ InRange (sp0 - 224#64) 224 q → b0_V_16 base g0 sp0 fl V0 d2 q = V0 q) ∧
    (∀ j < 16, b0_V_16 base g0 sp0 fl V0 d2 (sp0 - 224#64 + 80#64  + BitVec.ofNat 64 j) = some ((IsaWitness.Release.Export.SvebM1b.pair16 0#64 0#64).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b0_V_16 base g0 sp0 fl V0 d2 (sp0 - 224#64 + 96#64  + BitVec.ofNat 64 j) = some ((IsaWitness.Release.Export.SvebM1b.pair16 0#64 0#64).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b0_V_16 base g0 sp0 fl V0 d2 (sp0 - 224#64 + 112#64 + BitVec.ofNat 64 j) = some ((IsaWitness.Release.Export.SvebM1b.pair16 1#64 0#64).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b0_V_16 base g0 sp0 fl V0 d2 (sp0 - 224#64 + 128#64 + BitVec.ofNat 64 j) = some ((IsaWitness.Release.Export.SvebM1b.pair16 0#64 0#64).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b0_V_16 base g0 sp0 fl V0 d2 (sp0 - 224#64 + 144#64 + BitVec.ofNat 64 j) = some ((IsaWitness.Release.Export.SvebM1b.pair16 0#64 0#64).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b0_V_16 base g0 sp0 fl V0 d2 (sp0 - 224#64 + 160#64 + BitVec.ofNat 64 j) = some ((IsaWitness.Release.Export.SvebM1b.pair16 0#64 0#64).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b0_V_16 base g0 sp0 fl V0 d2 (sp0 - 224#64 + 176#64 + BitVec.ofNat 64 j) = some ((IsaWitness.Release.Export.SvebM1b.pair16 g0[29] g0[30]).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b0_V_16 base g0 sp0 fl V0 d2 (sp0 - 224#64 + 192#64 + BitVec.ofNat 64 j) = some ((IsaWitness.Release.Export.SvebM1b.pair16 g0[22] g0[21]).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b0_V_16 base g0 sp0 fl V0 d2 (sp0 - 224#64 + 208#64 + BitVec.ofNat 64 j) = some ((IsaWitness.Release.Export.SvebM1b.pair16 g0[20] g0[19]).extractLsb' (8 * j) 8)) := by
  have hsp1 : b0_sp_1 base g0 sp0 fl V0 d2 = sp0 - 224#64 := by
    unfold b0_sp_1; rw [subImm_sp_val (pcAt base 0) sp0 g0 31 224, ecgen_sp_sub224]
  have h4_ne : ∀ {i : Nat} (hi : i < 31), i ≠ 8 → i ≠ 21 → (b0_g_4 base g0 sp0 fl V0 d2)[i] = g0[i] := by
    intro i hi h8 h21; unfold b0_g_4 b0_g_3
    rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]
  have h8_ne : ∀ {i : Nat} (hi : i < 31), i ≠ 8 → i ≠ 19 → i ≠ 20 → i ≠ 21 → i ≠ 22 → (b0_g_8 base g0 sp0 fl V0 d2)[i] = g0[i] := by
    intro i hi h8 h19 h20 h21 h22; unfold b0_g_8 b0_g_7 b0_g_6
    rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by change 19 ≠ i; omega),
        getElem_setIfInBounds_ne _ hi (by change 20 ≠ i; omega), h4_ne hi h8 h21]
  have h10_8 : (b0_g_10 base g0 sp0 fl V0 d2)[8] = 1#64 := by
    unfold b0_g_10 b0_g_8 b0_g_7 b0_g_6 b0_g_4
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_eq _ (by decide), ecgen_movz_1 8 _]
  generalize hg4 : b0_g_4 base g0 sp0 fl V0 d2 = g4
  generalize hg8 : b0_g_8 base g0 sp0 fl V0 d2 = g8
  generalize hg10 : b0_g_10 base g0 sp0 fl V0 d2 = g10
  rw [hg4] at h4_ne; rw [hg8] at h8_ne; rw [hg10] at h10_8
  have hFrLow : (sp0 - 224#64).toNat + 224 ≤ 2 ^ 55 := by rw [sp_sub_toNat hGe]; omega
  have hsub : ∀ {off : Nat}, off + 16 ≤ 224 → ∀ q, InRange (sp0 - 224#64 + BitVec.ofNat 64 off) 16 q → InRange (sp0 - 224#64) 224 q :=
    fun ho _ h => inRange_sub ho h
  have hD : ∀ {o1 o2 : Nat}, o1 + 16 ≤ 224 → o2 + 16 ≤ 224 → (o1 + 16 ≤ o2 ∨ o2 + 16 ≤ o1) →
      DisjointRange (sp0 - 224#64 + BitVec.ofNat 64 o1) 16 (sp0 - 224#64 + BitVec.ofNat 64 o2) 16 :=
    fun h1 h2 hsep => range_sub_disj hFrLow h1 h2 hsep
  have hV2_out : ∀ q, ¬ InRange (sp0 - 224#64) 224 q → b0_V_2 base g0 sp0 fl V0 d2 q = V0 q := by
    intro q hq; unfold b0_V_2; rw [hsp1, baseOf_sp, ecgen_b0_off1]
    exact patch_outside (fun h => hq (hsub (off := 192) (by omega) q h))
  have hV16 : ∀ q, b0_V_16 base g0 sp0 fl V0 d2 q =
      patch (patch (patch (patch (patch (patch (patch (patch (patch V0
        (sp0 - 224#64 + 192#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 g0[22] g0[21]).extractLsb' (8 * j) 8))
        (sp0 - 224#64 + 208#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 g0[20] g0[19]).extractLsb' (8 * j) 8))
        (sp0 - 224#64 + 176#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 g0[29] g0[30]).extractLsb' (8 * j) 8))
        (sp0 - 224#64 + 160#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 0#64 0#64).extractLsb' (8 * j) 8))
        (sp0 - 224#64 + 144#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 0#64 0#64).extractLsb' (8 * j) 8))
        (sp0 - 224#64 + 128#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 0#64 0#64).extractLsb' (8 * j) 8))
        (sp0 - 224#64 + 96#64)  16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 0#64 0#64).extractLsb' (8 * j) 8))
        (sp0 - 224#64 + 80#64)  16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 0#64 0#64).extractLsb' (8 * j) 8))
        (sp0 - 224#64 + 112#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 1#64 0#64).extractLsb' (8 * j) 8) q := by
    intro q
    unfold b0_V_16 b0_V_15 b0_V_14 b0_V_13 b0_V_12 b0_V_11 b0_V_9 b0_V_5 b0_V_2
    simp only [hg10, hg8, hg4, hsp1, baseOf_sp,
               ecgen_b0_off1, ecgen_b0_off4, ecgen_b0_off8, ecgen_b0_off10, ecgen_b0_off11,
               ecgen_b0_off12, ecgen_b0_off13, ecgen_b0_off14, ecgen_b0_off15,
               fun g => storeData_64_onGpr g 22#5 (by decide), fun g => storeData_64_onGpr g 21#5 (by decide),
               fun g => storeData_64_onGpr g 20#5 (by decide), fun g => storeData_64_onGpr g 19#5 (by decide),
               fun g => storeData_64_onGpr g 29#5 (by decide), fun g => storeData_64_onGpr g 30#5 (by decide),
               fun g => storeData_64_onGpr g 8#5 (by decide), storeData_64_xzr, stpLE_eq_pair16]
    have e20 : g4[(20#5).toNat] = g0[20] := h4_ne (by decide) (by decide) (by decide)
    have e19 : g4[(19#5).toNat] = g0[19] := h4_ne (by decide) (by decide) (by decide)
    have e29 : g8[(29#5).toNat] = g0[29] := h8_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have e30 : g8[(30#5).toNat] = g0[30] := h8_ne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have e8  : g10[(8#5).toNat] = 1#64   := h10_8
    simp only [e20, e19, e29, e30, e8]; rfl
  refine ⟨hV2_out, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq; rw [hV16 q]
    rw [patch_outside (fun h => hq (hsub (off := 112) (by omega) q h)),
        patch_outside (fun h => hq (hsub (off := 80)  (by omega) q h)),
        patch_outside (fun h => hq (hsub (off := 96)  (by omega) q h)),
        patch_outside (fun h => hq (hsub (off := 128) (by omega) q h)),
        patch_outside (fun h => hq (hsub (off := 144) (by omega) q h)),
        patch_outside (fun h => hq (hsub (off := 160) (by omega) q h)),
        patch_outside (fun h => hq (hsub (off := 176) (by omega) q h)),
        patch_outside (fun h => hq (hsub (off := 208) (by omega) q h)),
        patch_outside (fun h => hq (hsub (off := 192) (by omega) q h))]
  · intro j hj; rw [hV16]
    rw [patch_outside (fun h => hD (o1 := 112) (o2 := 80) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_inside hj (by decide)]
  · intro j hj; rw [hV16]
    rw [patch_outside (fun h => hD (o1 := 112) (o2 := 96) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 80)  (o2 := 96) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_inside hj (by decide)]
  · intro j hj; rw [hV16]; rw [patch_inside hj (by decide)]
  · intro j hj; rw [hV16]
    rw [patch_outside (fun h => hD (o1 := 112) (o2 := 128) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 80)  (o2 := 128) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 96)  (o2 := 128) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_inside hj (by decide)]
  · intro j hj; rw [hV16]
    rw [patch_outside (fun h => hD (o1 := 112) (o2 := 144) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 80)  (o2 := 144) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 96)  (o2 := 144) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 128) (o2 := 144) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_inside hj (by decide)]
  · intro j hj; rw [hV16]
    rw [patch_outside (fun h => hD (o1 := 112) (o2 := 160) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 80)  (o2 := 160) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 96)  (o2 := 160) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 128) (o2 := 160) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 144) (o2 := 160) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_inside hj (by decide)]
  · intro j hj; rw [hV16]
    rw [patch_outside (fun h => hD (o1 := 112) (o2 := 176) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 80)  (o2 := 176) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 96)  (o2 := 176) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 128) (o2 := 176) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 144) (o2 := 176) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 160) (o2 := 176) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_inside hj (by decide)]
  · intro j hj; rw [hV16]
    rw [patch_outside (fun h => hD (o1 := 112) (o2 := 192) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 80)  (o2 := 192) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 96)  (o2 := 192) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 128) (o2 := 192) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 144) (o2 := 192) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 160) (o2 := 192) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 176) (o2 := 192) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 208) (o2 := 192) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_inside hj (by decide)]
  · intro j hj; rw [hV16]
    rw [patch_outside (fun h => hD (o1 := 112) (o2 := 208) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 80)  (o2 := 208) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 96)  (o2 := 208) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 128) (o2 := 208) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 144) (o2 := 208) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 160) (o2 := 208) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_outside (fun h => hD (o1 := 176) (o2 := 208) (by omega) (by omega) (by omega) _ h ⟨j, hj, rfl⟩),
        patch_inside hj (by decide)]

private theorem ecgen_b0_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr kPtr : BitVec 64} {dblStack tsStack addGeStack : Nat}
    {dblPre : BitVec 64 → BitVec 64 → State → Prop} {tsPre : BitVec 64 → State → Prop}
    {addGePre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (s₀ : State) (k : Limbs4)
    (hPre : EcmultGenPre E base dblStack tsStack addGeStack dblPre tsPre addGePre rPtr kPtr s₀)
    (hg0 : gprAt s₀ 0 = rPtr) (hg1 : gprAt s₀ 1 = kPtr) (hK : FeMemAt s₀ kPtr k) :
    Contract E (pcAt base 0) (pcAt base 16) (fun s => s = s₀)
      (fun t => EcGenFrame s₀ rPtr t ∧
        GejMemAt t (s₀.regs.SP_EL0 - 144#64) accInitVal ∧
        gprAt t 20 = kPtr ∧
        gprAt t 21 = k.d3 ∧
        gprAt t 22 = BitVec.ofNat 64 (4 * 15) ∧
        MemAgreeOn (fun q => Untagged q ∧ ¬ InRange (s₀.regs.SP_EL0 - 224#64) 224 q) s₀ t) := by
  intro s hAt heq; subst s
  let g0 := s₀.regs.gpr; let sp0 := s₀.regs.SP_EL0; let V0 := el0ReadByte? (seeReset s₀)
  have hS0 : atState s₀ g0 sp0 none V0 s₀ := atState_of_walk (Walks.refl _)
  have hg0' : g0[0] = rPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hg0
  have hg1' : g0[1] = kPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hg1
  let d2 : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrImmU.dsz (⟨1, 3, 1, 21⟩)) * 8) :=
    k.d3.cast (by decide)
  have hsp1 : b0_sp_1 base g0 sp0 none V0 d2 = sp0 - 224#64 := by
    unfold b0_sp_1; rw [subImm_sp_val (pcAt base 0) sp0 g0 31 224, ecgen_sp_sub224]
  have hm := ecgen_b0_mem base sp0 g0 none V0 d2 hPre.spGe224 hPre.spLow
  have hOk : Block0Ok E s₀ base g0 sp0 none V0 d2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsp1, baseOf_sp, ecgen_b0_off1]; exact (hPre.wrFrame 192 (by decide)).1
    · rw [hsp1, baseOf_sp, ecgen_b0_off1]; exact (hPre.wrFrame 192 (by decide)).2
    · rw [hsp1]; exact stackOK_sp hPre.spAl224
    · rw [baseOf_gpr _ _ 1#5 (by decide), show g0[(1#5).toNat] = kPtr from hg1', ecgen_b0_ldr2]
      refine { low := by rw [ecgen_b0_db2, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hPre.kLow; omega)]; have := hPre.kLow; omega
               normal := fun j hj => by rw [ecgen_b0_db2] at hj; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hPre.kNormal (24 + j) (by omega)
               bytes := fun j hj => by
                 rw [ecgen_b0_db2] at hj
                 have hnk : ¬ InRange (sp0 - 224#64) 224 (kPtr + 24#64 + BitVec.ofNat 64 j) :=
                   fun h => hPre.kDisjFrame _ ⟨24 + j, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩ h
                 rw [hm.1 _ hnk]; dsimp only [V0]; rw [el0ReadByte_seeReset]
                 have hd : d2.extractLsb' (8 * j) 8 = k.d3.extractLsb' (8 * j) 8 := rfl
                 rw [hd]; exact hK.2.2.2 j hj }
    · rw [baseOf_gpr _ _ 1#5 (by decide), show g0[(1#5).toNat] = kPtr from hg1', ecgen_b0_ldr2, ecgen_b0_db2]
      exact hPre.kAl 24 (by decide)
    · rw [hsp1, baseOf_sp, ecgen_b0_off4]; exact (hPre.wrFrame 208 (by decide)).1
    · rw [hsp1, baseOf_sp, ecgen_b0_off4]; exact (hPre.wrFrame 208 (by decide)).2
    · rw [hsp1]; exact stackOK_sp hPre.spAl224
    · rw [hsp1, baseOf_sp, ecgen_b0_off8]; exact (hPre.wrFrame 176 (by decide)).1
    · rw [hsp1, baseOf_sp, ecgen_b0_off8]; exact (hPre.wrFrame 176 (by decide)).2
    · rw [hsp1]; exact stackOK_sp hPre.spAl224
    · rw [hsp1, baseOf_sp, ecgen_b0_off10]; exact (hPre.wrFrame 160 (by decide)).1
    · rw [hsp1, baseOf_sp, ecgen_b0_off10]; exact (hPre.wrFrame 160 (by decide)).2
    · rw [hsp1]; exact stackOK_sp hPre.spAl224
    · rw [hsp1, baseOf_sp, ecgen_b0_off11]; exact (hPre.wrFrame 144 (by decide)).1
    · rw [hsp1, baseOf_sp, ecgen_b0_off11]; exact (hPre.wrFrame 144 (by decide)).2
    · rw [hsp1]; exact stackOK_sp hPre.spAl224
    · rw [hsp1, baseOf_sp, ecgen_b0_off12]; exact (hPre.wrFrame 128 (by decide)).1
    · rw [hsp1, baseOf_sp, ecgen_b0_off12]; exact (hPre.wrFrame 128 (by decide)).2
    · rw [hsp1]; exact stackOK_sp hPre.spAl224
    · rw [hsp1, baseOf_sp, ecgen_b0_off13]; exact (hPre.wrFrame 96 (by decide)).1
    · rw [hsp1, baseOf_sp, ecgen_b0_off13]; exact (hPre.wrFrame 96 (by decide)).2
    · rw [hsp1]; exact stackOK_sp hPre.spAl224
    · rw [hsp1, baseOf_sp, ecgen_b0_off14]; exact (hPre.wrFrame 80 (by decide)).1
    · rw [hsp1, baseOf_sp, ecgen_b0_off14]; exact (hPre.wrFrame 80 (by decide)).2
    · rw [hsp1]; exact stackOK_sp hPre.spAl224
    · rw [hsp1, baseOf_sp, ecgen_b0_off15]; exact (hPre.wrFrame 112 (by decide)).1
    · rw [hsp1, baseOf_sp, ecgen_b0_off15]; exact (hPre.wrFrame 112 (by decide)).2
    · rw [hsp1]; exact stackOK_sp hPre.spAl224
  obtain ⟨n0, s1, r0, hAt1, hSt1⟩ := block0 E good det s₀ base g0 sp0 none V0 d2 hCode hOk s₀ hAt hS0
  dsimp only [atSnap, block0_out] at hSt1
  have hFrLow : (sp0 - 224#64).toNat + 224 ≤ 2 ^ 55 := by rw [sp_sub_toNat hPre.spGe224]; have := hPre.spLow; omega
  have hFrU : ∀ {off : Nat}, off + 16 ≤ 224 → ∀ j < 16, Untagged (sp0 - 224#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    intro off ho j hj; exact untagged_of_inRange hFrLow ⟨off + j, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩
  have h10_19 : (b0_g_10 base g0 sp0 none V0 d2)[19] = rPtr := by
    unfold b0_g_10 b0_g_8 b0_g_7
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide)]
    generalize hg6 : b0_g_6 base g0 sp0 none V0 d2 = g6
    have h6_0 : g6[0] = rPtr := by
      rw [← hg6]; unfold b0_g_6 b0_g_4 b0_g_3
      rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide),
          getElem_setIfInBounds_ne _ (by decide) (by decide), hg0']
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val g6 0 19 (by decide)]; exact h6_0
  have h10_20 : (b0_g_10 base g0 sp0 none V0 d2)[20] = kPtr := by
    unfold b0_g_10 b0_g_8 b0_g_7 b0_g_6
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_ne _ (by decide) (by decide)]
    generalize hg4 : b0_g_4 base g0 sp0 none V0 d2 = g4
    have h4_1 : g4[1] = kPtr := by
      rw [← hg4]; unfold b0_g_4 b0_g_3
      rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), hg1']
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), mov_orr_val g4 1 20 (by decide)]; exact h4_1
  have h10_21 : (b0_g_10 base g0 sp0 none V0 d2)[21] = k.d3 := by
    unfold b0_g_10 b0_g_8 b0_g_7 b0_g_6 b0_g_4 b0_g_3
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
    exact loadVal_64_id (d2.cast (by decide))
  have h10_22 : (b0_g_10 base g0 sp0 none V0 d2)[22] = BitVec.ofNat 64 (4 * 15) := by
    unfold b0_g_10 b0_g_8
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide), ecgen_movz_60 22 _]
  refine ⟨n0, s1, r0, hAt1,
    ⟨hSt1.1, hSt1.2.2.1.trans hsp1,
     by rw [gprAt_of_atState hSt1 (by decide)]; exact h10_19,
     ⟨fun j hj => by rw [el0ReadByte_of_atState hSt1 (hFrU (off := 176) (by omega) j hj), gprAt_eq_getElem (by decide), gprAt_eq_getElem (by decide)]; exact hm.2.2.2.2.2.2.2.2.1 j hj,
      fun j hj => by rw [el0ReadByte_of_atState hSt1 (hFrU (off := 192) (by omega) j hj), gprAt_eq_getElem (by decide), gprAt_eq_getElem (by decide)]; exact hm.2.2.2.2.2.2.2.2.2.1 j hj,
      fun j hj => by rw [el0ReadByte_of_atState hSt1 (hFrU (off := 208) (by omega) j hj), gprAt_eq_getElem (by decide), gprAt_eq_getElem (by decide)]; exact hm.2.2.2.2.2.2.2.2.2.2 j hj⟩,
     fun i hlo hhi => by
       have hi : i < 31 := by omega
       rw [gprAt_of_atState hSt1 hi, gprAt_eq_getElem hi]
       unfold b0_g_10 b0_g_8 b0_g_7 b0_g_6 b0_g_4 b0_g_3
       rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega),
           getElem_setIfInBounds_ne _ hi (by change 19 ≠ i; omega), getElem_setIfInBounds_ne _ hi (by change 20 ≠ i; omega),
           getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]⟩,
    ⟨feMemAt_of_pair16
      (fun j hj => by rw [ecgen_acc_0, el0ReadByte_of_atState hSt1 (hFrU (off := 80) (by omega) j hj)]; exact hm.2.2.1 j hj)
      (fun j hj => by rw [ecgen_acc_16, el0ReadByte_of_atState hSt1 (hFrU (off := 96) (by omega) j hj)]; exact hm.2.2.2.1 j hj),
     feMemAt_of_pair16
      (fun j hj => by rw [ecgen_acc_32, el0ReadByte_of_atState hSt1 (hFrU (off := 112) (by omega) j hj)]; exact hm.2.2.2.2.1 j hj)
      (fun j hj => by rw [ecgen_acc_48, el0ReadByte_of_atState hSt1 (hFrU (off := 128) (by omega) j hj)]; exact hm.2.2.2.2.2.1 j hj),
     feMemAt_of_pair16
      (fun j hj => by rw [ecgen_acc_64, el0ReadByte_of_atState hSt1 (hFrU (off := 144) (by omega) j hj)]; exact hm.2.2.2.2.2.2.1 j hj)
      (fun j hj => by rw [ecgen_acc_80, el0ReadByte_of_atState hSt1 (hFrU (off := 160) (by omega) j hj)]; exact hm.2.2.2.2.2.2.2.1 j hj)⟩,
    by rw [gprAt_of_atState hSt1 (by decide)]; exact h10_20,
    by rw [gprAt_of_atState hSt1 (by decide)]; exact h10_21,
    by rw [gprAt_of_atState hSt1 (by decide)]; exact h10_22,
    fun q ⟨hu, hq⟩ => by rw [el0ReadByte_of_atState hSt1 hu, hm.2.1 q hq]; dsimp only [V0]; rw [el0ReadByte_seeReset]⟩


/-! ## Limb 0 Loop (`[16 .. 39)`): 16 Nibbles -/

private theorem ecgen_limb0_body {E : Env} [FL : FieldLaw Fp] (_hc : FpCompat FL)
    (good : E.Safe) (det : CodeDet E.code)
    {base rPtr kPtr gejDoublePC tableSelectPC gejAddGePC limb : BitVec 64}
    {dblStack tsStack addGeStack : Nat}
    {dblPre : BitVec 64 → BitVec 64 → State → Prop} {tsPre : BitVec 64 → State → Prop}
    {addGePre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (sites : EcmultGenSites E base gejDoublePC tableSelectPC gejAddGePC)
    (hDbl : GejDoubleCalleeContract E gejDoublePC dblStack dblPre)
    (hTS  : TableSelectCalleeContract E tableSelectPC ctGTableGeVal tsStack tsPre)
    (hAG  : GejAddGeCalleeContract E gejAddGePC addGeStack addGePre)
    (s₀ s : State) (rem : Nat) (hrem : rem < 16) (acc : GejVal) (hCA : GejCanonical acc)
    (hPre : EcmultGenPre E base dblStack tsStack addGeStack dblPre tsPre addGePre rPtr kPtr s₀)
    (hEntry : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (224 + ecmultGenCalleeStack dblStack tsStack addGeStack) q) s₀ s)
    (hFr : EcGenFrame s₀ rPtr s) (hAcc : GejMemAt s (s₀.regs.SP_EL0 - 144#64) acc)
    (hx20 : gprAt s 20 = kPtr) (hLimb : gprAt s 21 = limb) (hSh : gprAt s 22 = BitVec.ofNat 64 (4 * rem)) :
    Contract E (pcAt base 16) (pcAt base 36) (fun s' => s' = s)
      (fun t => EcGenFrame s₀ rPtr t ∧
        (∃ acc' : GejVal, GejMemAt t (s₀.regs.SP_EL0 - 144#64) acc' ∧ GejCanonical acc' ∧
          acc'.toJacPt.toAff = affAdd (affDouble (affDouble (affDouble (affDouble acc.toJacPt.toAff))))
            (ctGTableGeVal (limbNibble limb (15 - rem))).toAffPt) ∧
        gprAt t 20 = kPtr ∧ gprAt t 21 = limb ∧ gprAt t 22 = BitVec.ofNat 64 (4 * rem) ∧
        MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (224 + ecmultGenCalleeStack dblStack tsStack addGeStack) q) s t) := by
  intro s' hAt heq; subst s'
  let maxD := ecmultGenCalleeStack dblStack tsStack addGeStack
  have hDblLe : dblStack ≤ maxD := Nat.le_max_left _ _
  have hTsLe  : tsStack ≤ maxD := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hAgLe  : addGeStack ≤ maxD := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  -- Double 1: block1 + bl18
  have hSd0 : atState s₀ s.regs.gpr s.regs.SP_EL0 none (el0ReadByte? (seeReset s)) s := atState_of_walk hFr.walk
  obtain ⟨nbd0, sd0', rbd0, hAtd0', hTd0⟩ := block1 E good det s₀ base s.regs.gpr s.regs.SP_EL0 none (el0ReadByte? (seeReset s)) hCode ⟨trivial⟩ s hAt hSd0
  dsimp only [atSnap, block1_out] at hTd0
  have hAgbd0 : MemAgreeOn (fun q => Untagged q) s sd0' := fun q hu => by rw [el0ReadByte_of_atState hTd0 hu, el0ReadByte_seeReset]
  have hUbd0 : ∀ {k : Nat} (hk : k < 31), k ≠ 0 → k ≠ 1 → gprAt sd0' k = gprAt s k := by
    intro k hk h0 h1; rw [gprAt_of_atState hTd0 hk, gprAt_eq_getElem hk]; unfold b1_g_18 b1_g_17
    rw [getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega)]
  have hFrd0' := ecGenFrame_step_reg hFr hPre.spGe224 hPre.spLow hTd0.1 hTd0.2.2.1 (hUbd0 (by decide) (by decide) (by decide)) (fun k hlo hhi => hUbd0 (by omega) (by omega) (by omega)) hAgbd0
  have hAccd0' := ecgen_gejMemAt_of_memAgree hAcc hAgbd0 (fun _ h => untagged_of_inRange (ecgen_acc_low hPre.spGe224 hPre.spLow) h)
  have hx0_d0 : gprAt sd0' 0 = s₀.regs.SP_EL0 - 144#64 := by
    rw [gprAt_of_atState hTd0 (by decide)]; unfold b1_g_18 b1_g_17
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 16) _ _ 0 80, hFr.sp, ecgen_sp_add80]
  have hx1_d0 : gprAt sd0' 1 = s₀.regs.SP_EL0 - 144#64 := by
    rw [gprAt_of_atState hTd0 (by decide)]; unfold b1_g_18
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 17) _ _ 1 80, hFr.sp, ecgen_sp_add80]
  obtain ⟨ncd0, sd0, rcd0, hAtd0, hWd0, ⟨acc1, hAccd0, hCAd0, hmD0⟩, hSpd0, hCSd0, hAgd0⟩ :=
    call_gej_double good det sites.bl18 hDbl s₀ sd0' (s₀.regs.SP_EL0 - 144#64) (s₀.regs.SP_EL0 - 144#64) acc hCA
      (EcGenAccP s₀.regs.SP_EL0 maxD) hFrd0'.walk (ecgen_acc_low hPre.spGe224 hPre.spLow) (ecgen_acc_low hPre.spGe224 hPre.spLow)
      (fun _ h => ecgen_accP_notAcc hPre.spGe224 hPre.spLow hPre.stackSplit h)
      (fun _ h => by rw [hFrd0'.sp]; exact ecgen_accP_notScr hPre hDblLe h)
      (fun sp hW hLR hsp => (hPre.calleePre sp hW hLR (hsp.trans hFrd0'.sp)).1)
      hx0_d0 hx1_d0 hAccd0' sd0' hAtd0' rfl
  rw [ecgen_pcAt_step] at hAtd0
  have hFrd0 := ecGenFrame_step_call hFrd0' hWd0 hSpd0 hCSd0 hAgd0 (fun _ h => ⟨untagged_of_inRange (ecgen_save_low hPre.spGe224 hPre.spLow) h, ⟨untagged_of_inRange (ecgen_save_low hPre.spGe224 hPre.spLow) h, Or.inl h⟩⟩)
  have hLimbd0 : gprAt sd0 21 = limb := (hCSd0 21 (by omega) (by omega)).trans ((hUbd0 (by decide) (by decide) (by decide)).trans hLimb)
  have hShd0 : gprAt sd0 22 = BitVec.ofNat 64 (4 * rem) := (hCSd0 22 (by omega) (by omega)).trans ((hUbd0 (by decide) (by decide) (by decide)).trans hSh)
  have hx20_d0 : gprAt sd0 20 = kPtr := (hCSd0 20 (by omega) (by omega)).trans ((hUbd0 (by decide) (by decide) (by decide)).trans hx20)
  have hEd0 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (224 + maxD) q) s sd0 :=
    fun q hq => (hAgd0 q ⟨hq.1, ⟨hq.1, Or.inr hq.2⟩⟩).trans ((hAgbd0 q hq.1))
  -- Double 2: block2 + bl21
  have hSd1 : atState s₀ sd0.regs.gpr sd0.regs.SP_EL0 none (el0ReadByte? (seeReset sd0)) sd0 := atState_of_walk hFrd0.walk
  obtain ⟨nbd1, sd1', rbd1, hAtd1', hTd1⟩ := block2 E good det s₀ base sd0.regs.gpr sd0.regs.SP_EL0 none (el0ReadByte? (seeReset sd0)) hCode ⟨trivial⟩ sd0 hAtd0 hSd1
  dsimp only [atSnap, block2_out] at hTd1
  have hAgbd1 : MemAgreeOn (fun q => Untagged q) sd0 sd1' := fun q hu => by rw [el0ReadByte_of_atState hTd1 hu, el0ReadByte_seeReset]
  have hUbd1 : ∀ {k : Nat} (hk : k < 31), k ≠ 0 → k ≠ 1 → gprAt sd1' k = gprAt sd0 k := by
    intro k hk h0 h1; rw [gprAt_of_atState hTd1 hk, gprAt_eq_getElem hk]; unfold b2_g_21 b2_g_20
    rw [getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega)]
  have hFrd1' := ecGenFrame_step_reg hFrd0 hPre.spGe224 hPre.spLow hTd1.1 hTd1.2.2.1 (hUbd1 (by decide) (by decide) (by decide)) (fun k hlo hhi => hUbd1 (by omega) (by omega) (by omega)) hAgbd1
  have hAccd1' := ecgen_gejMemAt_of_memAgree hAccd0 hAgbd1 (fun _ h => untagged_of_inRange (ecgen_acc_low hPre.spGe224 hPre.spLow) h)
  have hx0_d1 : gprAt sd1' 0 = s₀.regs.SP_EL0 - 144#64 := by
    rw [gprAt_of_atState hTd1 (by decide)]; unfold b2_g_21 b2_g_20
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 19) _ _ 0 80, hFrd0.sp, ecgen_sp_add80]
  have hx1_d1 : gprAt sd1' 1 = s₀.regs.SP_EL0 - 144#64 := by
    rw [gprAt_of_atState hTd1 (by decide)]; unfold b2_g_21
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 20) _ _ 1 80, hFrd0.sp, ecgen_sp_add80]
  obtain ⟨ncd1, sd1, rcd1, hAtd1, hWd1, ⟨acc2, hAccd1, hCAd1, hmD1⟩, hSpd1, hCSd1, hAgd1⟩ :=
    call_gej_double good det sites.bl21 hDbl s₀ sd1' (s₀.regs.SP_EL0 - 144#64) (s₀.regs.SP_EL0 - 144#64) acc1 hCAd0
      (EcGenAccP s₀.regs.SP_EL0 maxD) hFrd1'.walk (ecgen_acc_low hPre.spGe224 hPre.spLow) (ecgen_acc_low hPre.spGe224 hPre.spLow)
      (fun _ h => ecgen_accP_notAcc hPre.spGe224 hPre.spLow hPre.stackSplit h)
      (fun _ h => by rw [hFrd1'.sp]; exact ecgen_accP_notScr hPre hDblLe h)
      (fun sp hW hLR hsp => (hPre.calleePre sp hW hLR (hsp.trans hFrd1'.sp)).1)
      hx0_d1 hx1_d1 hAccd1' sd1' hAtd1' rfl
  rw [ecgen_pcAt_step] at hAtd1
  have hFrd1 := ecGenFrame_step_call hFrd1' hWd1 hSpd1 hCSd1 hAgd1 (fun _ h => ⟨untagged_of_inRange (ecgen_save_low hPre.spGe224 hPre.spLow) h, ⟨untagged_of_inRange (ecgen_save_low hPre.spGe224 hPre.spLow) h, Or.inl h⟩⟩)
  have hLimbd1 : gprAt sd1 21 = limb := (hCSd1 21 (by omega) (by omega)).trans ((hUbd1 (by decide) (by decide) (by decide)).trans hLimbd0)
  have hShd1 : gprAt sd1 22 = BitVec.ofNat 64 (4 * rem) := (hCSd1 22 (by omega) (by omega)).trans ((hUbd1 (by decide) (by decide) (by decide)).trans hShd0)
  have hx20_d1 : gprAt sd1 20 = kPtr := (hCSd1 20 (by omega) (by omega)).trans ((hUbd1 (by decide) (by decide) (by decide)).trans hx20_d0)
  have hEd1 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (224 + maxD) q) s sd1 :=
    fun q hq => (hAgd1 q ⟨hq.1, ⟨hq.1, Or.inr hq.2⟩⟩).trans ((hAgbd1 q hq.1).trans (hEd0 q hq))
  -- Double 3: block3 + bl24
  have hSd2 : atState s₀ sd1.regs.gpr sd1.regs.SP_EL0 none (el0ReadByte? (seeReset sd1)) sd1 := atState_of_walk hFrd1.walk
  obtain ⟨nbd2, sd2', rbd2, hAtd2', hTd2⟩ := block3 E good det s₀ base sd1.regs.gpr sd1.regs.SP_EL0 none (el0ReadByte? (seeReset sd1)) hCode ⟨trivial⟩ sd1 hAtd1 hSd2
  dsimp only [atSnap, block3_out] at hTd2
  have hAgbd2 : MemAgreeOn (fun q => Untagged q) sd1 sd2' := fun q hu => by rw [el0ReadByte_of_atState hTd2 hu, el0ReadByte_seeReset]
  have hUbd2 : ∀ {k : Nat} (hk : k < 31), k ≠ 0 → k ≠ 1 → gprAt sd2' k = gprAt sd1 k := by
    intro k hk h0 h1; rw [gprAt_of_atState hTd2 hk, gprAt_eq_getElem hk]; unfold b3_g_24 b3_g_23
    rw [getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega)]
  have hFrd2' := ecGenFrame_step_reg hFrd1 hPre.spGe224 hPre.spLow hTd2.1 hTd2.2.2.1 (hUbd2 (by decide) (by decide) (by decide)) (fun k hlo hhi => hUbd2 (by omega) (by omega) (by omega)) hAgbd2
  have hAccd2' := ecgen_gejMemAt_of_memAgree hAccd1 hAgbd2 (fun _ h => untagged_of_inRange (ecgen_acc_low hPre.spGe224 hPre.spLow) h)
  have hx0_d2 : gprAt sd2' 0 = s₀.regs.SP_EL0 - 144#64 := by
    rw [gprAt_of_atState hTd2 (by decide)]; unfold b3_g_24 b3_g_23
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 22) _ _ 0 80, hFrd1.sp, ecgen_sp_add80]
  have hx1_d2 : gprAt sd2' 1 = s₀.regs.SP_EL0 - 144#64 := by
    rw [gprAt_of_atState hTd2 (by decide)]; unfold b3_g_24
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 23) _ _ 1 80, hFrd1.sp, ecgen_sp_add80]
  obtain ⟨ncd2, sd2, rcd2, hAtd2, hWd2, ⟨acc3, hAccd2, hCAd2, hmD2⟩, hSpd2, hCSd2, hAgd2⟩ :=
    call_gej_double good det sites.bl24 hDbl s₀ sd2' (s₀.regs.SP_EL0 - 144#64) (s₀.regs.SP_EL0 - 144#64) acc2 hCAd1
      (EcGenAccP s₀.regs.SP_EL0 maxD) hFrd2'.walk (ecgen_acc_low hPre.spGe224 hPre.spLow) (ecgen_acc_low hPre.spGe224 hPre.spLow)
      (fun _ h => ecgen_accP_notAcc hPre.spGe224 hPre.spLow hPre.stackSplit h)
      (fun _ h => by rw [hFrd2'.sp]; exact ecgen_accP_notScr hPre hDblLe h)
      (fun sp hW hLR hsp => (hPre.calleePre sp hW hLR (hsp.trans hFrd2'.sp)).1)
      hx0_d2 hx1_d2 hAccd2' sd2' hAtd2' rfl
  rw [ecgen_pcAt_step] at hAtd2
  have hFrd2 := ecGenFrame_step_call hFrd2' hWd2 hSpd2 hCSd2 hAgd2 (fun _ h => ⟨untagged_of_inRange (ecgen_save_low hPre.spGe224 hPre.spLow) h, ⟨untagged_of_inRange (ecgen_save_low hPre.spGe224 hPre.spLow) h, Or.inl h⟩⟩)
  have hLimbd2 : gprAt sd2 21 = limb := (hCSd2 21 (by omega) (by omega)).trans ((hUbd2 (by decide) (by decide) (by decide)).trans hLimbd1)
  have hShd2 : gprAt sd2 22 = BitVec.ofNat 64 (4 * rem) := (hCSd2 22 (by omega) (by omega)).trans ((hUbd2 (by decide) (by decide) (by decide)).trans hShd1)
  have hx20_d2 : gprAt sd2 20 = kPtr := (hCSd2 20 (by omega) (by omega)).trans ((hUbd2 (by decide) (by decide) (by decide)).trans hx20_d1)
  have hEd2 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (224 + maxD) q) s sd2 :=
    fun q hq => (hAgd2 q ⟨hq.1, ⟨hq.1, Or.inr hq.2⟩⟩).trans ((hAgbd2 q hq.1).trans (hEd1 q hq))
  -- Double 4: block4 + bl27
  have hSd3 : atState s₀ sd2.regs.gpr sd2.regs.SP_EL0 none (el0ReadByte? (seeReset sd2)) sd2 := atState_of_walk hFrd2.walk
  obtain ⟨nbd3, sd3', rbd3, hAtd3', hTd3⟩ := block4 E good det s₀ base sd2.regs.gpr sd2.regs.SP_EL0 none (el0ReadByte? (seeReset sd2)) hCode ⟨trivial⟩ sd2 hAtd2 hSd3
  dsimp only [atSnap, block4_out] at hTd3
  have hAgbd3 : MemAgreeOn (fun q => Untagged q) sd2 sd3' := fun q hu => by rw [el0ReadByte_of_atState hTd3 hu, el0ReadByte_seeReset]
  have hUbd3 : ∀ {k : Nat} (hk : k < 31), k ≠ 0 → k ≠ 1 → gprAt sd3' k = gprAt sd2 k := by
    intro k hk h0 h1; rw [gprAt_of_atState hTd3 hk, gprAt_eq_getElem hk]; unfold b4_g_27 b4_g_26
    rw [getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega)]
  have hFrd3' := ecGenFrame_step_reg hFrd2 hPre.spGe224 hPre.spLow hTd3.1 hTd3.2.2.1 (hUbd3 (by decide) (by decide) (by decide)) (fun k hlo hhi => hUbd3 (by omega) (by omega) (by omega)) hAgbd3
  have hAccd3' := ecgen_gejMemAt_of_memAgree hAccd2 hAgbd3 (fun _ h => untagged_of_inRange (ecgen_acc_low hPre.spGe224 hPre.spLow) h)
  have hx0_d3 : gprAt sd3' 0 = s₀.regs.SP_EL0 - 144#64 := by
    rw [gprAt_of_atState hTd3 (by decide)]; unfold b4_g_27 b4_g_26
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 25) _ _ 0 80, hFrd2.sp, ecgen_sp_add80]
  have hx1_d3 : gprAt sd3' 1 = s₀.regs.SP_EL0 - 144#64 := by
    rw [gprAt_of_atState hTd3 (by decide)]; unfold b4_g_27
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 26) _ _ 1 80, hFrd2.sp, ecgen_sp_add80]
  obtain ⟨ncd3, sd3, rcd3, hAtd3, hWd3, ⟨acc4, hAccd3, hCAd3, hmD3⟩, hSpd3, hCSd3, hAgd3⟩ :=
    call_gej_double good det sites.bl27 hDbl s₀ sd3' (s₀.regs.SP_EL0 - 144#64) (s₀.regs.SP_EL0 - 144#64) acc3 hCAd2
      (EcGenAccP s₀.regs.SP_EL0 maxD) hFrd3'.walk (ecgen_acc_low hPre.spGe224 hPre.spLow) (ecgen_acc_low hPre.spGe224 hPre.spLow)
      (fun _ h => ecgen_accP_notAcc hPre.spGe224 hPre.spLow hPre.stackSplit h)
      (fun _ h => by rw [hFrd3'.sp]; exact ecgen_accP_notScr hPre hDblLe h)
      (fun sp hW hLR hsp => (hPre.calleePre sp hW hLR (hsp.trans hFrd3'.sp)).1)
      hx0_d3 hx1_d3 hAccd3' sd3' hAtd3' rfl
  rw [ecgen_pcAt_step] at hAtd3
  have hFrd3 := ecGenFrame_step_call hFrd3' hWd3 hSpd3 hCSd3 hAgd3 (fun _ h => ⟨untagged_of_inRange (ecgen_save_low hPre.spGe224 hPre.spLow) h, ⟨untagged_of_inRange (ecgen_save_low hPre.spGe224 hPre.spLow) h, Or.inl h⟩⟩)
  have hLimbd3 : gprAt sd3 21 = limb := (hCSd3 21 (by omega) (by omega)).trans ((hUbd3 (by decide) (by decide) (by decide)).trans hLimbd2)
  have hShd3 : gprAt sd3 22 = BitVec.ofNat 64 (4 * rem) := (hCSd3 22 (by omega) (by omega)).trans ((hUbd3 (by decide) (by decide) (by decide)).trans hShd2)
  have hx20_d3 : gprAt sd3 20 = kPtr := (hCSd3 20 (by omega) (by omega)).trans ((hUbd3 (by decide) (by decide) (by decide)).trans hx20_d2)
  have hEd3 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (224 + maxD) q) s sd3 :=
    fun q hq => (hAgd3 q ⟨hq.1, ⟨hq.1, Or.inr hq.2⟩⟩).trans ((hAgbd3 q hq.1).trans (hEd2 q hq))
  -- Table select: block5 + bl31
  have hSts : atState s₀ sd3.regs.gpr sd3.regs.SP_EL0 none (el0ReadByte? (seeReset sd3)) sd3 := atState_of_walk hFrd3.walk
  obtain ⟨nbts, sts', rbts, hAtts', hTts⟩ := block5 E good det s₀ base sd3.regs.gpr sd3.regs.SP_EL0 none (el0ReadByte? (seeReset sd3)) hCode ⟨trivial⟩ sd3 hAtd3 hSts
  dsimp only [atSnap, block5_out] at hTts
  have hAgbts : MemAgreeOn (fun q => Untagged q) sd3 sts' := fun q hu => by rw [el0ReadByte_of_atState hTts hu, el0ReadByte_seeReset]
  have hUbts : ∀ {k : Nat} (hk : k < 31), k ≠ 0 → k ≠ 1 → k ≠ 8 → gprAt sts' k = gprAt sd3 k := by
    intro k hk h0 h1 h8; rw [gprAt_of_atState hTts hk, gprAt_eq_getElem hk]; unfold b5_g_31 b5_g_30 b5_g_29
    rw [getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega)]
  have hFrts' := ecGenFrame_step_reg hFrd3 hPre.spGe224 hPre.spLow hTts.1 hTts.2.2.1 (hUbts (by decide) (by decide) (by decide) (by decide)) (fun k hlo hhi => hUbts (by omega) (by omega) (by omega) (by omega)) hAgbts
  have hAccts' := ecgen_gejMemAt_of_memAgree hAccd3 hAgbts (fun _ h => untagged_of_inRange (ecgen_acc_low hPre.spGe224 hPre.spLow) h)
  have hx0_ts : gprAt sts' 0 = s₀.regs.SP_EL0 - 216#64 := by
    rw [gprAt_of_atState hTts (by decide)]; unfold b5_g_31 b5_g_30
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 29) _ _ 0 8, hFrd3.sp, ecgen_sp_add8]
  have hx1_ts : gprAt sts' 1 = (limb >>> ((BitVec.ofNat 64 (4 * rem)).toNat % 64)) &&& 15#64 := by
    rw [gprAt_of_atState hTts (by decide)]; unfold b5_g_31
    rw [getElem_setIfInBounds_eq _ (by decide), ecgen_and15_val]
    unfold b5_g_30 b5_g_29
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide),
        ecgen_lsrv_val 22 21 8 (by decide) (by decide)]
    have hL' : sd3.regs.gpr[(21 : BitVec 5).toNat] = limb := by rw [← gprAt_eq_getElem (by decide)]; exact hLimbd3
    have hS' : sd3.regs.gpr[(22 : BitVec 5).toNat] = BitVec.ofNat 64 (4 * rem) := by rw [← gprAt_eq_getElem (by decide)]; exact hShd3
    rw [hL', hS']
  obtain ⟨ncts, sts, rcts, hAtts, hWts, hPt_ts, hSpts, hCSts, hAgts⟩ :=
    call_table_select good det sites.bl31 hTS s₀ sts' (EcGenPtP s₀.regs.SP_EL0 maxD) hFrts'.walk
      (ecgen_nibble_lt16 limb _) (fun _ h => h.1)
      (fun _ h => ecgen_ptP_notPt hPre.spGe224 hPre.spLow hPre.stackSplit h)
      (fun _ h => by rw [hFrts'.sp]; exact ecgen_ptP_notScr hPre hTsLe h)
      (fun sp hW hLR hsp hLink => (hPre.calleePre sp hW hLR (hsp.trans hFrts'.sp)).2.1
        (fun q hq => (hLink q hq.1).trans ((hAgbts q hq.1).trans ((hEd3 q hq).trans (hEntry q hq)))))
      hx0_ts hx1_ts sts' hAtts' rfl
  rw [ecgen_pcAt_step] at hAtts
  rw [ecgen_nibble_eq limb rem hrem] at hPt_ts
  have hFrts := ecGenFrame_step_call hFrts' hWts hSpts hCSts hAgts (fun _ h => ⟨untagged_of_inRange (ecgen_save_low hPre.spGe224 hPre.spLow) h, Or.inr (Or.inl h)⟩)
  have hAccts := ecgen_gejMemAt_of_memAgree hAccts' hAgts (fun _ h => ⟨untagged_of_inRange (ecgen_acc_low hPre.spGe224 hPre.spLow) h, Or.inl h⟩)
  have hLimbts : gprAt sts 21 = limb := (hCSts 21 (by omega) (by omega)).trans ((hUbts (by decide) (by decide) (by decide) (by decide)).trans hLimbd3)
  have hShts : gprAt sts 22 = BitVec.ofNat 64 (4 * rem) := (hCSts 22 (by omega) (by omega)).trans ((hUbts (by decide) (by decide) (by decide) (by decide)).trans hShd3)
  have hx20_ts : gprAt sts 20 = kPtr := (hCSts 20 (by omega) (by omega)).trans ((hUbts (by decide) (by decide) (by decide) (by decide)).trans hx20_d3)
  have hEts : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (224 + maxD) q) s sts :=
    fun q hq => (hAgts q ⟨hq.1, Or.inr (Or.inr hq.2)⟩).trans ((hAgbts q hq.1).trans (hEd3 q hq))
  -- AddGe: block6 + bl35
  have hSag : atState s₀ sts.regs.gpr sts.regs.SP_EL0 none (el0ReadByte? (seeReset sts)) sts := atState_of_walk hFrts.walk
  obtain ⟨nbag, sag', rbag, hAtag', hTag⟩ := block6 E good det s₀ base sts.regs.gpr sts.regs.SP_EL0 none (el0ReadByte? (seeReset sts)) hCode ⟨trivial⟩ sts hAtts hSag
  dsimp only [atSnap, block6_out] at hTag
  have hAgbag : MemAgreeOn (fun q => Untagged q) sts sag' := fun q hu => by rw [el0ReadByte_of_atState hTag hu, el0ReadByte_seeReset]
  have hUbag : ∀ {k : Nat} (hk : k < 31), k ≠ 0 → k ≠ 1 → k ≠ 2 → gprAt sag' k = gprAt sts k := by
    intro k hk h0 h1 h2; rw [gprAt_of_atState hTag hk, gprAt_eq_getElem hk]; unfold b6_g_35 b6_g_34 b6_g_33
    rw [getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega)]
  have hFrag' := ecGenFrame_step_reg hFrts hPre.spGe224 hPre.spLow hTag.1 hTag.2.2.1 (hUbag (by decide) (by decide) (by decide) (by decide)) (fun k hlo hhi => hUbag (by omega) (by omega) (by omega) (by omega)) hAgbag
  have hAccag' := ecgen_gejMemAt_of_memAgree hAccts hAgbag (fun _ h => untagged_of_inRange (ecgen_acc_low hPre.spGe224 hPre.spLow) h)
  have hPtag'  := ecgen_geMemAt_of_memAgree hPt_ts hAgbag (fun _ h => untagged_of_inRange (ecgen_pt_low hPre.spGe224 hPre.spLow) h)
  have hx0_ag : gprAt sag' 0 = s₀.regs.SP_EL0 - 144#64 := by
    rw [gprAt_of_atState hTag (by decide)]; unfold b6_g_35 b6_g_34 b6_g_33
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 32) _ _ 0 80, hFrts.sp, ecgen_sp_add80]
  have hx1_ag : gprAt sag' 1 = s₀.regs.SP_EL0 - 144#64 := by
    rw [gprAt_of_atState hTag (by decide)]; unfold b6_g_35 b6_g_34
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 33) _ _ 1 80, hFrts.sp, ecgen_sp_add80]
  have hx2_ag : gprAt sag' 2 = s₀.regs.SP_EL0 - 216#64 := by
    rw [gprAt_of_atState hTag (by decide)]; unfold b6_g_35
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 34) _ _ 2 8, hFrts.sp, ecgen_sp_add8]
  have hNibLt : limbNibble limb (15 - rem) < 16 := by rw [← ecgen_nibble_eq limb rem hrem]; exact ecgen_nibble_lt16 limb _
  obtain ⟨ncag, sag, rcag, hAtag, hWag, ⟨acc5, hAcc5, hCA5, hm5⟩, hSpag, hCSag, hAgag⟩ :=
    call_gej_add_ge good det sites.bl35 hAG s₀ sag' acc4 (ctGTableGeVal (limbNibble limb (15 - rem))) hCAd3
      (ctGTableGeVal_canonical _ hNibLt) (EcGenAccP s₀.regs.SP_EL0 maxD) hFrag'.walk
      (ecgen_acc_low hPre.spGe224 hPre.spLow) (ecgen_pt_low hPre.spGe224 hPre.spLow) (fun _ h => h.1)
      (fun _ h => ecgen_accP_notAcc hPre.spGe224 hPre.spLow hPre.stackSplit h)
      (fun _ h => by rw [hFrag'.sp]; exact ecgen_accP_notScr hPre hAgLe h)
      (fun sp hW hLR hsp => (hPre.calleePre sp hW hLR (hsp.trans hFrag'.sp)).2.2)
      hx0_ag hx1_ag hx2_ag hAccag' hPtag' sag' hAtag' rfl
  rw [ecgen_pcAt_step] at hAtag
  have hFrag := ecGenFrame_step_call hFrag' hWag hSpag hCSag hAgag (fun _ h => ⟨untagged_of_inRange (ecgen_save_low hPre.spGe224 hPre.spLow) h, Or.inl h⟩)
  have hAff4 : acc4.toJacPt.toAff = affDouble (affDouble (affDouble (affDouble acc.toJacPt.toAff))) := by
    rw [hmD3, jacDouble_sound, hmD2, jacDouble_sound, hmD1, jacDouble_sound, hmD0, jacDouble_sound]
  rw [hAff4] at hm5
  exact ⟨nbd0 + ncd0 + nbd1 + ncd1 + nbd2 + ncd2 + nbd3 + ncd3 + nbts + ncts + nbag + ncag, sag,
    (((((((((((rbd0.append rcd0).append rbd1).append rcd1).append rbd2).append rcd2).append rbd3).append rcd3).append rbts).append rcts).append rbag).append rcag),
    hAtag, hFrag, ⟨acc5, hAcc5, hCA5, hm5⟩,
    (hCSag 20 (by omega) (by omega)).trans ((hUbag (by decide) (by decide) (by decide) (by decide)).trans hx20_ts),
    (hCSag 21 (by omega) (by omega)).trans ((hUbag (by decide) (by decide) (by decide) (by decide)).trans hLimbts),
    (hCSag 22 (by omega) (by omega)).trans ((hUbag (by decide) (by decide) (by decide) (by decide)).trans hShts),
    fun q hq => (hAgag q ⟨hq.1, Or.inr hq.2⟩).trans ((hAgbag q hq.1).trans (hEts q hq))⟩

private theorem ecgen_limb0_run {E : Env} [FL : FieldLaw Fp] (hc : FpCompat FL)
    {α : Type} (M : AddMonoidLaw α) (embed : α → AffPt Fp) (hzero : embed M.zero = .inf) (hadd : ∀ a b, embed (M.add a b) = affAdd (embed a) (embed b))
    (G : α) (hG : embed G = (ctGTableGeVal 1).toAffPt)
    (good : E.Safe) (det : CodeDet E.code)
    {base rPtr kPtr gejDoublePC tableSelectPC gejAddGePC limb : BitVec 64}
    {dblStack tsStack addGeStack : Nat}
    {dblPre : BitVec 64 → BitVec 64 → State → Prop} {tsPre : BitVec 64 → State → Prop}
    {addGePre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (sites : EcmultGenSites E base gejDoublePC tableSelectPC gejAddGePC)
    (hDbl : GejDoubleCalleeContract E gejDoublePC dblStack dblPre)
    (hTS  : TableSelectCalleeContract E tableSelectPC ctGTableGeVal tsStack tsPre)
    (hAG  : GejAddGeCalleeContract E gejAddGePC addGeStack addGePre)
    (s₀ : State) (accInit : α)
    (hPre : EcmultGenPre E base dblStack tsStack addGeStack dblPre tsPre addGePre rPtr kPtr s₀)
    (rem k : Nat) (hsum : k + rem = 15) :
    ∀ (s : State) (acc : GejVal), GejCanonical acc →
      acc.toJacPt.toAff = embed (ecmultGenInner M (fun i => smul M i G) limb accInit k) →
      MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (224 + ecmultGenCalleeStack dblStack tsStack addGeStack) q) s₀ s →
      EcGenFrame s₀ rPtr s → GejMemAt s (s₀.regs.SP_EL0 - 144#64) acc →
      gprAt s 20 = kPtr → gprAt s 21 = limb → gprAt s 22 = BitVec.ofNat 64 (4 * rem) →
      Contract E (pcAt base 16) (pcAt base 39) (fun s' => s' = s)
        (fun t => EcGenFrame s₀ rPtr t ∧
          (∃ acc' : GejVal, GejMemAt t (s₀.regs.SP_EL0 - 144#64) acc' ∧ GejCanonical acc' ∧
            acc'.toJacPt.toAff = embed (ecmultGenInner M (fun i => smul M i G) limb accInit 16)) ∧
          gprAt t 20 = kPtr ∧ MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (224 + ecmultGenCalleeStack dblStack tsStack addGeStack) q) s t) := by
  induction rem generalizing k with
  | zero =>
    intro s acc hCA hAff hEntry hFr hAcc hx20 hLimb hSh s' hAt heq; subst s'
    obtain ⟨nb, s1, rb, hAt1, hFr1, ⟨acc1, hAcc1, hCA1, hm1⟩, hx20_1, hLimb1, hSh1, hEb⟩ :=
      ecgen_limb0_body hc good det hCode sites hDbl hTS hAG s₀ s 0 (by omega) acc hCA hPre hEntry hFr hAcc hx20 hLimb hSh s hAt rfl
    have hS1 : atState s₀ s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)) s1 := atState_of_walk hFr1.walk
    have hCond : condHolds (⟨524266, 1⟩ : Branch.BCond.Fields).cond (b7_fl_38 base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1))) = false := by
      unfold b7_fl_38
      have hsub : (b7_g_37 base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)))[22] = 0#64 - 4#64 := by
        unfold b7_g_37; rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 36) _ _ 22 22 4 (by decide)]
        have hs' : s1.regs.gpr[(22 : BitVec 5).toNat] = BitVec.ofNat 64 (4 * 0) := by rw [← gprAt_eq_getElem (by decide)]; exact hSh1
        rw [hs', ecgen_sub4_zero]
      exact ecgen_cmn4_ne_false (pcAt base 37) s1.regs.SP_EL0 _ 22#5 (by decide) hsub
    obtain ⟨nf, t, rf, hAtF, hTF⟩ := block7_fall E good det s₀ base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)) hCode ⟨trivial⟩ hPre.brLow38 hCond s1 hAt1 hS1
    dsimp only [atSnap, block7_out] at hTF
    have hAgf : MemAgreeOn (fun q => Untagged q) s1 t := fun q hu => by rw [el0ReadByte_of_atState hTF hu, el0ReadByte_seeReset]
    have hUf : ∀ {i : Nat} (hi : i < 31), i ≠ 22 → gprAt t i = gprAt s1 i := by
      intro i hi hne; rw [gprAt_of_atState hTF hi, gprAt_eq_getElem hi]; unfold b7_g_38 b7_g_37
      rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]
    have hk15 : k = 15 := by omega
    subst hk15
    have hAff1 : acc1.toJacPt.toAff = embed (ecmultGenInner M (fun i => smul M i G) limb accInit 16) := by
      change acc1.toJacPt.toAff = embed (M.add (dbl M (dbl M (dbl M (dbl M (ecmultGenInner M (fun i => smul M i G) limb accInit 15))))) (smul M (limbNibble limb 15) G))
      have hn : limbNibble limb 15 < 16 := by
        have he : 15 - (15 - 15) = 15 := by omega
        have hl := ecgen_nibble_eq limb (15 - 15) (by omega)
        rw [he] at hl
        rw [← hl]
        exact ecgen_nibble_lt16 limb _
      rw [hm1, hAff, hadd, ctGTable_eq_smul hc M embed hzero hadd G hG _ hn]
      simp only [dbl, hadd, affAdd_self_eq_affDouble]
    exact ⟨nb + nf, t, rb.append rf, hAtF,
      ecGenFrame_step_reg hFr1 hPre.spGe224 hPre.spLow hTF.1 hTF.2.2.1 (hUf (by decide) (by decide)) (fun i hlo hhi => hUf (by omega) (by omega)) hAgf,
      ⟨acc1, ecgen_gejMemAt_of_memAgree hAcc1 hAgf (fun _ h => untagged_of_inRange (ecgen_acc_low hPre.spGe224 hPre.spLow) h), hCA1, hAff1⟩,
      (hUf (by decide) (by decide)).trans hx20_1,
      fun q hq => (hAgf q hq.1).trans (hEb q hq)⟩
  | succ r ih =>
    intro s acc hCA hAff hEntry hFr hAcc hx20 hLimb hSh s' hAt heq; subst s'
    obtain ⟨nb, s1, rb, hAt1, hFr1, ⟨acc1, hAcc1, hCA1, hm1⟩, hx20_1, hLimb1, hSh1, hEb⟩ :=
      ecgen_limb0_body hc good det hCode sites hDbl hTS hAG s₀ s (r + 1) (by omega) acc hCA hPre hEntry hFr hAcc hx20 hLimb hSh s hAt rfl
    have hS1 : atState s₀ s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)) s1 := atState_of_walk hFr1.walk
    have hsub : (b7_g_37 base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)))[22] = BitVec.ofNat 64 (4 * r) := by
      unfold b7_g_37; rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 36) _ _ 22 22 4 (by decide)]
      have hs' : s1.regs.gpr[(22 : BitVec 5).toNat] = BitVec.ofNat 64 (4 * (r + 1)) := by rw [← gprAt_eq_getElem (by decide)]; exact hSh1
      rw [hs', ecgen_sub4_step]
    have hCond : condHolds (⟨524266, 1⟩ : Branch.BCond.Fields).cond (b7_fl_38 base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1))) = true := by
      unfold b7_fl_38
      exact ecgen_cmn4_ne_true (pcAt base 37) s1.regs.SP_EL0 _ 22#5 (by decide) r (by omega) hsub
    obtain ⟨nt, s2, rt, hAt2, hTT⟩ := block7_taken E good det s₀ base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)) hCode ⟨trivial⟩ hPre.brLow38 hCond s1 hAt1 hS1
    dsimp only [atSnap, block7_out] at hTT
    have hAgt : MemAgreeOn (fun q => Untagged q) s1 s2 := fun q hu => by rw [el0ReadByte_of_atState hTT hu, el0ReadByte_seeReset]
    have hUt : ∀ {i : Nat} (hi : i < 31), i ≠ 22 → gprAt s2 i = gprAt s1 i := by
      intro i hi hne; rw [gprAt_of_atState hTT hi, gprAt_eq_getElem hi]; unfold b7_g_38 b7_g_37
      rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]
    have hFr2 := ecGenFrame_step_reg hFr1 hPre.spGe224 hPre.spLow hTT.1 hTT.2.2.1 (hUt (by decide) (by decide)) (fun i hlo hhi => hUt (by omega) (by omega)) hAgt
    have hAcc2 := ecgen_gejMemAt_of_memAgree hAcc1 hAgt (fun _ h => untagged_of_inRange (ecgen_acc_low hPre.spGe224 hPre.spLow) h)
    have hSh2 : gprAt s2 22 = BitVec.ofNat 64 (4 * r) := by
      rw [gprAt_of_atState hTT (by decide)]; unfold b7_g_38
      rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]; exact hsub
    have hAff1 : acc1.toJacPt.toAff = embed (ecmultGenInner M (fun i => smul M i G) limb accInit (k + 1)) := by
      change acc1.toJacPt.toAff = embed (M.add (dbl M (dbl M (dbl M (dbl M (ecmultGenInner M (fun i => smul M i G) limb accInit k))))) (smul M (limbNibble limb k) G))
      have hk_eq : 15 - (r + 1) = k := by omega
      have hn : limbNibble limb k < 16 := by
        have he : 15 - (15 - k) = k := by omega
        have hl := ecgen_nibble_eq limb (15 - k) (by omega)
        rw [he] at hl
        rw [← hl]
        exact ecgen_nibble_lt16 limb _
      rw [hm1, hk_eq, hAff, hadd, ctGTable_eq_smul hc M embed hzero hadd G hG _ hn]
      simp only [dbl, hadd, affAdd_self_eq_affDouble]
    obtain ⟨nrec, t, rrec, hAtF, hFrF, hOutF, hx20_F, hErec⟩ :=
      ih (k + 1) (by omega) s2 acc1 hCA1 hAff1
        (fun q hq => (hAgt q hq.1).trans ((hEb q hq).trans (hEntry q hq))) hFr2 hAcc2 ((hUt (by decide) (by decide)).trans hx20_1) ((hUt (by decide) (by decide)).trans hLimb1) hSh2 s2 hAt2 rfl
    exact ⟨nb + nt + nrec, t, (rb.append rt).append rrec, hAtF, hFrF, hOutF, hx20_F, fun q hq => (hErec q hq).trans ((hAgt q hq.1).trans (hEb q hq))⟩


/-! ## Block 8 Summary (`[39 .. 41)`): Load `k.d2` & Set Shift = 60 -/

private theorem ecgen_b8_off : LoadStore.LdrImmU.offset (⟨1, 2, 20, 21⟩) = 16#64 := by decide
private theorem ecgen_b8_db  : IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrImmU.dsz (⟨1, 2, 20, 21⟩)) = 8 := by decide

private theorem ecgen_b8_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr kPtr : BitVec 64} {dblStack tsStack addGeStack : Nat}
    {dblPre : BitVec 64 → BitVec 64 → State → Prop} {tsPre : BitVec 64 → State → Prop}
    {addGePre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (s₀ s : State) (k : Limbs4)
    (hPre : EcmultGenPre E base dblStack tsStack addGeStack dblPre tsPre addGePre rPtr kPtr s₀)
    (hFr : EcGenFrame s₀ rPtr s) (hx20 : gprAt s 20 = kPtr) (hK : FeMemAt s kPtr k) :
    Contract E (pcAt base 39) (pcAt base 41) (fun s' => s' = s)
      (fun t => EcGenFrame s₀ rPtr t ∧
        gprAt t 20 = kPtr ∧ gprAt t 21 = k.d2 ∧
        gprAt t 22 = BitVec.ofNat 64 (4 * 15) ∧
        MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hFr.walk
  have hg20 : g[20] = kPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hx20
  let d : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrImmU.dsz (⟨1, 2, 20, 21⟩)) * 8) :=
    k.d2.cast (by decide)
  have hOk : Block8Ok E s₀ base g sp none V d := by
    refine ⟨?_, ?_⟩
    · rw [baseOf_gpr _ _ 20#5 (by decide), show g[(20#5).toNat] = kPtr from hg20, ecgen_b8_off]
      refine { low := by rw [ecgen_b8_db, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hPre.kLow; omega)]; have := hPre.kLow; omega
               normal := fun j hj => by rw [ecgen_b8_db] at hj; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hPre.kNormal (16 + j) (by omega)
               bytes := fun j hj => by
                 rw [ecgen_b8_db] at hj
                 dsimp only [V]; rw [el0ReadByte_seeReset]
                 have hd : d.extractLsb' (8 * j) 8 = k.d2.extractLsb' (8 * j) 8 := rfl
                 rw [hd]; exact hK.2.2.1 j hj }
    · rw [baseOf_gpr _ _ 20#5 (by decide), show g[(20#5).toNat] = kPtr from hg20, ecgen_b8_off, ecgen_b8_db]
      exact hPre.kAl 16 (by decide)
  obtain ⟨n, t, r, hAt', hT⟩ := block8 E good det s₀ base g sp none V d hCode hOk s hAt hS
  dsimp only [atSnap, block8_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := fun q hu => by
    rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have hUnt : ∀ {i : Nat} (hi : i < 31), i ≠ 21 → i ≠ 22 → gprAt t i = gprAt s i := by
    intro i hi h1 h2; rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b8_g_41 b8_g_40
    rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]
  refine ⟨n, t, r, hAt',
    ecGenFrame_step_reg hFr hPre.spGe224 hPre.spLow hT.1 hT.2.2.1
      (hUnt (by decide) (by decide) (by decide))
      (fun i hlo hhi => hUnt (by omega) (by omega) (by omega)) hAg,
    ?_, ?_, ?_, hAg⟩
  · exact hUnt (by decide) (by decide) (by decide) |>.trans hx20
  · rw [gprAt_of_atState hT (by decide)]; unfold b8_g_41 b8_g_40
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
    exact loadVal_64_id (d.cast (by decide))
  · rw [gprAt_of_atState hT (by decide)]; unfold b8_g_41
    rw [getElem_setIfInBounds_eq _ (by decide), ecgen_movz_60 22 _]


/-! ## Limb 1 Loop (`[41 .. 64)`): 16 Nibbles -/

private theorem ecgen_limb1_body {E : Env} [FL : FieldLaw Fp] (_hc : FpCompat FL)
    (good : E.Safe) (det : CodeDet E.code)
    {base rPtr kPtr gejDoublePC tableSelectPC gejAddGePC limb : BitVec 64}
    {dblStack tsStack addGeStack : Nat}
    {dblPre : BitVec 64 → BitVec 64 → State → Prop} {tsPre : BitVec 64 → State → Prop}
    {addGePre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (sites : EcmultGenSites E base gejDoublePC tableSelectPC gejAddGePC)
    (hDbl : GejDoubleCalleeContract E gejDoublePC dblStack dblPre)
    (hTS  : TableSelectCalleeContract E tableSelectPC ctGTableGeVal tsStack tsPre)
    (hAG  : GejAddGeCalleeContract E gejAddGePC addGeStack addGePre)
    (s₀ s : State) (rem : Nat) (hrem : rem < 16) (acc : GejVal) (hCA : GejCanonical acc)
    (hPre : EcmultGenPre E base dblStack tsStack addGeStack dblPre tsPre addGePre rPtr kPtr s₀)
    (hEntry : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (224 + ecmultGenCalleeStack dblStack tsStack addGeStack) q) s₀ s)
    (hFr : EcGenFrame s₀ rPtr s) (hAcc : GejMemAt s (s₀.regs.SP_EL0 - 144#64) acc)
    (hx20 : gprAt s 20 = kPtr) (hLimb : gprAt s 21 = limb) (hSh : gprAt s 22 = BitVec.ofNat 64 (4 * rem)) :
    Contract E (pcAt base 41) (pcAt base 61) (fun s' => s' = s)
      (fun t => EcGenFrame s₀ rPtr t ∧
        (∃ acc' : GejVal, GejMemAt t (s₀.regs.SP_EL0 - 144#64) acc' ∧ GejCanonical acc' ∧
          acc'.toJacPt.toAff = affAdd (affDouble (affDouble (affDouble (affDouble acc.toJacPt.toAff))))
            (ctGTableGeVal (limbNibble limb (15 - rem))).toAffPt) ∧
        gprAt t 20 = kPtr ∧ gprAt t 21 = limb ∧ gprAt t 22 = BitVec.ofNat 64 (4 * rem) ∧
        MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (224 + ecmultGenCalleeStack dblStack tsStack addGeStack) q) s t) := by
  intro s' hAt heq; subst s'
  let maxD := ecmultGenCalleeStack dblStack tsStack addGeStack
  have hDblLe : dblStack ≤ maxD := Nat.le_max_left _ _
  have hTsLe  : tsStack ≤ maxD := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hAgLe  : addGeStack ≤ maxD := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  -- Double 1: block9 + bl43
  have hSd0 : atState s₀ s.regs.gpr s.regs.SP_EL0 none (el0ReadByte? (seeReset s)) s := atState_of_walk hFr.walk
  obtain ⟨nbd0, sd0', rbd0, hAtd0', hTd0⟩ := block9 E good det s₀ base s.regs.gpr s.regs.SP_EL0 none (el0ReadByte? (seeReset s)) hCode ⟨trivial⟩ s hAt hSd0
  dsimp only [atSnap, block9_out] at hTd0
  have hAgbd0 : MemAgreeOn (fun q => Untagged q) s sd0' := fun q hu => by rw [el0ReadByte_of_atState hTd0 hu, el0ReadByte_seeReset]
  have hUbd0 : ∀ {k : Nat} (hk : k < 31), k ≠ 0 → k ≠ 1 → gprAt sd0' k = gprAt s k := by
    intro k hk h0 h1; rw [gprAt_of_atState hTd0 hk, gprAt_eq_getElem hk]; unfold b9_g_43 b9_g_42
    rw [getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega)]
  have hFrd0' := ecGenFrame_step_reg hFr hPre.spGe224 hPre.spLow hTd0.1 hTd0.2.2.1 (hUbd0 (by decide) (by decide) (by decide)) (fun k hlo hhi => hUbd0 (by omega) (by omega) (by omega)) hAgbd0
  have hAccd0' := ecgen_gejMemAt_of_memAgree hAcc hAgbd0 (fun _ h => untagged_of_inRange (ecgen_acc_low hPre.spGe224 hPre.spLow) h)
  have hx0_d0 : gprAt sd0' 0 = s₀.regs.SP_EL0 - 144#64 := by
    rw [gprAt_of_atState hTd0 (by decide)]; unfold b9_g_43 b9_g_42
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 41) _ _ 0 80, hFr.sp, ecgen_sp_add80]
  have hx1_d0 : gprAt sd0' 1 = s₀.regs.SP_EL0 - 144#64 := by
    rw [gprAt_of_atState hTd0 (by decide)]; unfold b9_g_43
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 42) _ _ 1 80, hFr.sp, ecgen_sp_add80]
  obtain ⟨ncd0, sd0, rcd0, hAtd0, hWd0, ⟨acc1, hAccd0, hCAd0, hmD0⟩, hSpd0, hCSd0, hAgd0⟩ :=
    call_gej_double good det sites.bl43 hDbl s₀ sd0' (s₀.regs.SP_EL0 - 144#64) (s₀.regs.SP_EL0 - 144#64) acc hCA
      (EcGenAccP s₀.regs.SP_EL0 maxD) hFrd0'.walk (ecgen_acc_low hPre.spGe224 hPre.spLow) (ecgen_acc_low hPre.spGe224 hPre.spLow)
      (fun _ h => ecgen_accP_notAcc hPre.spGe224 hPre.spLow hPre.stackSplit h)
      (fun _ h => by rw [hFrd0'.sp]; exact ecgen_accP_notScr hPre hDblLe h)
      (fun sp hW hLR hsp => (hPre.calleePre sp hW hLR (hsp.trans hFrd0'.sp)).1)
      hx0_d0 hx1_d0 hAccd0' sd0' hAtd0' rfl
  rw [ecgen_pcAt_step] at hAtd0
  have hFrd0 := ecGenFrame_step_call hFrd0' hWd0 hSpd0 hCSd0 hAgd0 (fun _ h => ⟨untagged_of_inRange (ecgen_save_low hPre.spGe224 hPre.spLow) h, ⟨untagged_of_inRange (ecgen_save_low hPre.spGe224 hPre.spLow) h, Or.inl h⟩⟩)
  have hLimbd0 : gprAt sd0 21 = limb := (hCSd0 21 (by omega) (by omega)).trans ((hUbd0 (by decide) (by decide) (by decide)).trans hLimb)
  have hShd0 : gprAt sd0 22 = BitVec.ofNat 64 (4 * rem) := (hCSd0 22 (by omega) (by omega)).trans ((hUbd0 (by decide) (by decide) (by decide)).trans hSh)
  have hx20_d0 : gprAt sd0 20 = kPtr := (hCSd0 20 (by omega) (by omega)).trans ((hUbd0 (by decide) (by decide) (by decide)).trans hx20)
  have hEd0 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (224 + maxD) q) s sd0 :=
    fun q hq => (hAgd0 q ⟨hq.1, ⟨hq.1, Or.inr hq.2⟩⟩).trans ((hAgbd0 q hq.1))
  -- Double 2: block10 + bl46
  have hSd1 : atState s₀ sd0.regs.gpr sd0.regs.SP_EL0 none (el0ReadByte? (seeReset sd0)) sd0 := atState_of_walk hFrd0.walk
  obtain ⟨nbd1, sd1', rbd1, hAtd1', hTd1⟩ := block10 E good det s₀ base sd0.regs.gpr sd0.regs.SP_EL0 none (el0ReadByte? (seeReset sd0)) hCode ⟨trivial⟩ sd0 hAtd0 hSd1
  dsimp only [atSnap, block10_out] at hTd1
  have hAgbd1 : MemAgreeOn (fun q => Untagged q) sd0 sd1' := fun q hu => by rw [el0ReadByte_of_atState hTd1 hu, el0ReadByte_seeReset]
  have hUbd1 : ∀ {k : Nat} (hk : k < 31), k ≠ 0 → k ≠ 1 → gprAt sd1' k = gprAt sd0 k := by
    intro k hk h0 h1; rw [gprAt_of_atState hTd1 hk, gprAt_eq_getElem hk]; unfold b10_g_46 b10_g_45
    rw [getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega)]
  have hFrd1' := ecGenFrame_step_reg hFrd0 hPre.spGe224 hPre.spLow hTd1.1 hTd1.2.2.1 (hUbd1 (by decide) (by decide) (by decide)) (fun k hlo hhi => hUbd1 (by omega) (by omega) (by omega)) hAgbd1
  have hAccd1' := ecgen_gejMemAt_of_memAgree hAccd0 hAgbd1 (fun _ h => untagged_of_inRange (ecgen_acc_low hPre.spGe224 hPre.spLow) h)
  have hx0_d1 : gprAt sd1' 0 = s₀.regs.SP_EL0 - 144#64 := by
    rw [gprAt_of_atState hTd1 (by decide)]; unfold b10_g_46 b10_g_45
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 44) _ _ 0 80, hFrd0.sp, ecgen_sp_add80]
  have hx1_d1 : gprAt sd1' 1 = s₀.regs.SP_EL0 - 144#64 := by
    rw [gprAt_of_atState hTd1 (by decide)]; unfold b10_g_46
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 45) _ _ 1 80, hFrd0.sp, ecgen_sp_add80]
  obtain ⟨ncd1, sd1, rcd1, hAtd1, hWd1, ⟨acc2, hAccd1, hCAd1, hmD1⟩, hSpd1, hCSd1, hAgd1⟩ :=
    call_gej_double good det sites.bl46 hDbl s₀ sd1' (s₀.regs.SP_EL0 - 144#64) (s₀.regs.SP_EL0 - 144#64) acc1 hCAd0
      (EcGenAccP s₀.regs.SP_EL0 maxD) hFrd1'.walk (ecgen_acc_low hPre.spGe224 hPre.spLow) (ecgen_acc_low hPre.spGe224 hPre.spLow)
      (fun _ h => ecgen_accP_notAcc hPre.spGe224 hPre.spLow hPre.stackSplit h)
      (fun _ h => by rw [hFrd1'.sp]; exact ecgen_accP_notScr hPre hDblLe h)
      (fun sp hW hLR hsp => (hPre.calleePre sp hW hLR (hsp.trans hFrd1'.sp)).1)
      hx0_d1 hx1_d1 hAccd1' sd1' hAtd1' rfl
  rw [ecgen_pcAt_step] at hAtd1
  have hFrd1 := ecGenFrame_step_call hFrd1' hWd1 hSpd1 hCSd1 hAgd1 (fun _ h => ⟨untagged_of_inRange (ecgen_save_low hPre.spGe224 hPre.spLow) h, ⟨untagged_of_inRange (ecgen_save_low hPre.spGe224 hPre.spLow) h, Or.inl h⟩⟩)
  have hLimbd1 : gprAt sd1 21 = limb := (hCSd1 21 (by omega) (by omega)).trans ((hUbd1 (by decide) (by decide) (by decide)).trans hLimbd0)
  have hShd1 : gprAt sd1 22 = BitVec.ofNat 64 (4 * rem) := (hCSd1 22 (by omega) (by omega)).trans ((hUbd1 (by decide) (by decide) (by decide)).trans hShd0)
  have hx20_d1 : gprAt sd1 20 = kPtr := (hCSd1 20 (by omega) (by omega)).trans ((hUbd1 (by decide) (by decide) (by decide)).trans hx20_d0)
  have hEd1 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (224 + maxD) q) s sd1 :=
    fun q hq => (hAgd1 q ⟨hq.1, ⟨hq.1, Or.inr hq.2⟩⟩).trans ((hAgbd1 q hq.1).trans (hEd0 q hq))
  -- Double 3: block11 + bl49
  have hSd2 : atState s₀ sd1.regs.gpr sd1.regs.SP_EL0 none (el0ReadByte? (seeReset sd1)) sd1 := atState_of_walk hFrd1.walk
  obtain ⟨nbd2, sd2', rbd2, hAtd2', hTd2⟩ := block11 E good det s₀ base sd1.regs.gpr sd1.regs.SP_EL0 none (el0ReadByte? (seeReset sd1)) hCode ⟨trivial⟩ sd1 hAtd1 hSd2
  dsimp only [atSnap, block11_out] at hTd2
  have hAgbd2 : MemAgreeOn (fun q => Untagged q) sd1 sd2' := fun q hu => by rw [el0ReadByte_of_atState hTd2 hu, el0ReadByte_seeReset]
  have hUbd2 : ∀ {k : Nat} (hk : k < 31), k ≠ 0 → k ≠ 1 → gprAt sd2' k = gprAt sd1 k := by
    intro k hk h0 h1; rw [gprAt_of_atState hTd2 hk, gprAt_eq_getElem hk]; unfold b11_g_49 b11_g_48
    rw [getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega)]
  have hFrd2' := ecGenFrame_step_reg hFrd1 hPre.spGe224 hPre.spLow hTd2.1 hTd2.2.2.1 (hUbd2 (by decide) (by decide) (by decide)) (fun k hlo hhi => hUbd2 (by omega) (by omega) (by omega)) hAgbd2
  have hAccd2' := ecgen_gejMemAt_of_memAgree hAccd1 hAgbd2 (fun _ h => untagged_of_inRange (ecgen_acc_low hPre.spGe224 hPre.spLow) h)
  have hx0_d2 : gprAt sd2' 0 = s₀.regs.SP_EL0 - 144#64 := by
    rw [gprAt_of_atState hTd2 (by decide)]; unfold b11_g_49 b11_g_48
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 47) _ _ 0 80, hFrd1.sp, ecgen_sp_add80]
  have hx1_d2 : gprAt sd2' 1 = s₀.regs.SP_EL0 - 144#64 := by
    rw [gprAt_of_atState hTd2 (by decide)]; unfold b11_g_49
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 48) _ _ 1 80, hFrd1.sp, ecgen_sp_add80]
  obtain ⟨ncd2, sd2, rcd2, hAtd2, hWd2, ⟨acc3, hAccd2, hCAd2, hmD2⟩, hSpd2, hCSd2, hAgd2⟩ :=
    call_gej_double good det sites.bl49 hDbl s₀ sd2' (s₀.regs.SP_EL0 - 144#64) (s₀.regs.SP_EL0 - 144#64) acc2 hCAd1
      (EcGenAccP s₀.regs.SP_EL0 maxD) hFrd2'.walk (ecgen_acc_low hPre.spGe224 hPre.spLow) (ecgen_acc_low hPre.spGe224 hPre.spLow)
      (fun _ h => ecgen_accP_notAcc hPre.spGe224 hPre.spLow hPre.stackSplit h)
      (fun _ h => by rw [hFrd2'.sp]; exact ecgen_accP_notScr hPre hDblLe h)
      (fun sp hW hLR hsp => (hPre.calleePre sp hW hLR (hsp.trans hFrd2'.sp)).1)
      hx0_d2 hx1_d2 hAccd2' sd2' hAtd2' rfl
  rw [ecgen_pcAt_step] at hAtd2
  have hFrd2 := ecGenFrame_step_call hFrd2' hWd2 hSpd2 hCSd2 hAgd2 (fun _ h => ⟨untagged_of_inRange (ecgen_save_low hPre.spGe224 hPre.spLow) h, ⟨untagged_of_inRange (ecgen_save_low hPre.spGe224 hPre.spLow) h, Or.inl h⟩⟩)
  have hLimbd2 : gprAt sd2 21 = limb := (hCSd2 21 (by omega) (by omega)).trans ((hUbd2 (by decide) (by decide) (by decide)).trans hLimbd1)
  have hShd2 : gprAt sd2 22 = BitVec.ofNat 64 (4 * rem) := (hCSd2 22 (by omega) (by omega)).trans ((hUbd2 (by decide) (by decide) (by decide)).trans hShd1)
  have hx20_d2 : gprAt sd2 20 = kPtr := (hCSd2 20 (by omega) (by omega)).trans ((hUbd2 (by decide) (by decide) (by decide)).trans hx20_d1)
  have hEd2 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (224 + maxD) q) s sd2 :=
    fun q hq => (hAgd2 q ⟨hq.1, ⟨hq.1, Or.inr hq.2⟩⟩).trans ((hAgbd2 q hq.1).trans (hEd1 q hq))
  -- Double 4: block12 + bl52
  have hSd3 : atState s₀ sd2.regs.gpr sd2.regs.SP_EL0 none (el0ReadByte? (seeReset sd2)) sd2 := atState_of_walk hFrd2.walk
  obtain ⟨nbd3, sd3', rbd3, hAtd3', hTd3⟩ := block12 E good det s₀ base sd2.regs.gpr sd2.regs.SP_EL0 none (el0ReadByte? (seeReset sd2)) hCode ⟨trivial⟩ sd2 hAtd2 hSd3
  dsimp only [atSnap, block12_out] at hTd3
  have hAgbd3 : MemAgreeOn (fun q => Untagged q) sd2 sd3' := fun q hu => by rw [el0ReadByte_of_atState hTd3 hu, el0ReadByte_seeReset]
  have hUbd3 : ∀ {k : Nat} (hk : k < 31), k ≠ 0 → k ≠ 1 → gprAt sd3' k = gprAt sd2 k := by
    intro k hk h0 h1; rw [gprAt_of_atState hTd3 hk, gprAt_eq_getElem hk]; unfold b12_g_52 b12_g_51
    rw [getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega)]
  have hFrd3' := ecGenFrame_step_reg hFrd2 hPre.spGe224 hPre.spLow hTd3.1 hTd3.2.2.1 (hUbd3 (by decide) (by decide) (by decide)) (fun k hlo hhi => hUbd3 (by omega) (by omega) (by omega)) hAgbd3
  have hAccd3' := ecgen_gejMemAt_of_memAgree hAccd2 hAgbd3 (fun _ h => untagged_of_inRange (ecgen_acc_low hPre.spGe224 hPre.spLow) h)
  have hx0_d3 : gprAt sd3' 0 = s₀.regs.SP_EL0 - 144#64 := by
    rw [gprAt_of_atState hTd3 (by decide)]; unfold b12_g_52 b12_g_51
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 50) _ _ 0 80, hFrd2.sp, ecgen_sp_add80]
  have hx1_d3 : gprAt sd3' 1 = s₀.regs.SP_EL0 - 144#64 := by
    rw [gprAt_of_atState hTd3 (by decide)]; unfold b12_g_52
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 51) _ _ 1 80, hFrd2.sp, ecgen_sp_add80]
  obtain ⟨ncd3, sd3, rcd3, hAtd3, hWd3, ⟨acc4, hAccd3, hCAd3, hmD3⟩, hSpd3, hCSd3, hAgd3⟩ :=
    call_gej_double good det sites.bl52 hDbl s₀ sd3' (s₀.regs.SP_EL0 - 144#64) (s₀.regs.SP_EL0 - 144#64) acc3 hCAd2
      (EcGenAccP s₀.regs.SP_EL0 maxD) hFrd3'.walk (ecgen_acc_low hPre.spGe224 hPre.spLow) (ecgen_acc_low hPre.spGe224 hPre.spLow)
      (fun _ h => ecgen_accP_notAcc hPre.spGe224 hPre.spLow hPre.stackSplit h)
      (fun _ h => by rw [hFrd3'.sp]; exact ecgen_accP_notScr hPre hDblLe h)
      (fun sp hW hLR hsp => (hPre.calleePre sp hW hLR (hsp.trans hFrd3'.sp)).1)
      hx0_d3 hx1_d3 hAccd3' sd3' hAtd3' rfl
  rw [ecgen_pcAt_step] at hAtd3
  have hFrd3 := ecGenFrame_step_call hFrd3' hWd3 hSpd3 hCSd3 hAgd3 (fun _ h => ⟨untagged_of_inRange (ecgen_save_low hPre.spGe224 hPre.spLow) h, ⟨untagged_of_inRange (ecgen_save_low hPre.spGe224 hPre.spLow) h, Or.inl h⟩⟩)
  have hLimbd3 : gprAt sd3 21 = limb := (hCSd3 21 (by omega) (by omega)).trans ((hUbd3 (by decide) (by decide) (by decide)).trans hLimbd2)
  have hShd3 : gprAt sd3 22 = BitVec.ofNat 64 (4 * rem) := (hCSd3 22 (by omega) (by omega)).trans ((hUbd3 (by decide) (by decide) (by decide)).trans hShd2)
  have hx20_d3 : gprAt sd3 20 = kPtr := (hCSd3 20 (by omega) (by omega)).trans ((hUbd3 (by decide) (by decide) (by decide)).trans hx20_d2)
  have hEd3 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (224 + maxD) q) s sd3 :=
    fun q hq => (hAgd3 q ⟨hq.1, ⟨hq.1, Or.inr hq.2⟩⟩).trans ((hAgbd3 q hq.1).trans (hEd2 q hq))
  -- Table select: block13 + bl56
  have hSts : atState s₀ sd3.regs.gpr sd3.regs.SP_EL0 none (el0ReadByte? (seeReset sd3)) sd3 := atState_of_walk hFrd3.walk
  obtain ⟨nbts, sts', rbts, hAtts', hTts⟩ := block13 E good det s₀ base sd3.regs.gpr sd3.regs.SP_EL0 none (el0ReadByte? (seeReset sd3)) hCode ⟨trivial⟩ sd3 hAtd3 hSts
  dsimp only [atSnap, block13_out] at hTts
  have hAgbts : MemAgreeOn (fun q => Untagged q) sd3 sts' := fun q hu => by rw [el0ReadByte_of_atState hTts hu, el0ReadByte_seeReset]
  have hUbts : ∀ {k : Nat} (hk : k < 31), k ≠ 0 → k ≠ 1 → k ≠ 8 → gprAt sts' k = gprAt sd3 k := by
    intro k hk h0 h1 h8; rw [gprAt_of_atState hTts hk, gprAt_eq_getElem hk]; unfold b13_g_56 b13_g_55 b13_g_54
    rw [getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega)]
  have hFrts' := ecGenFrame_step_reg hFrd3 hPre.spGe224 hPre.spLow hTts.1 hTts.2.2.1 (hUbts (by decide) (by decide) (by decide) (by decide)) (fun k hlo hhi => hUbts (by omega) (by omega) (by omega) (by omega)) hAgbts
  have hAccts' := ecgen_gejMemAt_of_memAgree hAccd3 hAgbts (fun _ h => untagged_of_inRange (ecgen_acc_low hPre.spGe224 hPre.spLow) h)
  have hx0_ts : gprAt sts' 0 = s₀.regs.SP_EL0 - 216#64 := by
    rw [gprAt_of_atState hTts (by decide)]; unfold b13_g_56 b13_g_55
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 54) _ _ 0 8, hFrd3.sp, ecgen_sp_add8]
  have hx1_ts : gprAt sts' 1 = (limb >>> ((BitVec.ofNat 64 (4 * rem)).toNat % 64)) &&& 15#64 := by
    rw [gprAt_of_atState hTts (by decide)]; unfold b13_g_56
    rw [getElem_setIfInBounds_eq _ (by decide), ecgen_and15_val]
    unfold b13_g_55 b13_g_54
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide),
        ecgen_lsrv_val 22 21 8 (by decide) (by decide)]
    have hL' : sd3.regs.gpr[(21 : BitVec 5).toNat] = limb := by rw [← gprAt_eq_getElem (by decide)]; exact hLimbd3
    have hS' : sd3.regs.gpr[(22 : BitVec 5).toNat] = BitVec.ofNat 64 (4 * rem) := by rw [← gprAt_eq_getElem (by decide)]; exact hShd3
    rw [hL', hS']
  obtain ⟨ncts, sts, rcts, hAtts, hWts, hPt_ts, hSpts, hCSts, hAgts⟩ :=
    call_table_select good det sites.bl56 hTS s₀ sts' (EcGenPtP s₀.regs.SP_EL0 maxD) hFrts'.walk
      (ecgen_nibble_lt16 limb _) (fun _ h => h.1)
      (fun _ h => ecgen_ptP_notPt hPre.spGe224 hPre.spLow hPre.stackSplit h)
      (fun _ h => by rw [hFrts'.sp]; exact ecgen_ptP_notScr hPre hTsLe h)
      (fun sp hW hLR hsp hLink => (hPre.calleePre sp hW hLR (hsp.trans hFrts'.sp)).2.1
        (fun q hq => (hLink q hq.1).trans ((hAgbts q hq.1).trans ((hEd3 q hq).trans (hEntry q hq)))))
      hx0_ts hx1_ts sts' hAtts' rfl
  rw [ecgen_pcAt_step] at hAtts
  rw [ecgen_nibble_eq limb rem hrem] at hPt_ts
  have hFrts := ecGenFrame_step_call hFrts' hWts hSpts hCSts hAgts (fun _ h => ⟨untagged_of_inRange (ecgen_save_low hPre.spGe224 hPre.spLow) h, Or.inr (Or.inl h)⟩)
  have hAccts := ecgen_gejMemAt_of_memAgree hAccts' hAgts (fun _ h => ⟨untagged_of_inRange (ecgen_acc_low hPre.spGe224 hPre.spLow) h, Or.inl h⟩)
  have hLimbts : gprAt sts 21 = limb := (hCSts 21 (by omega) (by omega)).trans ((hUbts (by decide) (by decide) (by decide) (by decide)).trans hLimbd3)
  have hShts : gprAt sts 22 = BitVec.ofNat 64 (4 * rem) := (hCSts 22 (by omega) (by omega)).trans ((hUbts (by decide) (by decide) (by decide) (by decide)).trans hShd3)
  have hx20_ts : gprAt sts 20 = kPtr := (hCSts 20 (by omega) (by omega)).trans ((hUbts (by decide) (by decide) (by decide) (by decide)).trans hx20_d3)
  have hEts : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (224 + maxD) q) s sts :=
    fun q hq => (hAgts q ⟨hq.1, Or.inr (Or.inr hq.2)⟩).trans ((hAgbts q hq.1).trans (hEd3 q hq))
  -- AddGe: block14 + bl60
  have hSag : atState s₀ sts.regs.gpr sts.regs.SP_EL0 none (el0ReadByte? (seeReset sts)) sts := atState_of_walk hFrts.walk
  obtain ⟨nbag, sag', rbag, hAtag', hTag⟩ := block14 E good det s₀ base sts.regs.gpr sts.regs.SP_EL0 none (el0ReadByte? (seeReset sts)) hCode ⟨trivial⟩ sts hAtts hSag
  dsimp only [atSnap, block14_out] at hTag
  have hAgbag : MemAgreeOn (fun q => Untagged q) sts sag' := fun q hu => by rw [el0ReadByte_of_atState hTag hu, el0ReadByte_seeReset]
  have hUbag : ∀ {k : Nat} (hk : k < 31), k ≠ 0 → k ≠ 1 → k ≠ 2 → gprAt sag' k = gprAt sts k := by
    intro k hk h0 h1 h2; rw [gprAt_of_atState hTag hk, gprAt_eq_getElem hk]; unfold b14_g_60 b14_g_59 b14_g_58
    rw [getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega)]
  have hFrag' := ecGenFrame_step_reg hFrts hPre.spGe224 hPre.spLow hTag.1 hTag.2.2.1 (hUbag (by decide) (by decide) (by decide) (by decide)) (fun k hlo hhi => hUbag (by omega) (by omega) (by omega) (by omega)) hAgbag
  have hAccag' := ecgen_gejMemAt_of_memAgree hAccts hAgbag (fun _ h => untagged_of_inRange (ecgen_acc_low hPre.spGe224 hPre.spLow) h)
  have hPtag'  := ecgen_geMemAt_of_memAgree hPt_ts hAgbag (fun _ h => untagged_of_inRange (ecgen_pt_low hPre.spGe224 hPre.spLow) h)
  have hx0_ag : gprAt sag' 0 = s₀.regs.SP_EL0 - 144#64 := by
    rw [gprAt_of_atState hTag (by decide)]; unfold b14_g_60 b14_g_59 b14_g_58
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 57) _ _ 0 80, hFrts.sp, ecgen_sp_add80]
  have hx1_ag : gprAt sag' 1 = s₀.regs.SP_EL0 - 144#64 := by
    rw [gprAt_of_atState hTag (by decide)]; unfold b14_g_60 b14_g_59
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 58) _ _ 1 80, hFrts.sp, ecgen_sp_add80]
  have hx2_ag : gprAt sag' 2 = s₀.regs.SP_EL0 - 216#64 := by
    rw [gprAt_of_atState hTag (by decide)]; unfold b14_g_60
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 59) _ _ 2 8, hFrts.sp, ecgen_sp_add8]
  have hNibLt : limbNibble limb (15 - rem) < 16 := by rw [← ecgen_nibble_eq limb rem hrem]; exact ecgen_nibble_lt16 limb _
  obtain ⟨ncag, sag, rcag, hAtag, hWag, ⟨acc5, hAcc5, hCA5, hm5⟩, hSpag, hCSag, hAgag⟩ :=
    call_gej_add_ge good det sites.bl60 hAG s₀ sag' acc4 (ctGTableGeVal (limbNibble limb (15 - rem))) hCAd3
      (ctGTableGeVal_canonical _ hNibLt) (EcGenAccP s₀.regs.SP_EL0 maxD) hFrag'.walk
      (ecgen_acc_low hPre.spGe224 hPre.spLow) (ecgen_pt_low hPre.spGe224 hPre.spLow) (fun _ h => h.1)
      (fun _ h => ecgen_accP_notAcc hPre.spGe224 hPre.spLow hPre.stackSplit h)
      (fun _ h => by rw [hFrag'.sp]; exact ecgen_accP_notScr hPre hAgLe h)
      (fun sp hW hLR hsp => (hPre.calleePre sp hW hLR (hsp.trans hFrag'.sp)).2.2)
      hx0_ag hx1_ag hx2_ag hAccag' hPtag' sag' hAtag' rfl
  rw [ecgen_pcAt_step] at hAtag
  have hFrag := ecGenFrame_step_call hFrag' hWag hSpag hCSag hAgag (fun _ h => ⟨untagged_of_inRange (ecgen_save_low hPre.spGe224 hPre.spLow) h, Or.inl h⟩)
  have hAff4 : acc4.toJacPt.toAff = affDouble (affDouble (affDouble (affDouble acc.toJacPt.toAff))) := by
    rw [hmD3, jacDouble_sound, hmD2, jacDouble_sound, hmD1, jacDouble_sound, hmD0, jacDouble_sound]
  rw [hAff4] at hm5
  exact ⟨nbd0 + ncd0 + nbd1 + ncd1 + nbd2 + ncd2 + nbd3 + ncd3 + nbts + ncts + nbag + ncag, sag,
    (((((((((((rbd0.append rcd0).append rbd1).append rcd1).append rbd2).append rcd2).append rbd3).append rcd3).append rbts).append rcts).append rbag).append rcag),
    hAtag, hFrag, ⟨acc5, hAcc5, hCA5, hm5⟩,
    (hCSag 20 (by omega) (by omega)).trans ((hUbag (by decide) (by decide) (by decide) (by decide)).trans hx20_ts),
    (hCSag 21 (by omega) (by omega)).trans ((hUbag (by decide) (by decide) (by decide) (by decide)).trans hLimbts),
    (hCSag 22 (by omega) (by omega)).trans ((hUbag (by decide) (by decide) (by decide) (by decide)).trans hShts),
    fun q hq => (hAgag q ⟨hq.1, Or.inr hq.2⟩).trans ((hAgbag q hq.1).trans (hEts q hq))⟩

private theorem ecgen_limb1_run {E : Env} [FL : FieldLaw Fp] (hc : FpCompat FL)
    {α : Type} (M : AddMonoidLaw α) (embed : α → AffPt Fp) (hzero : embed M.zero = .inf) (hadd : ∀ a b, embed (M.add a b) = affAdd (embed a) (embed b))
    (G : α) (hG : embed G = (ctGTableGeVal 1).toAffPt)
    (good : E.Safe) (det : CodeDet E.code)
    {base rPtr kPtr gejDoublePC tableSelectPC gejAddGePC limb : BitVec 64}
    {dblStack tsStack addGeStack : Nat}
    {dblPre : BitVec 64 → BitVec 64 → State → Prop} {tsPre : BitVec 64 → State → Prop}
    {addGePre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (sites : EcmultGenSites E base gejDoublePC tableSelectPC gejAddGePC)
    (hDbl : GejDoubleCalleeContract E gejDoublePC dblStack dblPre)
    (hTS  : TableSelectCalleeContract E tableSelectPC ctGTableGeVal tsStack tsPre)
    (hAG  : GejAddGeCalleeContract E gejAddGePC addGeStack addGePre)
    (s₀ : State) (accInit : α)
    (hPre : EcmultGenPre E base dblStack tsStack addGeStack dblPre tsPre addGePre rPtr kPtr s₀)
    (rem k : Nat) (hsum : k + rem = 15) :
    ∀ (s : State) (acc : GejVal), GejCanonical acc →
      acc.toJacPt.toAff = embed (ecmultGenInner M (fun i => smul M i G) limb accInit k) →
      MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (224 + ecmultGenCalleeStack dblStack tsStack addGeStack) q) s₀ s →
      EcGenFrame s₀ rPtr s → GejMemAt s (s₀.regs.SP_EL0 - 144#64) acc →
      gprAt s 20 = kPtr → gprAt s 21 = limb → gprAt s 22 = BitVec.ofNat 64 (4 * rem) →
      Contract E (pcAt base 41) (pcAt base 64) (fun s' => s' = s)
        (fun t => EcGenFrame s₀ rPtr t ∧
          (∃ acc' : GejVal, GejMemAt t (s₀.regs.SP_EL0 - 144#64) acc' ∧ GejCanonical acc' ∧
            acc'.toJacPt.toAff = embed (ecmultGenInner M (fun i => smul M i G) limb accInit 16)) ∧
          gprAt t 20 = kPtr ∧ MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (224 + ecmultGenCalleeStack dblStack tsStack addGeStack) q) s t) := by
  induction rem generalizing k with
  | zero =>
    intro s acc hCA hAff hEntry hFr hAcc hx20 hLimb hSh s' hAt heq; subst s'
    obtain ⟨nb, s1, rb, hAt1, hFr1, ⟨acc1, hAcc1, hCA1, hm1⟩, hx20_1, hLimb1, hSh1, hEb⟩ :=
      ecgen_limb1_body hc good det hCode sites hDbl hTS hAG s₀ s 0 (by omega) acc hCA hPre hEntry hFr hAcc hx20 hLimb hSh s hAt rfl
    have hS1 : atState s₀ s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)) s1 := atState_of_walk hFr1.walk
    have hCond : condHolds (⟨524266, 1⟩ : Branch.BCond.Fields).cond (b15_fl_63 base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1))) = false := by
      unfold b15_fl_63
      have hsub : (b15_g_62 base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)))[22] = 0#64 - 4#64 := by
        unfold b15_g_62; rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 61) _ _ 22 22 4 (by decide)]
        have hs' : s1.regs.gpr[(22 : BitVec 5).toNat] = BitVec.ofNat 64 (4 * 0) := by rw [← gprAt_eq_getElem (by decide)]; exact hSh1
        rw [hs', ecgen_sub4_zero]
      exact ecgen_cmn4_ne_false (pcAt base 62) s1.regs.SP_EL0 _ 22#5 (by decide) hsub
    obtain ⟨nf, t, rf, hAtF, hTF⟩ := block15_fall E good det s₀ base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)) hCode ⟨trivial⟩ hPre.brLow63 hCond s1 hAt1 hS1
    dsimp only [atSnap, block15_out] at hTF
    have hAgf : MemAgreeOn (fun q => Untagged q) s1 t := fun q hu => by rw [el0ReadByte_of_atState hTF hu, el0ReadByte_seeReset]
    have hUf : ∀ {i : Nat} (hi : i < 31), i ≠ 22 → gprAt t i = gprAt s1 i := by
      intro i hi hne; rw [gprAt_of_atState hTF hi, gprAt_eq_getElem hi]; unfold b15_g_63 b15_g_62
      rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]
    have hk15 : k = 15 := by omega
    subst hk15
    have hAff1 : acc1.toJacPt.toAff = embed (ecmultGenInner M (fun i => smul M i G) limb accInit 16) := by
      change acc1.toJacPt.toAff = embed (M.add (dbl M (dbl M (dbl M (dbl M (ecmultGenInner M (fun i => smul M i G) limb accInit 15))))) (smul M (limbNibble limb 15) G))
      have hn : limbNibble limb 15 < 16 := by
        have he : 15 - (15 - 15) = 15 := by omega
        have hl := ecgen_nibble_eq limb (15 - 15) (by omega)
        rw [he] at hl
        rw [← hl]
        exact ecgen_nibble_lt16 limb _
      rw [hm1, hAff, hadd, ctGTable_eq_smul hc M embed hzero hadd G hG _ hn]
      simp only [dbl, hadd, affAdd_self_eq_affDouble]
    exact ⟨nb + nf, t, rb.append rf, hAtF,
      ecGenFrame_step_reg hFr1 hPre.spGe224 hPre.spLow hTF.1 hTF.2.2.1 (hUf (by decide) (by decide)) (fun i hlo hhi => hUf (by omega) (by omega)) hAgf,
      ⟨acc1, ecgen_gejMemAt_of_memAgree hAcc1 hAgf (fun _ h => untagged_of_inRange (ecgen_acc_low hPre.spGe224 hPre.spLow) h), hCA1, hAff1⟩,
      (hUf (by decide) (by decide)).trans hx20_1,
      fun q hq => (hAgf q hq.1).trans (hEb q hq)⟩
  | succ r ih =>
    intro s acc hCA hAff hEntry hFr hAcc hx20 hLimb hSh s' hAt heq; subst s'
    obtain ⟨nb, s1, rb, hAt1, hFr1, ⟨acc1, hAcc1, hCA1, hm1⟩, hx20_1, hLimb1, hSh1, hEb⟩ :=
      ecgen_limb1_body hc good det hCode sites hDbl hTS hAG s₀ s (r + 1) (by omega) acc hCA hPre hEntry hFr hAcc hx20 hLimb hSh s hAt rfl
    have hS1 : atState s₀ s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)) s1 := atState_of_walk hFr1.walk
    have hsub : (b15_g_62 base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)))[22] = BitVec.ofNat 64 (4 * r) := by
      unfold b15_g_62; rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 61) _ _ 22 22 4 (by decide)]
      have hs' : s1.regs.gpr[(22 : BitVec 5).toNat] = BitVec.ofNat 64 (4 * (r + 1)) := by rw [← gprAt_eq_getElem (by decide)]; exact hSh1
      rw [hs', ecgen_sub4_step]
    have hCond : condHolds (⟨524266, 1⟩ : Branch.BCond.Fields).cond (b15_fl_63 base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1))) = true := by
      unfold b15_fl_63
      exact ecgen_cmn4_ne_true (pcAt base 62) s1.regs.SP_EL0 _ 22#5 (by decide) r (by omega) hsub
    obtain ⟨nt, s2, rt, hAt2, hTT⟩ := block15_taken E good det s₀ base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)) hCode ⟨trivial⟩ hPre.brLow63 hCond s1 hAt1 hS1
    dsimp only [atSnap, block15_out] at hTT
    have hAgt : MemAgreeOn (fun q => Untagged q) s1 s2 := fun q hu => by rw [el0ReadByte_of_atState hTT hu, el0ReadByte_seeReset]
    have hUt : ∀ {i : Nat} (hi : i < 31), i ≠ 22 → gprAt s2 i = gprAt s1 i := by
      intro i hi hne; rw [gprAt_of_atState hTT hi, gprAt_eq_getElem hi]; unfold b15_g_63 b15_g_62
      rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]
    have hFr2 := ecGenFrame_step_reg hFr1 hPre.spGe224 hPre.spLow hTT.1 hTT.2.2.1 (hUt (by decide) (by decide)) (fun i hlo hhi => hUt (by omega) (by omega)) hAgt
    have hAcc2 := ecgen_gejMemAt_of_memAgree hAcc1 hAgt (fun _ h => untagged_of_inRange (ecgen_acc_low hPre.spGe224 hPre.spLow) h)
    have hSh2 : gprAt s2 22 = BitVec.ofNat 64 (4 * r) := by
      rw [gprAt_of_atState hTT (by decide)]; unfold b15_g_63
      rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]; exact hsub
    have hAff1 : acc1.toJacPt.toAff = embed (ecmultGenInner M (fun i => smul M i G) limb accInit (k + 1)) := by
      change acc1.toJacPt.toAff = embed (M.add (dbl M (dbl M (dbl M (dbl M (ecmultGenInner M (fun i => smul M i G) limb accInit k))))) (smul M (limbNibble limb k) G))
      have hk_eq : 15 - (r + 1) = k := by omega
      have hn : limbNibble limb k < 16 := by
        have he : 15 - (15 - k) = k := by omega
        have hl := ecgen_nibble_eq limb (15 - k) (by omega)
        rw [he] at hl
        rw [← hl]
        exact ecgen_nibble_lt16 limb _
      rw [hm1, hk_eq, hAff, hadd, ctGTable_eq_smul hc M embed hzero hadd G hG _ hn]
      simp only [dbl, hadd, affAdd_self_eq_affDouble]
    obtain ⟨nrec, t, rrec, hAtF, hFrF, hOutF, hx20_F, hErec⟩ :=
      ih (k + 1) (by omega) s2 acc1 hCA1 hAff1
        (fun q hq => (hAgt q hq.1).trans ((hEb q hq).trans (hEntry q hq))) hFr2 hAcc2 ((hUt (by decide) (by decide)).trans hx20_1) ((hUt (by decide) (by decide)).trans hLimb1) hSh2 s2 hAt2 rfl
    exact ⟨nb + nt + nrec, t, (rb.append rt).append rrec, hAtF, hFrF, hOutF, hx20_F, fun q hq => (hErec q hq).trans ((hAgt q hq.1).trans (hEb q hq))⟩


/-! ## Block 16 Summary (`[64 .. 66)`): Load `k.d1` & Set Shift = 60 -/

private theorem ecgen_b16_off : LoadStore.LdrImmU.offset (⟨1, 1, 20, 21⟩) = 8#64 := by decide
private theorem ecgen_b16_db  : IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrImmU.dsz (⟨1, 1, 20, 21⟩)) = 8 := by decide

private theorem ecgen_b16_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr kPtr : BitVec 64} {dblStack tsStack addGeStack : Nat}
    {dblPre : BitVec 64 → BitVec 64 → State → Prop} {tsPre : BitVec 64 → State → Prop}
    {addGePre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (s₀ s : State) (k : Limbs4)
    (hPre : EcmultGenPre E base dblStack tsStack addGeStack dblPre tsPre addGePre rPtr kPtr s₀)
    (hFr : EcGenFrame s₀ rPtr s) (hx20 : gprAt s 20 = kPtr) (hK : FeMemAt s kPtr k) :
    Contract E (pcAt base 64) (pcAt base 66) (fun s' => s' = s)
      (fun t => EcGenFrame s₀ rPtr t ∧
        gprAt t 20 = kPtr ∧ gprAt t 21 = k.d1 ∧
        gprAt t 22 = BitVec.ofNat 64 (4 * 15) ∧
        MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hFr.walk
  have hg20 : g[20] = kPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hx20
  let d : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrImmU.dsz (⟨1, 1, 20, 21⟩)) * 8) :=
    k.d1.cast (by decide)
  have hOk : Block16Ok E s₀ base g sp none V d := by
    refine ⟨?_, ?_⟩
    · rw [baseOf_gpr _ _ 20#5 (by decide), show g[(20#5).toNat] = kPtr from hg20, ecgen_b16_off]
      refine { low := by rw [ecgen_b16_db, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hPre.kLow; omega)]; have := hPre.kLow; omega
               normal := fun j hj => by rw [ecgen_b16_db] at hj; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hPre.kNormal (8 + j) (by omega)
               bytes := fun j hj => by
                 rw [ecgen_b16_db] at hj
                 dsimp only [V]; rw [el0ReadByte_seeReset]
                 have hd : d.extractLsb' (8 * j) 8 = k.d1.extractLsb' (8 * j) 8 := rfl
                 rw [hd]; exact hK.2.1 j hj }
    · rw [baseOf_gpr _ _ 20#5 (by decide), show g[(20#5).toNat] = kPtr from hg20, ecgen_b16_off, ecgen_b16_db]
      exact hPre.kAl 8 (by decide)
  obtain ⟨n, t, r, hAt', hT⟩ := block16 E good det s₀ base g sp none V d hCode hOk s hAt hS
  dsimp only [atSnap, block16_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := fun q hu => by
    rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have hUnt : ∀ {i : Nat} (hi : i < 31), i ≠ 21 → i ≠ 22 → gprAt t i = gprAt s i := by
    intro i hi h1 h2; rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b16_g_66 b16_g_65
    rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]
  refine ⟨n, t, r, hAt',
    ecGenFrame_step_reg hFr hPre.spGe224 hPre.spLow hT.1 hT.2.2.1
      (hUnt (by decide) (by decide) (by decide))
      (fun i hlo hhi => hUnt (by omega) (by omega) (by omega)) hAg,
    ?_, ?_, ?_, hAg⟩
  · exact hUnt (by decide) (by decide) (by decide) |>.trans hx20
  · rw [gprAt_of_atState hT (by decide)]; unfold b16_g_66 b16_g_65
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
    exact loadVal_64_id (d.cast (by decide))
  · rw [gprAt_of_atState hT (by decide)]; unfold b16_g_66
    rw [getElem_setIfInBounds_eq _ (by decide), ecgen_movz_60 22 _]


/-! ## Limb 2 Loop (`[66 .. 89)`): 16 Nibbles -/

private theorem ecgen_limb2_body {E : Env} [FL : FieldLaw Fp] (_hc : FpCompat FL)
    (good : E.Safe) (det : CodeDet E.code)
    {base rPtr kPtr gejDoublePC tableSelectPC gejAddGePC limb : BitVec 64}
    {dblStack tsStack addGeStack : Nat}
    {dblPre : BitVec 64 → BitVec 64 → State → Prop} {tsPre : BitVec 64 → State → Prop}
    {addGePre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (sites : EcmultGenSites E base gejDoublePC tableSelectPC gejAddGePC)
    (hDbl : GejDoubleCalleeContract E gejDoublePC dblStack dblPre)
    (hTS  : TableSelectCalleeContract E tableSelectPC ctGTableGeVal tsStack tsPre)
    (hAG  : GejAddGeCalleeContract E gejAddGePC addGeStack addGePre)
    (s₀ s : State) (rem : Nat) (hrem : rem < 16) (acc : GejVal) (hCA : GejCanonical acc)
    (hPre : EcmultGenPre E base dblStack tsStack addGeStack dblPre tsPre addGePre rPtr kPtr s₀)
    (hEntry : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (224 + ecmultGenCalleeStack dblStack tsStack addGeStack) q) s₀ s)
    (hFr : EcGenFrame s₀ rPtr s) (hAcc : GejMemAt s (s₀.regs.SP_EL0 - 144#64) acc)
    (hx20 : gprAt s 20 = kPtr) (hLimb : gprAt s 21 = limb) (hSh : gprAt s 22 = BitVec.ofNat 64 (4 * rem)) :
    Contract E (pcAt base 66) (pcAt base 86) (fun s' => s' = s)
      (fun t => EcGenFrame s₀ rPtr t ∧
        (∃ acc' : GejVal, GejMemAt t (s₀.regs.SP_EL0 - 144#64) acc' ∧ GejCanonical acc' ∧
          acc'.toJacPt.toAff = affAdd (affDouble (affDouble (affDouble (affDouble acc.toJacPt.toAff))))
            (ctGTableGeVal (limbNibble limb (15 - rem))).toAffPt) ∧
        gprAt t 20 = kPtr ∧ gprAt t 21 = limb ∧ gprAt t 22 = BitVec.ofNat 64 (4 * rem) ∧
        MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (224 + ecmultGenCalleeStack dblStack tsStack addGeStack) q) s t) := by
  intro s' hAt heq; subst s'
  let maxD := ecmultGenCalleeStack dblStack tsStack addGeStack
  have hDblLe : dblStack ≤ maxD := Nat.le_max_left _ _
  have hTsLe  : tsStack ≤ maxD := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hAgLe  : addGeStack ≤ maxD := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  -- Double 1: block17 + bl68
  have hSd0 : atState s₀ s.regs.gpr s.regs.SP_EL0 none (el0ReadByte? (seeReset s)) s := atState_of_walk hFr.walk
  obtain ⟨nbd0, sd0', rbd0, hAtd0', hTd0⟩ := block17 E good det s₀ base s.regs.gpr s.regs.SP_EL0 none (el0ReadByte? (seeReset s)) hCode ⟨trivial⟩ s hAt hSd0
  dsimp only [atSnap, block17_out] at hTd0
  have hAgbd0 : MemAgreeOn (fun q => Untagged q) s sd0' := fun q hu => by rw [el0ReadByte_of_atState hTd0 hu, el0ReadByte_seeReset]
  have hUbd0 : ∀ {k : Nat} (hk : k < 31), k ≠ 0 → k ≠ 1 → gprAt sd0' k = gprAt s k := by
    intro k hk h0 h1; rw [gprAt_of_atState hTd0 hk, gprAt_eq_getElem hk]; unfold b17_g_68 b17_g_67
    rw [getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega)]
  have hFrd0' := ecGenFrame_step_reg hFr hPre.spGe224 hPre.spLow hTd0.1 hTd0.2.2.1 (hUbd0 (by decide) (by decide) (by decide)) (fun k hlo hhi => hUbd0 (by omega) (by omega) (by omega)) hAgbd0
  have hAccd0' := ecgen_gejMemAt_of_memAgree hAcc hAgbd0 (fun _ h => untagged_of_inRange (ecgen_acc_low hPre.spGe224 hPre.spLow) h)
  have hx0_d0 : gprAt sd0' 0 = s₀.regs.SP_EL0 - 144#64 := by
    rw [gprAt_of_atState hTd0 (by decide)]; unfold b17_g_68 b17_g_67
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 66) _ _ 0 80, hFr.sp, ecgen_sp_add80]
  have hx1_d0 : gprAt sd0' 1 = s₀.regs.SP_EL0 - 144#64 := by
    rw [gprAt_of_atState hTd0 (by decide)]; unfold b17_g_68
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 67) _ _ 1 80, hFr.sp, ecgen_sp_add80]
  obtain ⟨ncd0, sd0, rcd0, hAtd0, hWd0, ⟨acc1, hAccd0, hCAd0, hmD0⟩, hSpd0, hCSd0, hAgd0⟩ :=
    call_gej_double good det sites.bl68 hDbl s₀ sd0' (s₀.regs.SP_EL0 - 144#64) (s₀.regs.SP_EL0 - 144#64) acc hCA
      (EcGenAccP s₀.regs.SP_EL0 maxD) hFrd0'.walk (ecgen_acc_low hPre.spGe224 hPre.spLow) (ecgen_acc_low hPre.spGe224 hPre.spLow)
      (fun _ h => ecgen_accP_notAcc hPre.spGe224 hPre.spLow hPre.stackSplit h)
      (fun _ h => by rw [hFrd0'.sp]; exact ecgen_accP_notScr hPre hDblLe h)
      (fun sp hW hLR hsp => (hPre.calleePre sp hW hLR (hsp.trans hFrd0'.sp)).1)
      hx0_d0 hx1_d0 hAccd0' sd0' hAtd0' rfl
  rw [ecgen_pcAt_step] at hAtd0
  have hFrd0 := ecGenFrame_step_call hFrd0' hWd0 hSpd0 hCSd0 hAgd0 (fun _ h => ⟨untagged_of_inRange (ecgen_save_low hPre.spGe224 hPre.spLow) h, ⟨untagged_of_inRange (ecgen_save_low hPre.spGe224 hPre.spLow) h, Or.inl h⟩⟩)
  have hLimbd0 : gprAt sd0 21 = limb := (hCSd0 21 (by omega) (by omega)).trans ((hUbd0 (by decide) (by decide) (by decide)).trans hLimb)
  have hShd0 : gprAt sd0 22 = BitVec.ofNat 64 (4 * rem) := (hCSd0 22 (by omega) (by omega)).trans ((hUbd0 (by decide) (by decide) (by decide)).trans hSh)
  have hx20_d0 : gprAt sd0 20 = kPtr := (hCSd0 20 (by omega) (by omega)).trans ((hUbd0 (by decide) (by decide) (by decide)).trans hx20)
  have hEd0 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (224 + maxD) q) s sd0 :=
    fun q hq => (hAgd0 q ⟨hq.1, ⟨hq.1, Or.inr hq.2⟩⟩).trans ((hAgbd0 q hq.1))
  -- Double 2: block18 + bl71
  have hSd1 : atState s₀ sd0.regs.gpr sd0.regs.SP_EL0 none (el0ReadByte? (seeReset sd0)) sd0 := atState_of_walk hFrd0.walk
  obtain ⟨nbd1, sd1', rbd1, hAtd1', hTd1⟩ := block18 E good det s₀ base sd0.regs.gpr sd0.regs.SP_EL0 none (el0ReadByte? (seeReset sd0)) hCode ⟨trivial⟩ sd0 hAtd0 hSd1
  dsimp only [atSnap, block18_out] at hTd1
  have hAgbd1 : MemAgreeOn (fun q => Untagged q) sd0 sd1' := fun q hu => by rw [el0ReadByte_of_atState hTd1 hu, el0ReadByte_seeReset]
  have hUbd1 : ∀ {k : Nat} (hk : k < 31), k ≠ 0 → k ≠ 1 → gprAt sd1' k = gprAt sd0 k := by
    intro k hk h0 h1; rw [gprAt_of_atState hTd1 hk, gprAt_eq_getElem hk]; unfold b18_g_71 b18_g_70
    rw [getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega)]
  have hFrd1' := ecGenFrame_step_reg hFrd0 hPre.spGe224 hPre.spLow hTd1.1 hTd1.2.2.1 (hUbd1 (by decide) (by decide) (by decide)) (fun k hlo hhi => hUbd1 (by omega) (by omega) (by omega)) hAgbd1
  have hAccd1' := ecgen_gejMemAt_of_memAgree hAccd0 hAgbd1 (fun _ h => untagged_of_inRange (ecgen_acc_low hPre.spGe224 hPre.spLow) h)
  have hx0_d1 : gprAt sd1' 0 = s₀.regs.SP_EL0 - 144#64 := by
    rw [gprAt_of_atState hTd1 (by decide)]; unfold b18_g_71 b18_g_70
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 69) _ _ 0 80, hFrd0.sp, ecgen_sp_add80]
  have hx1_d1 : gprAt sd1' 1 = s₀.regs.SP_EL0 - 144#64 := by
    rw [gprAt_of_atState hTd1 (by decide)]; unfold b18_g_71
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 70) _ _ 1 80, hFrd0.sp, ecgen_sp_add80]
  obtain ⟨ncd1, sd1, rcd1, hAtd1, hWd1, ⟨acc2, hAccd1, hCAd1, hmD1⟩, hSpd1, hCSd1, hAgd1⟩ :=
    call_gej_double good det sites.bl71 hDbl s₀ sd1' (s₀.regs.SP_EL0 - 144#64) (s₀.regs.SP_EL0 - 144#64) acc1 hCAd0
      (EcGenAccP s₀.regs.SP_EL0 maxD) hFrd1'.walk (ecgen_acc_low hPre.spGe224 hPre.spLow) (ecgen_acc_low hPre.spGe224 hPre.spLow)
      (fun _ h => ecgen_accP_notAcc hPre.spGe224 hPre.spLow hPre.stackSplit h)
      (fun _ h => by rw [hFrd1'.sp]; exact ecgen_accP_notScr hPre hDblLe h)
      (fun sp hW hLR hsp => (hPre.calleePre sp hW hLR (hsp.trans hFrd1'.sp)).1)
      hx0_d1 hx1_d1 hAccd1' sd1' hAtd1' rfl
  rw [ecgen_pcAt_step] at hAtd1
  have hFrd1 := ecGenFrame_step_call hFrd1' hWd1 hSpd1 hCSd1 hAgd1 (fun _ h => ⟨untagged_of_inRange (ecgen_save_low hPre.spGe224 hPre.spLow) h, ⟨untagged_of_inRange (ecgen_save_low hPre.spGe224 hPre.spLow) h, Or.inl h⟩⟩)
  have hLimbd1 : gprAt sd1 21 = limb := (hCSd1 21 (by omega) (by omega)).trans ((hUbd1 (by decide) (by decide) (by decide)).trans hLimbd0)
  have hShd1 : gprAt sd1 22 = BitVec.ofNat 64 (4 * rem) := (hCSd1 22 (by omega) (by omega)).trans ((hUbd1 (by decide) (by decide) (by decide)).trans hShd0)
  have hx20_d1 : gprAt sd1 20 = kPtr := (hCSd1 20 (by omega) (by omega)).trans ((hUbd1 (by decide) (by decide) (by decide)).trans hx20_d0)
  have hEd1 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (224 + maxD) q) s sd1 :=
    fun q hq => (hAgd1 q ⟨hq.1, ⟨hq.1, Or.inr hq.2⟩⟩).trans ((hAgbd1 q hq.1).trans (hEd0 q hq))
  -- Double 3: block19 + bl74
  have hSd2 : atState s₀ sd1.regs.gpr sd1.regs.SP_EL0 none (el0ReadByte? (seeReset sd1)) sd1 := atState_of_walk hFrd1.walk
  obtain ⟨nbd2, sd2', rbd2, hAtd2', hTd2⟩ := block19 E good det s₀ base sd1.regs.gpr sd1.regs.SP_EL0 none (el0ReadByte? (seeReset sd1)) hCode ⟨trivial⟩ sd1 hAtd1 hSd2
  dsimp only [atSnap, block19_out] at hTd2
  have hAgbd2 : MemAgreeOn (fun q => Untagged q) sd1 sd2' := fun q hu => by rw [el0ReadByte_of_atState hTd2 hu, el0ReadByte_seeReset]
  have hUbd2 : ∀ {k : Nat} (hk : k < 31), k ≠ 0 → k ≠ 1 → gprAt sd2' k = gprAt sd1 k := by
    intro k hk h0 h1; rw [gprAt_of_atState hTd2 hk, gprAt_eq_getElem hk]; unfold b19_g_74 b19_g_73
    rw [getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega)]
  have hFrd2' := ecGenFrame_step_reg hFrd1 hPre.spGe224 hPre.spLow hTd2.1 hTd2.2.2.1 (hUbd2 (by decide) (by decide) (by decide)) (fun k hlo hhi => hUbd2 (by omega) (by omega) (by omega)) hAgbd2
  have hAccd2' := ecgen_gejMemAt_of_memAgree hAccd1 hAgbd2 (fun _ h => untagged_of_inRange (ecgen_acc_low hPre.spGe224 hPre.spLow) h)
  have hx0_d2 : gprAt sd2' 0 = s₀.regs.SP_EL0 - 144#64 := by
    rw [gprAt_of_atState hTd2 (by decide)]; unfold b19_g_74 b19_g_73
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 72) _ _ 0 80, hFrd1.sp, ecgen_sp_add80]
  have hx1_d2 : gprAt sd2' 1 = s₀.regs.SP_EL0 - 144#64 := by
    rw [gprAt_of_atState hTd2 (by decide)]; unfold b19_g_74
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 73) _ _ 1 80, hFrd1.sp, ecgen_sp_add80]
  obtain ⟨ncd2, sd2, rcd2, hAtd2, hWd2, ⟨acc3, hAccd2, hCAd2, hmD2⟩, hSpd2, hCSd2, hAgd2⟩ :=
    call_gej_double good det sites.bl74 hDbl s₀ sd2' (s₀.regs.SP_EL0 - 144#64) (s₀.regs.SP_EL0 - 144#64) acc2 hCAd1
      (EcGenAccP s₀.regs.SP_EL0 maxD) hFrd2'.walk (ecgen_acc_low hPre.spGe224 hPre.spLow) (ecgen_acc_low hPre.spGe224 hPre.spLow)
      (fun _ h => ecgen_accP_notAcc hPre.spGe224 hPre.spLow hPre.stackSplit h)
      (fun _ h => by rw [hFrd2'.sp]; exact ecgen_accP_notScr hPre hDblLe h)
      (fun sp hW hLR hsp => (hPre.calleePre sp hW hLR (hsp.trans hFrd2'.sp)).1)
      hx0_d2 hx1_d2 hAccd2' sd2' hAtd2' rfl
  rw [ecgen_pcAt_step] at hAtd2
  have hFrd2 := ecGenFrame_step_call hFrd2' hWd2 hSpd2 hCSd2 hAgd2 (fun _ h => ⟨untagged_of_inRange (ecgen_save_low hPre.spGe224 hPre.spLow) h, ⟨untagged_of_inRange (ecgen_save_low hPre.spGe224 hPre.spLow) h, Or.inl h⟩⟩)
  have hLimbd2 : gprAt sd2 21 = limb := (hCSd2 21 (by omega) (by omega)).trans ((hUbd2 (by decide) (by decide) (by decide)).trans hLimbd1)
  have hShd2 : gprAt sd2 22 = BitVec.ofNat 64 (4 * rem) := (hCSd2 22 (by omega) (by omega)).trans ((hUbd2 (by decide) (by decide) (by decide)).trans hShd1)
  have hx20_d2 : gprAt sd2 20 = kPtr := (hCSd2 20 (by omega) (by omega)).trans ((hUbd2 (by decide) (by decide) (by decide)).trans hx20_d1)
  have hEd2 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (224 + maxD) q) s sd2 :=
    fun q hq => (hAgd2 q ⟨hq.1, ⟨hq.1, Or.inr hq.2⟩⟩).trans ((hAgbd2 q hq.1).trans (hEd1 q hq))
  -- Double 4: block20 + bl77
  have hSd3 : atState s₀ sd2.regs.gpr sd2.regs.SP_EL0 none (el0ReadByte? (seeReset sd2)) sd2 := atState_of_walk hFrd2.walk
  obtain ⟨nbd3, sd3', rbd3, hAtd3', hTd3⟩ := block20 E good det s₀ base sd2.regs.gpr sd2.regs.SP_EL0 none (el0ReadByte? (seeReset sd2)) hCode ⟨trivial⟩ sd2 hAtd2 hSd3
  dsimp only [atSnap, block20_out] at hTd3
  have hAgbd3 : MemAgreeOn (fun q => Untagged q) sd2 sd3' := fun q hu => by rw [el0ReadByte_of_atState hTd3 hu, el0ReadByte_seeReset]
  have hUbd3 : ∀ {k : Nat} (hk : k < 31), k ≠ 0 → k ≠ 1 → gprAt sd3' k = gprAt sd2 k := by
    intro k hk h0 h1; rw [gprAt_of_atState hTd3 hk, gprAt_eq_getElem hk]; unfold b20_g_77 b20_g_76
    rw [getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega)]
  have hFrd3' := ecGenFrame_step_reg hFrd2 hPre.spGe224 hPre.spLow hTd3.1 hTd3.2.2.1 (hUbd3 (by decide) (by decide) (by decide)) (fun k hlo hhi => hUbd3 (by omega) (by omega) (by omega)) hAgbd3
  have hAccd3' := ecgen_gejMemAt_of_memAgree hAccd2 hAgbd3 (fun _ h => untagged_of_inRange (ecgen_acc_low hPre.spGe224 hPre.spLow) h)
  have hx0_d3 : gprAt sd3' 0 = s₀.regs.SP_EL0 - 144#64 := by
    rw [gprAt_of_atState hTd3 (by decide)]; unfold b20_g_77 b20_g_76
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 75) _ _ 0 80, hFrd2.sp, ecgen_sp_add80]
  have hx1_d3 : gprAt sd3' 1 = s₀.regs.SP_EL0 - 144#64 := by
    rw [gprAt_of_atState hTd3 (by decide)]; unfold b20_g_77
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 76) _ _ 1 80, hFrd2.sp, ecgen_sp_add80]
  obtain ⟨ncd3, sd3, rcd3, hAtd3, hWd3, ⟨acc4, hAccd3, hCAd3, hmD3⟩, hSpd3, hCSd3, hAgd3⟩ :=
    call_gej_double good det sites.bl77 hDbl s₀ sd3' (s₀.regs.SP_EL0 - 144#64) (s₀.regs.SP_EL0 - 144#64) acc3 hCAd2
      (EcGenAccP s₀.regs.SP_EL0 maxD) hFrd3'.walk (ecgen_acc_low hPre.spGe224 hPre.spLow) (ecgen_acc_low hPre.spGe224 hPre.spLow)
      (fun _ h => ecgen_accP_notAcc hPre.spGe224 hPre.spLow hPre.stackSplit h)
      (fun _ h => by rw [hFrd3'.sp]; exact ecgen_accP_notScr hPre hDblLe h)
      (fun sp hW hLR hsp => (hPre.calleePre sp hW hLR (hsp.trans hFrd3'.sp)).1)
      hx0_d3 hx1_d3 hAccd3' sd3' hAtd3' rfl
  rw [ecgen_pcAt_step] at hAtd3
  have hFrd3 := ecGenFrame_step_call hFrd3' hWd3 hSpd3 hCSd3 hAgd3 (fun _ h => ⟨untagged_of_inRange (ecgen_save_low hPre.spGe224 hPre.spLow) h, ⟨untagged_of_inRange (ecgen_save_low hPre.spGe224 hPre.spLow) h, Or.inl h⟩⟩)
  have hLimbd3 : gprAt sd3 21 = limb := (hCSd3 21 (by omega) (by omega)).trans ((hUbd3 (by decide) (by decide) (by decide)).trans hLimbd2)
  have hShd3 : gprAt sd3 22 = BitVec.ofNat 64 (4 * rem) := (hCSd3 22 (by omega) (by omega)).trans ((hUbd3 (by decide) (by decide) (by decide)).trans hShd2)
  have hx20_d3 : gprAt sd3 20 = kPtr := (hCSd3 20 (by omega) (by omega)).trans ((hUbd3 (by decide) (by decide) (by decide)).trans hx20_d2)
  have hEd3 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (224 + maxD) q) s sd3 :=
    fun q hq => (hAgd3 q ⟨hq.1, ⟨hq.1, Or.inr hq.2⟩⟩).trans ((hAgbd3 q hq.1).trans (hEd2 q hq))
  -- Table select: block21 + bl81
  have hSts : atState s₀ sd3.regs.gpr sd3.regs.SP_EL0 none (el0ReadByte? (seeReset sd3)) sd3 := atState_of_walk hFrd3.walk
  obtain ⟨nbts, sts', rbts, hAtts', hTts⟩ := block21 E good det s₀ base sd3.regs.gpr sd3.regs.SP_EL0 none (el0ReadByte? (seeReset sd3)) hCode ⟨trivial⟩ sd3 hAtd3 hSts
  dsimp only [atSnap, block21_out] at hTts
  have hAgbts : MemAgreeOn (fun q => Untagged q) sd3 sts' := fun q hu => by rw [el0ReadByte_of_atState hTts hu, el0ReadByte_seeReset]
  have hUbts : ∀ {k : Nat} (hk : k < 31), k ≠ 0 → k ≠ 1 → k ≠ 8 → gprAt sts' k = gprAt sd3 k := by
    intro k hk h0 h1 h8; rw [gprAt_of_atState hTts hk, gprAt_eq_getElem hk]; unfold b21_g_81 b21_g_80 b21_g_79
    rw [getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega)]
  have hFrts' := ecGenFrame_step_reg hFrd3 hPre.spGe224 hPre.spLow hTts.1 hTts.2.2.1 (hUbts (by decide) (by decide) (by decide) (by decide)) (fun k hlo hhi => hUbts (by omega) (by omega) (by omega) (by omega)) hAgbts
  have hAccts' := ecgen_gejMemAt_of_memAgree hAccd3 hAgbts (fun _ h => untagged_of_inRange (ecgen_acc_low hPre.spGe224 hPre.spLow) h)
  have hx0_ts : gprAt sts' 0 = s₀.regs.SP_EL0 - 216#64 := by
    rw [gprAt_of_atState hTts (by decide)]; unfold b21_g_81 b21_g_80
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 79) _ _ 0 8, hFrd3.sp, ecgen_sp_add8]
  have hx1_ts : gprAt sts' 1 = (limb >>> ((BitVec.ofNat 64 (4 * rem)).toNat % 64)) &&& 15#64 := by
    rw [gprAt_of_atState hTts (by decide)]; unfold b21_g_81
    rw [getElem_setIfInBounds_eq _ (by decide), ecgen_and15_val]
    unfold b21_g_80 b21_g_79
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide),
        ecgen_lsrv_val 22 21 8 (by decide) (by decide)]
    have hL' : sd3.regs.gpr[(21 : BitVec 5).toNat] = limb := by rw [← gprAt_eq_getElem (by decide)]; exact hLimbd3
    have hS' : sd3.regs.gpr[(22 : BitVec 5).toNat] = BitVec.ofNat 64 (4 * rem) := by rw [← gprAt_eq_getElem (by decide)]; exact hShd3
    rw [hL', hS']
  obtain ⟨ncts, sts, rcts, hAtts, hWts, hPt_ts, hSpts, hCSts, hAgts⟩ :=
    call_table_select good det sites.bl81 hTS s₀ sts' (EcGenPtP s₀.regs.SP_EL0 maxD) hFrts'.walk
      (ecgen_nibble_lt16 limb _) (fun _ h => h.1)
      (fun _ h => ecgen_ptP_notPt hPre.spGe224 hPre.spLow hPre.stackSplit h)
      (fun _ h => by rw [hFrts'.sp]; exact ecgen_ptP_notScr hPre hTsLe h)
      (fun sp hW hLR hsp hLink => (hPre.calleePre sp hW hLR (hsp.trans hFrts'.sp)).2.1
        (fun q hq => (hLink q hq.1).trans ((hAgbts q hq.1).trans ((hEd3 q hq).trans (hEntry q hq)))))
      hx0_ts hx1_ts sts' hAtts' rfl
  rw [ecgen_pcAt_step] at hAtts
  rw [ecgen_nibble_eq limb rem hrem] at hPt_ts
  have hFrts := ecGenFrame_step_call hFrts' hWts hSpts hCSts hAgts (fun _ h => ⟨untagged_of_inRange (ecgen_save_low hPre.spGe224 hPre.spLow) h, Or.inr (Or.inl h)⟩)
  have hAccts := ecgen_gejMemAt_of_memAgree hAccts' hAgts (fun _ h => ⟨untagged_of_inRange (ecgen_acc_low hPre.spGe224 hPre.spLow) h, Or.inl h⟩)
  have hLimbts : gprAt sts 21 = limb := (hCSts 21 (by omega) (by omega)).trans ((hUbts (by decide) (by decide) (by decide) (by decide)).trans hLimbd3)
  have hShts : gprAt sts 22 = BitVec.ofNat 64 (4 * rem) := (hCSts 22 (by omega) (by omega)).trans ((hUbts (by decide) (by decide) (by decide) (by decide)).trans hShd3)
  have hx20_ts : gprAt sts 20 = kPtr := (hCSts 20 (by omega) (by omega)).trans ((hUbts (by decide) (by decide) (by decide) (by decide)).trans hx20_d3)
  have hEts : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (224 + maxD) q) s sts :=
    fun q hq => (hAgts q ⟨hq.1, Or.inr (Or.inr hq.2)⟩).trans ((hAgbts q hq.1).trans (hEd3 q hq))
  -- AddGe: block22 + bl85
  have hSag : atState s₀ sts.regs.gpr sts.regs.SP_EL0 none (el0ReadByte? (seeReset sts)) sts := atState_of_walk hFrts.walk
  obtain ⟨nbag, sag', rbag, hAtag', hTag⟩ := block22 E good det s₀ base sts.regs.gpr sts.regs.SP_EL0 none (el0ReadByte? (seeReset sts)) hCode ⟨trivial⟩ sts hAtts hSag
  dsimp only [atSnap, block22_out] at hTag
  have hAgbag : MemAgreeOn (fun q => Untagged q) sts sag' := fun q hu => by rw [el0ReadByte_of_atState hTag hu, el0ReadByte_seeReset]
  have hUbag : ∀ {k : Nat} (hk : k < 31), k ≠ 0 → k ≠ 1 → k ≠ 2 → gprAt sag' k = gprAt sts k := by
    intro k hk h0 h1 h2; rw [gprAt_of_atState hTag hk, gprAt_eq_getElem hk]; unfold b22_g_85 b22_g_84 b22_g_83
    rw [getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega)]
  have hFrag' := ecGenFrame_step_reg hFrts hPre.spGe224 hPre.spLow hTag.1 hTag.2.2.1 (hUbag (by decide) (by decide) (by decide) (by decide)) (fun k hlo hhi => hUbag (by omega) (by omega) (by omega) (by omega)) hAgbag
  have hAccag' := ecgen_gejMemAt_of_memAgree hAccts hAgbag (fun _ h => untagged_of_inRange (ecgen_acc_low hPre.spGe224 hPre.spLow) h)
  have hPtag'  := ecgen_geMemAt_of_memAgree hPt_ts hAgbag (fun _ h => untagged_of_inRange (ecgen_pt_low hPre.spGe224 hPre.spLow) h)
  have hx0_ag : gprAt sag' 0 = s₀.regs.SP_EL0 - 144#64 := by
    rw [gprAt_of_atState hTag (by decide)]; unfold b22_g_85 b22_g_84 b22_g_83
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 82) _ _ 0 80, hFrts.sp, ecgen_sp_add80]
  have hx1_ag : gprAt sag' 1 = s₀.regs.SP_EL0 - 144#64 := by
    rw [gprAt_of_atState hTag (by decide)]; unfold b22_g_85 b22_g_84
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 83) _ _ 1 80, hFrts.sp, ecgen_sp_add80]
  have hx2_ag : gprAt sag' 2 = s₀.regs.SP_EL0 - 216#64 := by
    rw [gprAt_of_atState hTag (by decide)]; unfold b22_g_85
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 84) _ _ 2 8, hFrts.sp, ecgen_sp_add8]
  have hNibLt : limbNibble limb (15 - rem) < 16 := by rw [← ecgen_nibble_eq limb rem hrem]; exact ecgen_nibble_lt16 limb _
  obtain ⟨ncag, sag, rcag, hAtag, hWag, ⟨acc5, hAcc5, hCA5, hm5⟩, hSpag, hCSag, hAgag⟩ :=
    call_gej_add_ge good det sites.bl85 hAG s₀ sag' acc4 (ctGTableGeVal (limbNibble limb (15 - rem))) hCAd3
      (ctGTableGeVal_canonical _ hNibLt) (EcGenAccP s₀.regs.SP_EL0 maxD) hFrag'.walk
      (ecgen_acc_low hPre.spGe224 hPre.spLow) (ecgen_pt_low hPre.spGe224 hPre.spLow) (fun _ h => h.1)
      (fun _ h => ecgen_accP_notAcc hPre.spGe224 hPre.spLow hPre.stackSplit h)
      (fun _ h => by rw [hFrag'.sp]; exact ecgen_accP_notScr hPre hAgLe h)
      (fun sp hW hLR hsp => (hPre.calleePre sp hW hLR (hsp.trans hFrag'.sp)).2.2)
      hx0_ag hx1_ag hx2_ag hAccag' hPtag' sag' hAtag' rfl
  rw [ecgen_pcAt_step] at hAtag
  have hFrag := ecGenFrame_step_call hFrag' hWag hSpag hCSag hAgag (fun _ h => ⟨untagged_of_inRange (ecgen_save_low hPre.spGe224 hPre.spLow) h, Or.inl h⟩)
  have hAff4 : acc4.toJacPt.toAff = affDouble (affDouble (affDouble (affDouble acc.toJacPt.toAff))) := by
    rw [hmD3, jacDouble_sound, hmD2, jacDouble_sound, hmD1, jacDouble_sound, hmD0, jacDouble_sound]
  rw [hAff4] at hm5
  exact ⟨nbd0 + ncd0 + nbd1 + ncd1 + nbd2 + ncd2 + nbd3 + ncd3 + nbts + ncts + nbag + ncag, sag,
    (((((((((((rbd0.append rcd0).append rbd1).append rcd1).append rbd2).append rcd2).append rbd3).append rcd3).append rbts).append rcts).append rbag).append rcag),
    hAtag, hFrag, ⟨acc5, hAcc5, hCA5, hm5⟩,
    (hCSag 20 (by omega) (by omega)).trans ((hUbag (by decide) (by decide) (by decide) (by decide)).trans hx20_ts),
    (hCSag 21 (by omega) (by omega)).trans ((hUbag (by decide) (by decide) (by decide) (by decide)).trans hLimbts),
    (hCSag 22 (by omega) (by omega)).trans ((hUbag (by decide) (by decide) (by decide) (by decide)).trans hShts),
    fun q hq => (hAgag q ⟨hq.1, Or.inr hq.2⟩).trans ((hAgbag q hq.1).trans (hEts q hq))⟩

private theorem ecgen_limb2_run {E : Env} [FL : FieldLaw Fp] (hc : FpCompat FL)
    {α : Type} (M : AddMonoidLaw α) (embed : α → AffPt Fp) (hzero : embed M.zero = .inf) (hadd : ∀ a b, embed (M.add a b) = affAdd (embed a) (embed b))
    (G : α) (hG : embed G = (ctGTableGeVal 1).toAffPt)
    (good : E.Safe) (det : CodeDet E.code)
    {base rPtr kPtr gejDoublePC tableSelectPC gejAddGePC limb : BitVec 64}
    {dblStack tsStack addGeStack : Nat}
    {dblPre : BitVec 64 → BitVec 64 → State → Prop} {tsPre : BitVec 64 → State → Prop}
    {addGePre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (sites : EcmultGenSites E base gejDoublePC tableSelectPC gejAddGePC)
    (hDbl : GejDoubleCalleeContract E gejDoublePC dblStack dblPre)
    (hTS  : TableSelectCalleeContract E tableSelectPC ctGTableGeVal tsStack tsPre)
    (hAG  : GejAddGeCalleeContract E gejAddGePC addGeStack addGePre)
    (s₀ : State) (accInit : α)
    (hPre : EcmultGenPre E base dblStack tsStack addGeStack dblPre tsPre addGePre rPtr kPtr s₀)
    (rem k : Nat) (hsum : k + rem = 15) :
    ∀ (s : State) (acc : GejVal), GejCanonical acc →
      acc.toJacPt.toAff = embed (ecmultGenInner M (fun i => smul M i G) limb accInit k) →
      MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (224 + ecmultGenCalleeStack dblStack tsStack addGeStack) q) s₀ s →
      EcGenFrame s₀ rPtr s → GejMemAt s (s₀.regs.SP_EL0 - 144#64) acc →
      gprAt s 20 = kPtr → gprAt s 21 = limb → gprAt s 22 = BitVec.ofNat 64 (4 * rem) →
      Contract E (pcAt base 66) (pcAt base 89) (fun s' => s' = s)
        (fun t => EcGenFrame s₀ rPtr t ∧
          (∃ acc' : GejVal, GejMemAt t (s₀.regs.SP_EL0 - 144#64) acc' ∧ GejCanonical acc' ∧
            acc'.toJacPt.toAff = embed (ecmultGenInner M (fun i => smul M i G) limb accInit 16)) ∧
          gprAt t 20 = kPtr ∧ MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (224 + ecmultGenCalleeStack dblStack tsStack addGeStack) q) s t) := by
  induction rem generalizing k with
  | zero =>
    intro s acc hCA hAff hEntry hFr hAcc hx20 hLimb hSh s' hAt heq; subst s'
    obtain ⟨nb, s1, rb, hAt1, hFr1, ⟨acc1, hAcc1, hCA1, hm1⟩, hx20_1, hLimb1, hSh1, hEb⟩ :=
      ecgen_limb2_body hc good det hCode sites hDbl hTS hAG s₀ s 0 (by omega) acc hCA hPre hEntry hFr hAcc hx20 hLimb hSh s hAt rfl
    have hS1 : atState s₀ s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)) s1 := atState_of_walk hFr1.walk
    have hCond : condHolds (⟨524266, 1⟩ : Branch.BCond.Fields).cond (b23_fl_88 base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1))) = false := by
      unfold b23_fl_88
      have hsub : (b23_g_87 base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)))[22] = 0#64 - 4#64 := by
        unfold b23_g_87; rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 86) _ _ 22 22 4 (by decide)]
        have hs' : s1.regs.gpr[(22 : BitVec 5).toNat] = BitVec.ofNat 64 (4 * 0) := by rw [← gprAt_eq_getElem (by decide)]; exact hSh1
        rw [hs', ecgen_sub4_zero]
      exact ecgen_cmn4_ne_false (pcAt base 87) s1.regs.SP_EL0 _ 22#5 (by decide) hsub
    obtain ⟨nf, t, rf, hAtF, hTF⟩ := block23_fall E good det s₀ base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)) hCode ⟨trivial⟩ hPre.brLow88 hCond s1 hAt1 hS1
    dsimp only [atSnap, block23_out] at hTF
    have hAgf : MemAgreeOn (fun q => Untagged q) s1 t := fun q hu => by rw [el0ReadByte_of_atState hTF hu, el0ReadByte_seeReset]
    have hUf : ∀ {i : Nat} (hi : i < 31), i ≠ 22 → gprAt t i = gprAt s1 i := by
      intro i hi hne; rw [gprAt_of_atState hTF hi, gprAt_eq_getElem hi]; unfold b23_g_88 b23_g_87
      rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]
    have hk15 : k = 15 := by omega
    subst hk15
    have hAff1 : acc1.toJacPt.toAff = embed (ecmultGenInner M (fun i => smul M i G) limb accInit 16) := by
      change acc1.toJacPt.toAff = embed (M.add (dbl M (dbl M (dbl M (dbl M (ecmultGenInner M (fun i => smul M i G) limb accInit 15))))) (smul M (limbNibble limb 15) G))
      have hn : limbNibble limb 15 < 16 := by
        have he : 15 - (15 - 15) = 15 := by omega
        have hl := ecgen_nibble_eq limb (15 - 15) (by omega)
        rw [he] at hl
        rw [← hl]
        exact ecgen_nibble_lt16 limb _
      rw [hm1, hAff, hadd, ctGTable_eq_smul hc M embed hzero hadd G hG _ hn]
      simp only [dbl, hadd, affAdd_self_eq_affDouble]
    exact ⟨nb + nf, t, rb.append rf, hAtF,
      ecGenFrame_step_reg hFr1 hPre.spGe224 hPre.spLow hTF.1 hTF.2.2.1 (hUf (by decide) (by decide)) (fun i hlo hhi => hUf (by omega) (by omega)) hAgf,
      ⟨acc1, ecgen_gejMemAt_of_memAgree hAcc1 hAgf (fun _ h => untagged_of_inRange (ecgen_acc_low hPre.spGe224 hPre.spLow) h), hCA1, hAff1⟩,
      (hUf (by decide) (by decide)).trans hx20_1,
      fun q hq => (hAgf q hq.1).trans (hEb q hq)⟩
  | succ r ih =>
    intro s acc hCA hAff hEntry hFr hAcc hx20 hLimb hSh s' hAt heq; subst s'
    obtain ⟨nb, s1, rb, hAt1, hFr1, ⟨acc1, hAcc1, hCA1, hm1⟩, hx20_1, hLimb1, hSh1, hEb⟩ :=
      ecgen_limb2_body hc good det hCode sites hDbl hTS hAG s₀ s (r + 1) (by omega) acc hCA hPre hEntry hFr hAcc hx20 hLimb hSh s hAt rfl
    have hS1 : atState s₀ s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)) s1 := atState_of_walk hFr1.walk
    have hsub : (b23_g_87 base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)))[22] = BitVec.ofNat 64 (4 * r) := by
      unfold b23_g_87; rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 86) _ _ 22 22 4 (by decide)]
      have hs' : s1.regs.gpr[(22 : BitVec 5).toNat] = BitVec.ofNat 64 (4 * (r + 1)) := by rw [← gprAt_eq_getElem (by decide)]; exact hSh1
      rw [hs', ecgen_sub4_step]
    have hCond : condHolds (⟨524266, 1⟩ : Branch.BCond.Fields).cond (b23_fl_88 base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1))) = true := by
      unfold b23_fl_88
      exact ecgen_cmn4_ne_true (pcAt base 87) s1.regs.SP_EL0 _ 22#5 (by decide) r (by omega) hsub
    obtain ⟨nt, s2, rt, hAt2, hTT⟩ := block23_taken E good det s₀ base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)) hCode ⟨trivial⟩ hPre.brLow88 hCond s1 hAt1 hS1
    dsimp only [atSnap, block23_out] at hTT
    have hAgt : MemAgreeOn (fun q => Untagged q) s1 s2 := fun q hu => by rw [el0ReadByte_of_atState hTT hu, el0ReadByte_seeReset]
    have hUt : ∀ {i : Nat} (hi : i < 31), i ≠ 22 → gprAt s2 i = gprAt s1 i := by
      intro i hi hne; rw [gprAt_of_atState hTT hi, gprAt_eq_getElem hi]; unfold b23_g_88 b23_g_87
      rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]
    have hFr2 := ecGenFrame_step_reg hFr1 hPre.spGe224 hPre.spLow hTT.1 hTT.2.2.1 (hUt (by decide) (by decide)) (fun i hlo hhi => hUt (by omega) (by omega)) hAgt
    have hAcc2 := ecgen_gejMemAt_of_memAgree hAcc1 hAgt (fun _ h => untagged_of_inRange (ecgen_acc_low hPre.spGe224 hPre.spLow) h)
    have hSh2 : gprAt s2 22 = BitVec.ofNat 64 (4 * r) := by
      rw [gprAt_of_atState hTT (by decide)]; unfold b23_g_88
      rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]; exact hsub
    have hAff1 : acc1.toJacPt.toAff = embed (ecmultGenInner M (fun i => smul M i G) limb accInit (k + 1)) := by
      change acc1.toJacPt.toAff = embed (M.add (dbl M (dbl M (dbl M (dbl M (ecmultGenInner M (fun i => smul M i G) limb accInit k))))) (smul M (limbNibble limb k) G))
      have hk_eq : 15 - (r + 1) = k := by omega
      have hn : limbNibble limb k < 16 := by
        have he : 15 - (15 - k) = k := by omega
        have hl := ecgen_nibble_eq limb (15 - k) (by omega)
        rw [he] at hl
        rw [← hl]
        exact ecgen_nibble_lt16 limb _
      rw [hm1, hk_eq, hAff, hadd, ctGTable_eq_smul hc M embed hzero hadd G hG _ hn]
      simp only [dbl, hadd, affAdd_self_eq_affDouble]
    obtain ⟨nrec, t, rrec, hAtF, hFrF, hOutF, hx20_F, hErec⟩ :=
      ih (k + 1) (by omega) s2 acc1 hCA1 hAff1
        (fun q hq => (hAgt q hq.1).trans ((hEb q hq).trans (hEntry q hq))) hFr2 hAcc2 ((hUt (by decide) (by decide)).trans hx20_1) ((hUt (by decide) (by decide)).trans hLimb1) hSh2 s2 hAt2 rfl
    exact ⟨nb + nt + nrec, t, (rb.append rt).append rrec, hAtF, hFrF, hOutF, hx20_F, fun q hq => (hErec q hq).trans ((hAgt q hq.1).trans (hEb q hq))⟩


/-! ## Block 24 Summary (`[89 .. 91)`): Load `k.d0` & Set Shift = 60 -/

private theorem ecgen_b24_off : LoadStore.LdrImmU.offset (⟨1, 0, 20, 20⟩) = 0#64 := by decide
private theorem ecgen_b24_db  : IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrImmU.dsz (⟨1, 0, 20, 20⟩)) = 8 := by decide

private theorem ecgen_b24_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr kPtr : BitVec 64} {dblStack tsStack addGeStack : Nat}
    {dblPre : BitVec 64 → BitVec 64 → State → Prop} {tsPre : BitVec 64 → State → Prop}
    {addGePre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (s₀ s : State) (k : Limbs4)
    (hPre : EcmultGenPre E base dblStack tsStack addGeStack dblPre tsPre addGePre rPtr kPtr s₀)
    (hFr : EcGenFrame s₀ rPtr s) (hx20 : gprAt s 20 = kPtr) (hK : FeMemAt s kPtr k) :
    Contract E (pcAt base 89) (pcAt base 91) (fun s' => s' = s)
      (fun t => EcGenFrame s₀ rPtr t ∧
        gprAt t 20 = k.d0 ∧
        gprAt t 21 = BitVec.ofNat 64 (4 * 15) ∧
        MemAgreeOn (fun q => Untagged q) s t) := by
  intro s' hAt heq; subst s'
  let g := s.regs.gpr; let sp := s.regs.SP_EL0; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g sp none V s := atState_of_walk hFr.walk
  have hg20 : g[20] = kPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hx20
  let d : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrImmU.dsz (⟨1, 0, 20, 20⟩)) * 8) :=
    k.d0.cast (by decide)
  have hOk : Block24Ok E s₀ base g sp none V d := by
    refine ⟨?_, ?_⟩
    · rw [baseOf_gpr _ _ 20#5 (by decide), show g[(20#5).toNat] = kPtr from hg20, ecgen_b24_off]
      refine { low := by rw [ecgen_b24_db, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hPre.kLow; omega)]; have := hPre.kLow; omega
               normal := fun j hj => by rw [ecgen_b24_db] at hj; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hPre.kNormal (0 + j) (by omega)
               bytes := fun j hj => by
                 rw [ecgen_b24_db] at hj
                 dsimp only [V]; rw [el0ReadByte_seeReset]
                 have hd : d.extractLsb' (8 * j) 8 = k.d0.extractLsb' (8 * j) 8 := rfl
                 rw [hd]; rw [BitVec.add_zero]; exact hK.1 j hj }
    · rw [baseOf_gpr _ _ 20#5 (by decide), show g[(20#5).toNat] = kPtr from hg20, ecgen_b24_off, ecgen_b24_db]
      exact hPre.kAl 0 (by decide)
  obtain ⟨n, t, r, hAt', hT⟩ := block24 E good det s₀ base g sp none V d hCode hOk s hAt hS
  dsimp only [atSnap, block24_out] at hT
  have hAg : MemAgreeOn (fun q => Untagged q) s t := fun q hu => by
    rw [el0ReadByte_of_atState hT hu]; dsimp only [V]; rw [el0ReadByte_seeReset]
  have hUnt : ∀ {i : Nat} (hi : i < 31), i ≠ 20 → i ≠ 21 → gprAt t i = gprAt s i := by
    intro i hi h1 h2; rw [gprAt_of_atState hT hi, gprAt_eq_getElem hi]
    unfold b24_g_91 b24_g_90
    rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]
  refine ⟨n, t, r, hAt',
    ecGenFrame_step_reg hFr hPre.spGe224 hPre.spLow hT.1 hT.2.2.1
      (hUnt (by decide) (by decide) (by decide))
      (fun i hlo hhi => hUnt (by omega) (by omega) (by omega)) hAg,
    ?_, ?_, hAg⟩
  · rw [gprAt_of_atState hT (by decide)]; unfold b24_g_91 b24_g_90
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
    exact loadVal_64_id (d.cast (by decide))
  · rw [gprAt_of_atState hT (by decide)]; unfold b24_g_91
    rw [getElem_setIfInBounds_eq _ (by decide), ecgen_movz_60 21 _]


/-! ## Limb 3 Loop (`[91 .. 114)`): 16 Nibbles -/

private theorem ecgen_limb3_body {E : Env} [FL : FieldLaw Fp] (_hc : FpCompat FL)
    (good : E.Safe) (det : CodeDet E.code)
    {base rPtr kPtr gejDoublePC tableSelectPC gejAddGePC limb : BitVec 64}
    {dblStack tsStack addGeStack : Nat}
    {dblPre : BitVec 64 → BitVec 64 → State → Prop} {tsPre : BitVec 64 → State → Prop}
    {addGePre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (sites : EcmultGenSites E base gejDoublePC tableSelectPC gejAddGePC)
    (hDbl : GejDoubleCalleeContract E gejDoublePC dblStack dblPre)
    (hTS  : TableSelectCalleeContract E tableSelectPC ctGTableGeVal tsStack tsPre)
    (hAG  : GejAddGeCalleeContract E gejAddGePC addGeStack addGePre)
    (s₀ s : State) (rem : Nat) (hrem : rem < 16) (acc : GejVal) (hCA : GejCanonical acc)
    (hPre : EcmultGenPre E base dblStack tsStack addGeStack dblPre tsPre addGePre rPtr kPtr s₀)
    (hEntry : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (224 + ecmultGenCalleeStack dblStack tsStack addGeStack) q) s₀ s)
    (hFr : EcGenFrame s₀ rPtr s) (hAcc : GejMemAt s (s₀.regs.SP_EL0 - 144#64) acc)
    (hLimb : gprAt s 20 = limb) (hSh : gprAt s 21 = BitVec.ofNat 64 (4 * rem)) :
    Contract E (pcAt base 91) (pcAt base 111) (fun s' => s' = s)
      (fun t => EcGenFrame s₀ rPtr t ∧
        (∃ acc' : GejVal, GejMemAt t (s₀.regs.SP_EL0 - 144#64) acc' ∧ GejCanonical acc' ∧
          acc'.toJacPt.toAff = affAdd (affDouble (affDouble (affDouble (affDouble acc.toJacPt.toAff))))
            (ctGTableGeVal (limbNibble limb (15 - rem))).toAffPt) ∧
        gprAt t 20 = limb ∧ gprAt t 21 = BitVec.ofNat 64 (4 * rem) ∧
        MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (224 + ecmultGenCalleeStack dblStack tsStack addGeStack) q) s t) := by
  intro s' hAt heq; subst s'
  let maxD := ecmultGenCalleeStack dblStack tsStack addGeStack
  have hDblLe : dblStack ≤ maxD := Nat.le_max_left _ _
  have hTsLe  : tsStack ≤ maxD := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hAgLe  : addGeStack ≤ maxD := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  -- Double 1: block25 + bl93
  have hSd0 : atState s₀ s.regs.gpr s.regs.SP_EL0 none (el0ReadByte? (seeReset s)) s := atState_of_walk hFr.walk
  obtain ⟨nbd0, sd0', rbd0, hAtd0', hTd0⟩ := block25 E good det s₀ base s.regs.gpr s.regs.SP_EL0 none (el0ReadByte? (seeReset s)) hCode ⟨trivial⟩ s hAt hSd0
  dsimp only [atSnap, block25_out] at hTd0
  have hAgbd0 : MemAgreeOn (fun q => Untagged q) s sd0' := fun q hu => by rw [el0ReadByte_of_atState hTd0 hu, el0ReadByte_seeReset]
  have hUbd0 : ∀ {k : Nat} (hk : k < 31), k ≠ 0 → k ≠ 1 → gprAt sd0' k = gprAt s k := by
    intro k hk h0 h1; rw [gprAt_of_atState hTd0 hk, gprAt_eq_getElem hk]; unfold b25_g_93 b25_g_92
    rw [getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega)]
  have hFrd0' := ecGenFrame_step_reg hFr hPre.spGe224 hPre.spLow hTd0.1 hTd0.2.2.1 (hUbd0 (by decide) (by decide) (by decide)) (fun k hlo hhi => hUbd0 (by omega) (by omega) (by omega)) hAgbd0
  have hAccd0' := ecgen_gejMemAt_of_memAgree hAcc hAgbd0 (fun _ h => untagged_of_inRange (ecgen_acc_low hPre.spGe224 hPre.spLow) h)
  have hx0_d0 : gprAt sd0' 0 = s₀.regs.SP_EL0 - 144#64 := by
    rw [gprAt_of_atState hTd0 (by decide)]; unfold b25_g_93 b25_g_92
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 91) _ _ 0 80, hFr.sp, ecgen_sp_add80]
  have hx1_d0 : gprAt sd0' 1 = s₀.regs.SP_EL0 - 144#64 := by
    rw [gprAt_of_atState hTd0 (by decide)]; unfold b25_g_93
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 92) _ _ 1 80, hFr.sp, ecgen_sp_add80]
  obtain ⟨ncd0, sd0, rcd0, hAtd0, hWd0, ⟨acc1, hAccd0, hCAd0, hmD0⟩, hSpd0, hCSd0, hAgd0⟩ :=
    call_gej_double good det sites.bl93 hDbl s₀ sd0' (s₀.regs.SP_EL0 - 144#64) (s₀.regs.SP_EL0 - 144#64) acc hCA
      (EcGenAccP s₀.regs.SP_EL0 maxD) hFrd0'.walk (ecgen_acc_low hPre.spGe224 hPre.spLow) (ecgen_acc_low hPre.spGe224 hPre.spLow)
      (fun _ h => ecgen_accP_notAcc hPre.spGe224 hPre.spLow hPre.stackSplit h)
      (fun _ h => by rw [hFrd0'.sp]; exact ecgen_accP_notScr hPre hDblLe h)
      (fun sp hW hLR hsp => (hPre.calleePre sp hW hLR (hsp.trans hFrd0'.sp)).1)
      hx0_d0 hx1_d0 hAccd0' sd0' hAtd0' rfl
  rw [ecgen_pcAt_step] at hAtd0
  have hFrd0 := ecGenFrame_step_call hFrd0' hWd0 hSpd0 hCSd0 hAgd0 (fun _ h => ⟨untagged_of_inRange (ecgen_save_low hPre.spGe224 hPre.spLow) h, ⟨untagged_of_inRange (ecgen_save_low hPre.spGe224 hPre.spLow) h, Or.inl h⟩⟩)
  have hLimbd0 : gprAt sd0 20 = limb := (hCSd0 20 (by omega) (by omega)).trans ((hUbd0 (by decide) (by decide) (by decide)).trans hLimb)
  have hShd0 : gprAt sd0 21 = BitVec.ofNat 64 (4 * rem) := (hCSd0 21 (by omega) (by omega)).trans ((hUbd0 (by decide) (by decide) (by decide)).trans hSh)

  have hEd0 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (224 + maxD) q) s sd0 :=
    fun q hq => (hAgd0 q ⟨hq.1, ⟨hq.1, Or.inr hq.2⟩⟩).trans ((hAgbd0 q hq.1))
  -- Double 2: block26 + bl96
  have hSd1 : atState s₀ sd0.regs.gpr sd0.regs.SP_EL0 none (el0ReadByte? (seeReset sd0)) sd0 := atState_of_walk hFrd0.walk
  obtain ⟨nbd1, sd1', rbd1, hAtd1', hTd1⟩ := block26 E good det s₀ base sd0.regs.gpr sd0.regs.SP_EL0 none (el0ReadByte? (seeReset sd0)) hCode ⟨trivial⟩ sd0 hAtd0 hSd1
  dsimp only [atSnap, block26_out] at hTd1
  have hAgbd1 : MemAgreeOn (fun q => Untagged q) sd0 sd1' := fun q hu => by rw [el0ReadByte_of_atState hTd1 hu, el0ReadByte_seeReset]
  have hUbd1 : ∀ {k : Nat} (hk : k < 31), k ≠ 0 → k ≠ 1 → gprAt sd1' k = gprAt sd0 k := by
    intro k hk h0 h1; rw [gprAt_of_atState hTd1 hk, gprAt_eq_getElem hk]; unfold b26_g_96 b26_g_95
    rw [getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega)]
  have hFrd1' := ecGenFrame_step_reg hFrd0 hPre.spGe224 hPre.spLow hTd1.1 hTd1.2.2.1 (hUbd1 (by decide) (by decide) (by decide)) (fun k hlo hhi => hUbd1 (by omega) (by omega) (by omega)) hAgbd1
  have hAccd1' := ecgen_gejMemAt_of_memAgree hAccd0 hAgbd1 (fun _ h => untagged_of_inRange (ecgen_acc_low hPre.spGe224 hPre.spLow) h)
  have hx0_d1 : gprAt sd1' 0 = s₀.regs.SP_EL0 - 144#64 := by
    rw [gprAt_of_atState hTd1 (by decide)]; unfold b26_g_96 b26_g_95
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 94) _ _ 0 80, hFrd0.sp, ecgen_sp_add80]
  have hx1_d1 : gprAt sd1' 1 = s₀.regs.SP_EL0 - 144#64 := by
    rw [gprAt_of_atState hTd1 (by decide)]; unfold b26_g_96
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 95) _ _ 1 80, hFrd0.sp, ecgen_sp_add80]
  obtain ⟨ncd1, sd1, rcd1, hAtd1, hWd1, ⟨acc2, hAccd1, hCAd1, hmD1⟩, hSpd1, hCSd1, hAgd1⟩ :=
    call_gej_double good det sites.bl96 hDbl s₀ sd1' (s₀.regs.SP_EL0 - 144#64) (s₀.regs.SP_EL0 - 144#64) acc1 hCAd0
      (EcGenAccP s₀.regs.SP_EL0 maxD) hFrd1'.walk (ecgen_acc_low hPre.spGe224 hPre.spLow) (ecgen_acc_low hPre.spGe224 hPre.spLow)
      (fun _ h => ecgen_accP_notAcc hPre.spGe224 hPre.spLow hPre.stackSplit h)
      (fun _ h => by rw [hFrd1'.sp]; exact ecgen_accP_notScr hPre hDblLe h)
      (fun sp hW hLR hsp => (hPre.calleePre sp hW hLR (hsp.trans hFrd1'.sp)).1)
      hx0_d1 hx1_d1 hAccd1' sd1' hAtd1' rfl
  rw [ecgen_pcAt_step] at hAtd1
  have hFrd1 := ecGenFrame_step_call hFrd1' hWd1 hSpd1 hCSd1 hAgd1 (fun _ h => ⟨untagged_of_inRange (ecgen_save_low hPre.spGe224 hPre.spLow) h, ⟨untagged_of_inRange (ecgen_save_low hPre.spGe224 hPre.spLow) h, Or.inl h⟩⟩)
  have hLimbd1 : gprAt sd1 20 = limb := (hCSd1 20 (by omega) (by omega)).trans ((hUbd1 (by decide) (by decide) (by decide)).trans hLimbd0)
  have hShd1 : gprAt sd1 21 = BitVec.ofNat 64 (4 * rem) := (hCSd1 21 (by omega) (by omega)).trans ((hUbd1 (by decide) (by decide) (by decide)).trans hShd0)

  have hEd1 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (224 + maxD) q) s sd1 :=
    fun q hq => (hAgd1 q ⟨hq.1, ⟨hq.1, Or.inr hq.2⟩⟩).trans ((hAgbd1 q hq.1).trans (hEd0 q hq))
  -- Double 3: block27 + bl99
  have hSd2 : atState s₀ sd1.regs.gpr sd1.regs.SP_EL0 none (el0ReadByte? (seeReset sd1)) sd1 := atState_of_walk hFrd1.walk
  obtain ⟨nbd2, sd2', rbd2, hAtd2', hTd2⟩ := block27 E good det s₀ base sd1.regs.gpr sd1.regs.SP_EL0 none (el0ReadByte? (seeReset sd1)) hCode ⟨trivial⟩ sd1 hAtd1 hSd2
  dsimp only [atSnap, block27_out] at hTd2
  have hAgbd2 : MemAgreeOn (fun q => Untagged q) sd1 sd2' := fun q hu => by rw [el0ReadByte_of_atState hTd2 hu, el0ReadByte_seeReset]
  have hUbd2 : ∀ {k : Nat} (hk : k < 31), k ≠ 0 → k ≠ 1 → gprAt sd2' k = gprAt sd1 k := by
    intro k hk h0 h1; rw [gprAt_of_atState hTd2 hk, gprAt_eq_getElem hk]; unfold b27_g_99 b27_g_98
    rw [getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega)]
  have hFrd2' := ecGenFrame_step_reg hFrd1 hPre.spGe224 hPre.spLow hTd2.1 hTd2.2.2.1 (hUbd2 (by decide) (by decide) (by decide)) (fun k hlo hhi => hUbd2 (by omega) (by omega) (by omega)) hAgbd2
  have hAccd2' := ecgen_gejMemAt_of_memAgree hAccd1 hAgbd2 (fun _ h => untagged_of_inRange (ecgen_acc_low hPre.spGe224 hPre.spLow) h)
  have hx0_d2 : gprAt sd2' 0 = s₀.regs.SP_EL0 - 144#64 := by
    rw [gprAt_of_atState hTd2 (by decide)]; unfold b27_g_99 b27_g_98
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 97) _ _ 0 80, hFrd1.sp, ecgen_sp_add80]
  have hx1_d2 : gprAt sd2' 1 = s₀.regs.SP_EL0 - 144#64 := by
    rw [gprAt_of_atState hTd2 (by decide)]; unfold b27_g_99
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 98) _ _ 1 80, hFrd1.sp, ecgen_sp_add80]
  obtain ⟨ncd2, sd2, rcd2, hAtd2, hWd2, ⟨acc3, hAccd2, hCAd2, hmD2⟩, hSpd2, hCSd2, hAgd2⟩ :=
    call_gej_double good det sites.bl99 hDbl s₀ sd2' (s₀.regs.SP_EL0 - 144#64) (s₀.regs.SP_EL0 - 144#64) acc2 hCAd1
      (EcGenAccP s₀.regs.SP_EL0 maxD) hFrd2'.walk (ecgen_acc_low hPre.spGe224 hPre.spLow) (ecgen_acc_low hPre.spGe224 hPre.spLow)
      (fun _ h => ecgen_accP_notAcc hPre.spGe224 hPre.spLow hPre.stackSplit h)
      (fun _ h => by rw [hFrd2'.sp]; exact ecgen_accP_notScr hPre hDblLe h)
      (fun sp hW hLR hsp => (hPre.calleePre sp hW hLR (hsp.trans hFrd2'.sp)).1)
      hx0_d2 hx1_d2 hAccd2' sd2' hAtd2' rfl
  rw [ecgen_pcAt_step] at hAtd2
  have hFrd2 := ecGenFrame_step_call hFrd2' hWd2 hSpd2 hCSd2 hAgd2 (fun _ h => ⟨untagged_of_inRange (ecgen_save_low hPre.spGe224 hPre.spLow) h, ⟨untagged_of_inRange (ecgen_save_low hPre.spGe224 hPre.spLow) h, Or.inl h⟩⟩)
  have hLimbd2 : gprAt sd2 20 = limb := (hCSd2 20 (by omega) (by omega)).trans ((hUbd2 (by decide) (by decide) (by decide)).trans hLimbd1)
  have hShd2 : gprAt sd2 21 = BitVec.ofNat 64 (4 * rem) := (hCSd2 21 (by omega) (by omega)).trans ((hUbd2 (by decide) (by decide) (by decide)).trans hShd1)

  have hEd2 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (224 + maxD) q) s sd2 :=
    fun q hq => (hAgd2 q ⟨hq.1, ⟨hq.1, Or.inr hq.2⟩⟩).trans ((hAgbd2 q hq.1).trans (hEd1 q hq))
  -- Double 4: block28 + bl102
  have hSd3 : atState s₀ sd2.regs.gpr sd2.regs.SP_EL0 none (el0ReadByte? (seeReset sd2)) sd2 := atState_of_walk hFrd2.walk
  obtain ⟨nbd3, sd3', rbd3, hAtd3', hTd3⟩ := block28 E good det s₀ base sd2.regs.gpr sd2.regs.SP_EL0 none (el0ReadByte? (seeReset sd2)) hCode ⟨trivial⟩ sd2 hAtd2 hSd3
  dsimp only [atSnap, block28_out] at hTd3
  have hAgbd3 : MemAgreeOn (fun q => Untagged q) sd2 sd3' := fun q hu => by rw [el0ReadByte_of_atState hTd3 hu, el0ReadByte_seeReset]
  have hUbd3 : ∀ {k : Nat} (hk : k < 31), k ≠ 0 → k ≠ 1 → gprAt sd3' k = gprAt sd2 k := by
    intro k hk h0 h1; rw [gprAt_of_atState hTd3 hk, gprAt_eq_getElem hk]; unfold b28_g_102 b28_g_101
    rw [getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega)]
  have hFrd3' := ecGenFrame_step_reg hFrd2 hPre.spGe224 hPre.spLow hTd3.1 hTd3.2.2.1 (hUbd3 (by decide) (by decide) (by decide)) (fun k hlo hhi => hUbd3 (by omega) (by omega) (by omega)) hAgbd3
  have hAccd3' := ecgen_gejMemAt_of_memAgree hAccd2 hAgbd3 (fun _ h => untagged_of_inRange (ecgen_acc_low hPre.spGe224 hPre.spLow) h)
  have hx0_d3 : gprAt sd3' 0 = s₀.regs.SP_EL0 - 144#64 := by
    rw [gprAt_of_atState hTd3 (by decide)]; unfold b28_g_102 b28_g_101
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 100) _ _ 0 80, hFrd2.sp, ecgen_sp_add80]
  have hx1_d3 : gprAt sd3' 1 = s₀.regs.SP_EL0 - 144#64 := by
    rw [gprAt_of_atState hTd3 (by decide)]; unfold b28_g_102
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 101) _ _ 1 80, hFrd2.sp, ecgen_sp_add80]
  obtain ⟨ncd3, sd3, rcd3, hAtd3, hWd3, ⟨acc4, hAccd3, hCAd3, hmD3⟩, hSpd3, hCSd3, hAgd3⟩ :=
    call_gej_double good det sites.bl102 hDbl s₀ sd3' (s₀.regs.SP_EL0 - 144#64) (s₀.regs.SP_EL0 - 144#64) acc3 hCAd2
      (EcGenAccP s₀.regs.SP_EL0 maxD) hFrd3'.walk (ecgen_acc_low hPre.spGe224 hPre.spLow) (ecgen_acc_low hPre.spGe224 hPre.spLow)
      (fun _ h => ecgen_accP_notAcc hPre.spGe224 hPre.spLow hPre.stackSplit h)
      (fun _ h => by rw [hFrd3'.sp]; exact ecgen_accP_notScr hPre hDblLe h)
      (fun sp hW hLR hsp => (hPre.calleePre sp hW hLR (hsp.trans hFrd3'.sp)).1)
      hx0_d3 hx1_d3 hAccd3' sd3' hAtd3' rfl
  rw [ecgen_pcAt_step] at hAtd3
  have hFrd3 := ecGenFrame_step_call hFrd3' hWd3 hSpd3 hCSd3 hAgd3 (fun _ h => ⟨untagged_of_inRange (ecgen_save_low hPre.spGe224 hPre.spLow) h, ⟨untagged_of_inRange (ecgen_save_low hPre.spGe224 hPre.spLow) h, Or.inl h⟩⟩)
  have hLimbd3 : gprAt sd3 20 = limb := (hCSd3 20 (by omega) (by omega)).trans ((hUbd3 (by decide) (by decide) (by decide)).trans hLimbd2)
  have hShd3 : gprAt sd3 21 = BitVec.ofNat 64 (4 * rem) := (hCSd3 21 (by omega) (by omega)).trans ((hUbd3 (by decide) (by decide) (by decide)).trans hShd2)

  have hEd3 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (224 + maxD) q) s sd3 :=
    fun q hq => (hAgd3 q ⟨hq.1, ⟨hq.1, Or.inr hq.2⟩⟩).trans ((hAgbd3 q hq.1).trans (hEd2 q hq))
  -- Table select: block29 + bl106
  have hSts : atState s₀ sd3.regs.gpr sd3.regs.SP_EL0 none (el0ReadByte? (seeReset sd3)) sd3 := atState_of_walk hFrd3.walk
  obtain ⟨nbts, sts', rbts, hAtts', hTts⟩ := block29 E good det s₀ base sd3.regs.gpr sd3.regs.SP_EL0 none (el0ReadByte? (seeReset sd3)) hCode ⟨trivial⟩ sd3 hAtd3 hSts
  dsimp only [atSnap, block29_out] at hTts
  have hAgbts : MemAgreeOn (fun q => Untagged q) sd3 sts' := fun q hu => by rw [el0ReadByte_of_atState hTts hu, el0ReadByte_seeReset]
  have hUbts : ∀ {k : Nat} (hk : k < 31), k ≠ 0 → k ≠ 1 → k ≠ 8 → gprAt sts' k = gprAt sd3 k := by
    intro k hk h0 h1 h8; rw [gprAt_of_atState hTts hk, gprAt_eq_getElem hk]; unfold b29_g_106 b29_g_105 b29_g_104
    rw [getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega)]
  have hFrts' := ecGenFrame_step_reg hFrd3 hPre.spGe224 hPre.spLow hTts.1 hTts.2.2.1 (hUbts (by decide) (by decide) (by decide) (by decide)) (fun k hlo hhi => hUbts (by omega) (by omega) (by omega) (by omega)) hAgbts
  have hAccts' := ecgen_gejMemAt_of_memAgree hAccd3 hAgbts (fun _ h => untagged_of_inRange (ecgen_acc_low hPre.spGe224 hPre.spLow) h)
  have hx0_ts : gprAt sts' 0 = s₀.regs.SP_EL0 - 216#64 := by
    rw [gprAt_of_atState hTts (by decide)]; unfold b29_g_106 b29_g_105
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 104) _ _ 0 8, hFrd3.sp, ecgen_sp_add8]
  have hx1_ts : gprAt sts' 1 = (limb >>> ((BitVec.ofNat 64 (4 * rem)).toNat % 64)) &&& 15#64 := by
    rw [gprAt_of_atState hTts (by decide)]; unfold b29_g_106
    rw [getElem_setIfInBounds_eq _ (by decide), ecgen_and15_val]
    unfold b29_g_105 b29_g_104
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide),
        ecgen_lsrv_val 21 20 8 (by decide) (by decide)]
    have hL' : sd3.regs.gpr[(20 : BitVec 5).toNat] = limb := by rw [← gprAt_eq_getElem (by decide)]; exact hLimbd3
    have hS' : sd3.regs.gpr[(21 : BitVec 5).toNat] = BitVec.ofNat 64 (4 * rem) := by rw [← gprAt_eq_getElem (by decide)]; exact hShd3
    rw [hL', hS']
  obtain ⟨ncts, sts, rcts, hAtts, hWts, hPt_ts, hSpts, hCSts, hAgts⟩ :=
    call_table_select good det sites.bl106 hTS s₀ sts' (EcGenPtP s₀.regs.SP_EL0 maxD) hFrts'.walk
      (ecgen_nibble_lt16 limb _) (fun _ h => h.1)
      (fun _ h => ecgen_ptP_notPt hPre.spGe224 hPre.spLow hPre.stackSplit h)
      (fun _ h => by rw [hFrts'.sp]; exact ecgen_ptP_notScr hPre hTsLe h)
      (fun sp hW hLR hsp hLink => (hPre.calleePre sp hW hLR (hsp.trans hFrts'.sp)).2.1
        (fun q hq => (hLink q hq.1).trans ((hAgbts q hq.1).trans ((hEd3 q hq).trans (hEntry q hq)))))
      hx0_ts hx1_ts sts' hAtts' rfl
  rw [ecgen_pcAt_step] at hAtts
  rw [ecgen_nibble_eq limb rem hrem] at hPt_ts
  have hFrts := ecGenFrame_step_call hFrts' hWts hSpts hCSts hAgts (fun _ h => ⟨untagged_of_inRange (ecgen_save_low hPre.spGe224 hPre.spLow) h, Or.inr (Or.inl h)⟩)
  have hAccts := ecgen_gejMemAt_of_memAgree hAccts' hAgts (fun _ h => ⟨untagged_of_inRange (ecgen_acc_low hPre.spGe224 hPre.spLow) h, Or.inl h⟩)
  have hLimbts : gprAt sts 20 = limb := (hCSts 20 (by omega) (by omega)).trans ((hUbts (by decide) (by decide) (by decide) (by decide)).trans hLimbd3)
  have hShts : gprAt sts 21 = BitVec.ofNat 64 (4 * rem) := (hCSts 21 (by omega) (by omega)).trans ((hUbts (by decide) (by decide) (by decide) (by decide)).trans hShd3)

  have hEts : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (224 + maxD) q) s sts :=
    fun q hq => (hAgts q ⟨hq.1, Or.inr (Or.inr hq.2)⟩).trans ((hAgbts q hq.1).trans (hEd3 q hq))
  -- AddGe: block30 + bl110
  have hSag : atState s₀ sts.regs.gpr sts.regs.SP_EL0 none (el0ReadByte? (seeReset sts)) sts := atState_of_walk hFrts.walk
  obtain ⟨nbag, sag', rbag, hAtag', hTag⟩ := block30 E good det s₀ base sts.regs.gpr sts.regs.SP_EL0 none (el0ReadByte? (seeReset sts)) hCode ⟨trivial⟩ sts hAtts hSag
  dsimp only [atSnap, block30_out] at hTag
  have hAgbag : MemAgreeOn (fun q => Untagged q) sts sag' := fun q hu => by rw [el0ReadByte_of_atState hTag hu, el0ReadByte_seeReset]
  have hUbag : ∀ {k : Nat} (hk : k < 31), k ≠ 0 → k ≠ 1 → k ≠ 2 → gprAt sag' k = gprAt sts k := by
    intro k hk h0 h1 h2; rw [gprAt_of_atState hTag hk, gprAt_eq_getElem hk]; unfold b30_g_110 b30_g_109 b30_g_108
    rw [getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega), getElem_setIfInBounds_ne _ hk (by omega)]
  have hFrag' := ecGenFrame_step_reg hFrts hPre.spGe224 hPre.spLow hTag.1 hTag.2.2.1 (hUbag (by decide) (by decide) (by decide) (by decide)) (fun k hlo hhi => hUbag (by omega) (by omega) (by omega) (by omega)) hAgbag
  have hAccag' := ecgen_gejMemAt_of_memAgree hAccts hAgbag (fun _ h => untagged_of_inRange (ecgen_acc_low hPre.spGe224 hPre.spLow) h)
  have hPtag'  := ecgen_geMemAt_of_memAgree hPt_ts hAgbag (fun _ h => untagged_of_inRange (ecgen_pt_low hPre.spGe224 hPre.spLow) h)
  have hx0_ag : gprAt sag' 0 = s₀.regs.SP_EL0 - 144#64 := by
    rw [gprAt_of_atState hTag (by decide)]; unfold b30_g_110 b30_g_109 b30_g_108
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 107) _ _ 0 80, hFrts.sp, ecgen_sp_add80]
  have hx1_ag : gprAt sag' 1 = s₀.regs.SP_EL0 - 144#64 := by
    rw [gprAt_of_atState hTag (by decide)]; unfold b30_g_110 b30_g_109
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 108) _ _ 1 80, hFrts.sp, ecgen_sp_add80]
  have hx2_ag : gprAt sag' 2 = s₀.regs.SP_EL0 - 216#64 := by
    rw [gprAt_of_atState hTag (by decide)]; unfold b30_g_110
    rw [getElem_setIfInBounds_eq _ (by decide), addImm_sp_val (pcAt base 109) _ _ 2 8, hFrts.sp, ecgen_sp_add8]
  have hNibLt : limbNibble limb (15 - rem) < 16 := by rw [← ecgen_nibble_eq limb rem hrem]; exact ecgen_nibble_lt16 limb _
  obtain ⟨ncag, sag, rcag, hAtag, hWag, ⟨acc5, hAcc5, hCA5, hm5⟩, hSpag, hCSag, hAgag⟩ :=
    call_gej_add_ge good det sites.bl110 hAG s₀ sag' acc4 (ctGTableGeVal (limbNibble limb (15 - rem))) hCAd3
      (ctGTableGeVal_canonical _ hNibLt) (EcGenAccP s₀.regs.SP_EL0 maxD) hFrag'.walk
      (ecgen_acc_low hPre.spGe224 hPre.spLow) (ecgen_pt_low hPre.spGe224 hPre.spLow) (fun _ h => h.1)
      (fun _ h => ecgen_accP_notAcc hPre.spGe224 hPre.spLow hPre.stackSplit h)
      (fun _ h => by rw [hFrag'.sp]; exact ecgen_accP_notScr hPre hAgLe h)
      (fun sp hW hLR hsp => (hPre.calleePre sp hW hLR (hsp.trans hFrag'.sp)).2.2)
      hx0_ag hx1_ag hx2_ag hAccag' hPtag' sag' hAtag' rfl
  rw [ecgen_pcAt_step] at hAtag
  have hFrag := ecGenFrame_step_call hFrag' hWag hSpag hCSag hAgag (fun _ h => ⟨untagged_of_inRange (ecgen_save_low hPre.spGe224 hPre.spLow) h, Or.inl h⟩)
  have hAff4 : acc4.toJacPt.toAff = affDouble (affDouble (affDouble (affDouble acc.toJacPt.toAff))) := by
    rw [hmD3, jacDouble_sound, hmD2, jacDouble_sound, hmD1, jacDouble_sound, hmD0, jacDouble_sound]
  rw [hAff4] at hm5
  exact ⟨nbd0 + ncd0 + nbd1 + ncd1 + nbd2 + ncd2 + nbd3 + ncd3 + nbts + ncts + nbag + ncag, sag,
    (((((((((((rbd0.append rcd0).append rbd1).append rcd1).append rbd2).append rcd2).append rbd3).append rcd3).append rbts).append rcts).append rbag).append rcag),
    hAtag, hFrag, ⟨acc5, hAcc5, hCA5, hm5⟩,

    (hCSag 20 (by omega) (by omega)).trans ((hUbag (by decide) (by decide) (by decide) (by decide)).trans hLimbts),
    (hCSag 21 (by omega) (by omega)).trans ((hUbag (by decide) (by decide) (by decide) (by decide)).trans hShts),
    fun q hq => (hAgag q ⟨hq.1, Or.inr hq.2⟩).trans ((hAgbag q hq.1).trans (hEts q hq))⟩

private theorem ecgen_limb3_run {E : Env} [FL : FieldLaw Fp] (hc : FpCompat FL)
    {α : Type} (M : AddMonoidLaw α) (embed : α → AffPt Fp) (hzero : embed M.zero = .inf) (hadd : ∀ a b, embed (M.add a b) = affAdd (embed a) (embed b))
    (G : α) (hG : embed G = (ctGTableGeVal 1).toAffPt)
    (good : E.Safe) (det : CodeDet E.code)
    {base rPtr kPtr gejDoublePC tableSelectPC gejAddGePC limb : BitVec 64}
    {dblStack tsStack addGeStack : Nat}
    {dblPre : BitVec 64 → BitVec 64 → State → Prop} {tsPre : BitVec 64 → State → Prop}
    {addGePre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (sites : EcmultGenSites E base gejDoublePC tableSelectPC gejAddGePC)
    (hDbl : GejDoubleCalleeContract E gejDoublePC dblStack dblPre)
    (hTS  : TableSelectCalleeContract E tableSelectPC ctGTableGeVal tsStack tsPre)
    (hAG  : GejAddGeCalleeContract E gejAddGePC addGeStack addGePre)
    (s₀ : State) (accInit : α)
    (hPre : EcmultGenPre E base dblStack tsStack addGeStack dblPre tsPre addGePre rPtr kPtr s₀)
    (rem k : Nat) (hsum : k + rem = 15) :
    ∀ (s : State) (acc : GejVal), GejCanonical acc →
      acc.toJacPt.toAff = embed (ecmultGenInner M (fun i => smul M i G) limb accInit k) →
      MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (224 + ecmultGenCalleeStack dblStack tsStack addGeStack) q) s₀ s →
      EcGenFrame s₀ rPtr s → GejMemAt s (s₀.regs.SP_EL0 - 144#64) acc →
      gprAt s 20 = limb → gprAt s 21 = BitVec.ofNat 64 (4 * rem) →
      Contract E (pcAt base 91) (pcAt base 114) (fun s' => s' = s)
        (fun t => EcGenFrame s₀ rPtr t ∧
          (∃ acc' : GejVal, GejMemAt t (s₀.regs.SP_EL0 - 144#64) acc' ∧ GejCanonical acc' ∧
            acc'.toJacPt.toAff = embed (ecmultGenInner M (fun i => smul M i G) limb accInit 16)) ∧
          MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (224 + ecmultGenCalleeStack dblStack tsStack addGeStack) q) s t) := by
  induction rem generalizing k with
  | zero =>
    intro s acc hCA hAff hEntry hFr hAcc hLimb hSh s' hAt heq; subst s'
    obtain ⟨nb, s1, rb, hAt1, hFr1, ⟨acc1, hAcc1, hCA1, hm1⟩, hLimb1, hSh1, hEb⟩ :=
      ecgen_limb3_body hc good det hCode sites hDbl hTS hAG s₀ s 0 (by omega) acc hCA hPre hEntry hFr hAcc hLimb hSh s hAt rfl
    have hS1 : atState s₀ s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)) s1 := atState_of_walk hFr1.walk
    have hCond : condHolds (⟨524266, 1⟩ : Branch.BCond.Fields).cond (b31_fl_113 base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1))) = false := by
      unfold b31_fl_113
      have hsub : (b31_g_112 base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)))[21] = 0#64 - 4#64 := by
        unfold b31_g_112; rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 111) _ _ 21 21 4 (by decide)]
        have hs' : s1.regs.gpr[(21 : BitVec 5).toNat] = BitVec.ofNat 64 (4 * 0) := by rw [← gprAt_eq_getElem (by decide)]; exact hSh1
        rw [hs', ecgen_sub4_zero]
      exact ecgen_cmn4_ne_false (pcAt base 112) s1.regs.SP_EL0 _ 21#5 (by decide) hsub
    obtain ⟨nf, t, rf, hAtF, hTF⟩ := block31_fall E good det s₀ base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)) hCode ⟨trivial⟩ hPre.brLow113 hCond s1 hAt1 hS1
    dsimp only [atSnap, block31_out] at hTF
    have hAgf : MemAgreeOn (fun q => Untagged q) s1 t := fun q hu => by rw [el0ReadByte_of_atState hTF hu, el0ReadByte_seeReset]
    have hUf : ∀ {i : Nat} (hi : i < 31), i ≠ 21 → gprAt t i = gprAt s1 i := by
      intro i hi hne; rw [gprAt_of_atState hTF hi, gprAt_eq_getElem hi]; unfold b31_g_113 b31_g_112
      rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]
    have hk15 : k = 15 := by omega
    subst hk15
    have hAff1 : acc1.toJacPt.toAff = embed (ecmultGenInner M (fun i => smul M i G) limb accInit 16) := by
      change acc1.toJacPt.toAff = embed (M.add (dbl M (dbl M (dbl M (dbl M (ecmultGenInner M (fun i => smul M i G) limb accInit 15))))) (smul M (limbNibble limb 15) G))
      have hn : limbNibble limb 15 < 16 := by
        have he : 15 - (15 - 15) = 15 := by omega
        have hl := ecgen_nibble_eq limb (15 - 15) (by omega)
        rw [he] at hl
        rw [← hl]
        exact ecgen_nibble_lt16 limb _
      rw [hm1, hAff, hadd, ctGTable_eq_smul hc M embed hzero hadd G hG _ hn]
      simp only [dbl, hadd, affAdd_self_eq_affDouble]
    exact ⟨nb + nf, t, rb.append rf, hAtF,
      ecGenFrame_step_reg hFr1 hPre.spGe224 hPre.spLow hTF.1 hTF.2.2.1 (hUf (by decide) (by decide)) (fun i hlo hhi => hUf (by omega) (by omega)) hAgf,
      ⟨acc1, ecgen_gejMemAt_of_memAgree hAcc1 hAgf (fun _ h => untagged_of_inRange (ecgen_acc_low hPre.spGe224 hPre.spLow) h), hCA1, hAff1⟩,

      fun q hq => (hAgf q hq.1).trans (hEb q hq)⟩
  | succ r ih =>
    intro s acc hCA hAff hEntry hFr hAcc hLimb hSh s' hAt heq; subst s'
    obtain ⟨nb, s1, rb, hAt1, hFr1, ⟨acc1, hAcc1, hCA1, hm1⟩, hLimb1, hSh1, hEb⟩ :=
      ecgen_limb3_body hc good det hCode sites hDbl hTS hAG s₀ s (r + 1) (by omega) acc hCA hPre hEntry hFr hAcc hLimb hSh s hAt rfl
    have hS1 : atState s₀ s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)) s1 := atState_of_walk hFr1.walk
    have hsub : (b31_g_112 base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)))[21] = BitVec.ofNat 64 (4 * r) := by
      unfold b31_g_112; rw [getElem_setIfInBounds_eq _ (by decide), subImm_gpr_val (pcAt base 111) _ _ 21 21 4 (by decide)]
      have hs' : s1.regs.gpr[(21 : BitVec 5).toNat] = BitVec.ofNat 64 (4 * (r + 1)) := by rw [← gprAt_eq_getElem (by decide)]; exact hSh1
      rw [hs', ecgen_sub4_step]
    have hCond : condHolds (⟨524266, 1⟩ : Branch.BCond.Fields).cond (b31_fl_113 base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1))) = true := by
      unfold b31_fl_113
      exact ecgen_cmn4_ne_true (pcAt base 112) s1.regs.SP_EL0 _ 21#5 (by decide) r (by omega) hsub
    obtain ⟨nt, s2, rt, hAt2, hTT⟩ := block31_taken E good det s₀ base s1.regs.gpr s1.regs.SP_EL0 none (el0ReadByte? (seeReset s1)) hCode ⟨trivial⟩ hPre.brLow113 hCond s1 hAt1 hS1
    dsimp only [atSnap, block31_out] at hTT
    have hAgt : MemAgreeOn (fun q => Untagged q) s1 s2 := fun q hu => by rw [el0ReadByte_of_atState hTT hu, el0ReadByte_seeReset]
    have hUt : ∀ {i : Nat} (hi : i < 31), i ≠ 21 → gprAt s2 i = gprAt s1 i := by
      intro i hi hne; rw [gprAt_of_atState hTT hi, gprAt_eq_getElem hi]; unfold b31_g_113 b31_g_112
      rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]
    have hFr2 := ecGenFrame_step_reg hFr1 hPre.spGe224 hPre.spLow hTT.1 hTT.2.2.1 (hUt (by decide) (by decide)) (fun i hlo hhi => hUt (by omega) (by omega)) hAgt
    have hAcc2 := ecgen_gejMemAt_of_memAgree hAcc1 hAgt (fun _ h => untagged_of_inRange (ecgen_acc_low hPre.spGe224 hPre.spLow) h)
    have hSh2 : gprAt s2 21 = BitVec.ofNat 64 (4 * r) := by
      rw [gprAt_of_atState hTT (by decide)]; unfold b31_g_113
      rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]; exact hsub
    have hAff1 : acc1.toJacPt.toAff = embed (ecmultGenInner M (fun i => smul M i G) limb accInit (k + 1)) := by
      change acc1.toJacPt.toAff = embed (M.add (dbl M (dbl M (dbl M (dbl M (ecmultGenInner M (fun i => smul M i G) limb accInit k))))) (smul M (limbNibble limb k) G))
      have hk_eq : 15 - (r + 1) = k := by omega
      have hn : limbNibble limb k < 16 := by
        have he : 15 - (15 - k) = k := by omega
        have hl := ecgen_nibble_eq limb (15 - k) (by omega)
        rw [he] at hl
        rw [← hl]
        exact ecgen_nibble_lt16 limb _
      rw [hm1, hk_eq, hAff, hadd, ctGTable_eq_smul hc M embed hzero hadd G hG _ hn]
      simp only [dbl, hadd, affAdd_self_eq_affDouble]
    obtain ⟨nrec, t, rrec, hAtF, hFrF, hOutF, hErec⟩ :=
      ih (k + 1) (by omega) s2 acc1 hCA1 hAff1
        (fun q hq => (hAgt q hq.1).trans ((hEb q hq).trans (hEntry q hq))) hFr2 hAcc2 ((hUt (by decide) (by decide)).trans hLimb1) hSh2 s2 hAt2 rfl
    exact ⟨nb + nt + nrec, t, (rb.append rt).append rrec, hAtF, hFrF, hOutF, fun q hq => (hErec q hq).trans ((hAgt q hq.1).trans (hEb q hq))⟩


/-! ## Block 32 + `ret` Summary (`[114 .. 130)` + `ret`): Copy `acc` to `rPtr`, Restore, Return -/

private theorem ecgen_b32_ldp114 : LoadStore.LdpOffset.offset (⟨1, 18, 9, 31, 8⟩)   = 144#64 := by decide
private theorem ecgen_b32_ldp115 : LoadStore.LdpOffset.offset (⟨1, 24, 21, 31, 22⟩) = 192#64 := by decide
private theorem ecgen_b32_ldp116 : LoadStore.LdpOffset.offset (⟨1, 22, 30, 31, 29⟩) = 176#64 := by decide
private theorem ecgen_b32_stp117 : LoadStore.StpOffset.offset (⟨1, 8, 9, 19, 8⟩)    = 64#64  := by decide
private theorem ecgen_b32_ldp118 : LoadStore.LdpOffset.offset (⟨1, 20, 10, 31, 8⟩)  = 160#64 := by decide
private theorem ecgen_b32_stp119 : LoadStore.StpOffset.offset (⟨1, 10, 10, 19, 8⟩)  = 80#64  := by decide
private theorem ecgen_b32_ldp120 : LoadStore.LdpOffset.offset (⟨1, 14, 8, 31, 9⟩)   = 112#64 := by decide
private theorem ecgen_b32_stp121 : LoadStore.StpOffset.offset (⟨1, 4, 8, 19, 9⟩)    = 32#64  := by decide
private theorem ecgen_b32_ldp122 : LoadStore.LdpOffset.offset (⟨1, 16, 8, 31, 10⟩)  = 128#64 := by decide
private theorem ecgen_b32_stp123 : LoadStore.StpOffset.offset (⟨1, 6, 8, 19, 10⟩)   = 48#64  := by decide
private theorem ecgen_b32_ldp124 : LoadStore.LdpOffset.offset (⟨1, 10, 8, 31, 9⟩)   = 80#64  := by decide
private theorem ecgen_b32_stp125 : LoadStore.StpOffset.offset (⟨1, 0, 8, 19, 9⟩)    = 0#64   := by decide
private theorem ecgen_b32_ldp126 : LoadStore.LdpOffset.offset (⟨1, 12, 8, 31, 10⟩)  = 96#64  := by decide
private theorem ecgen_b32_stp127 : LoadStore.StpOffset.offset (⟨1, 2, 8, 19, 10⟩)   = 16#64  := by decide
private theorem ecgen_b32_ldp128 : LoadStore.LdpOffset.offset (⟨1, 26, 19, 31, 20⟩) = 208#64 := by decide

private theorem ecgen_b32_regs (base sp : BitVec 64) (g : Vector (BitVec 64) 31)
    (fl : Option (BitVec 4)) (V : Bytes)
    (lo114 hi114 lo115 hi115 lo116 hi116 lo118 hi118 lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 rPtr : BitVec 64)
    (hg19 : g[19] = rPtr) :
    let g117 := b32_g_117 base g sp fl V lo114 hi114 lo115 hi115 lo116 hi116 lo118 hi118 lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128
    let g119 := b32_g_119 base g sp fl V lo114 hi114 lo115 hi115 lo116 hi116 lo118 hi118 lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128
    let g121 := b32_g_121 base g sp fl V lo114 hi114 lo115 hi115 lo116 hi116 lo118 hi118 lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128
    let g123 := b32_g_123 base g sp fl V lo114 hi114 lo115 hi115 lo116 hi116 lo118 hi118 lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128
    let g125 := b32_g_125 base g sp fl V lo114 hi114 lo115 hi115 lo116 hi116 lo118 hi118 lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128
    let g127 := b32_g_127 base g sp fl V lo114 hi114 lo115 hi115 lo116 hi116 lo118 hi118 lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128
    let g129 := b32_g_129 base g sp fl V lo114 hi114 lo115 hi115 lo116 hi116 lo118 hi118 lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128
    g117[19] = rPtr ∧ g117[8] = lo114 ∧ g117[9] = hi114 ∧
    g119[19] = rPtr ∧ g119[8] = lo118 ∧ g119[10] = hi118 ∧
    g121[19] = rPtr ∧ g121[9] = lo120 ∧ g121[8] = hi120 ∧
    g123[19] = rPtr ∧ g123[10] = lo122 ∧ g123[8] = hi122 ∧
    g125[19] = rPtr ∧ g125[9] = lo124 ∧ g125[8] = hi124 ∧
    g127[19] = rPtr ∧ g127[10] = lo126 ∧ g127[8] = hi126 ∧
    g129[19] = hi128 ∧ g129[20] = lo128 ∧ g129[21] = hi115 ∧ g129[22] = lo115 ∧
    g129[29] = lo116 ∧ g129[30] = hi116 ∧
    (∀ i (hi : i < 31), 23 ≤ i → i ≤ 28 → g129[i] = g[i]) := by
  have h117_19 : (b32_g_117 base g sp fl V lo114 hi114 lo115 hi115 lo116 hi116 lo118 hi118 lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128)[19] = rPtr := by
    unfold b32_g_117 b32_g_116 b32_g_115
    rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide),
        getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), hg19]
  have h119_19 : (b32_g_119 base g sp fl V lo114 hi114 lo115 hi115 lo116 hi116 lo118 hi118 lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128)[19] = rPtr := by
    unfold b32_g_119; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), h117_19]
  have h121_19 : (b32_g_121 base g sp fl V lo114 hi114 lo115 hi115 lo116 hi116 lo118 hi118 lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128)[19] = rPtr := by
    unfold b32_g_121; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), h119_19]
  have h123_19 : (b32_g_123 base g sp fl V lo114 hi114 lo115 hi115 lo116 hi116 lo118 hi118 lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128)[19] = rPtr := by
    unfold b32_g_123; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), h121_19]
  have h125_19 : (b32_g_125 base g sp fl V lo114 hi114 lo115 hi115 lo116 hi116 lo118 hi118 lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128)[19] = rPtr := by
    unfold b32_g_125; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), h123_19]
  have h127_19 : (b32_g_127 base g sp fl V lo114 hi114 lo115 hi115 lo116 hi116 lo118 hi118 lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128)[19] = rPtr := by
    unfold b32_g_127; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), h125_19]
  refine ⟨h117_19, ?_, ?_, h119_19, ?_, ?_, h121_19, ?_, ?_, h123_19, ?_, ?_, h125_19, ?_, ?_, h127_19, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold b32_g_117 b32_g_116 b32_g_115; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b32_g_117 b32_g_116 b32_g_115; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b32_g_119; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b32_g_119; rw [getElem_setIfInBounds_eq _ (by decide)]
  · unfold b32_g_121; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b32_g_121; rw [getElem_setIfInBounds_eq _ (by decide)]
  · unfold b32_g_123; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b32_g_123; rw [getElem_setIfInBounds_eq _ (by decide)]
  · unfold b32_g_125; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b32_g_125; rw [getElem_setIfInBounds_eq _ (by decide)]
  · unfold b32_g_127; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b32_g_127; rw [getElem_setIfInBounds_eq _ (by decide)]
  · unfold b32_g_129; rw [getElem_setIfInBounds_eq _ (by decide)]
  · unfold b32_g_129; rw [getElem_setIfInBounds_ne _ (by decide) (by decide), getElem_setIfInBounds_eq _ (by decide)]
  · unfold b32_g_129 b32_g_127 b32_g_125 b32_g_123 b32_g_121 b32_g_119 b32_g_117 b32_g_116; simp
  · unfold b32_g_129 b32_g_127 b32_g_125 b32_g_123 b32_g_121 b32_g_119 b32_g_117 b32_g_116; simp
  · unfold b32_g_129 b32_g_127 b32_g_125 b32_g_123 b32_g_121 b32_g_119 b32_g_117; simp
  · unfold b32_g_129 b32_g_127 b32_g_125 b32_g_123 b32_g_121 b32_g_119 b32_g_117; simp
  · intro i hi hlo hhi
    unfold b32_g_129 b32_g_127 b32_g_125 b32_g_123 b32_g_121 b32_g_119 b32_g_117 b32_g_116 b32_g_115
    rw [getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega),
        getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega),
        getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega),
        getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega),
        getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega),
        getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega),
        getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega),
        getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega),
        getElem_setIfInBounds_ne _ hi (by omega), getElem_setIfInBounds_ne _ hi (by omega)]

private theorem ecgen_b32_mem (base sp : BitVec 64) (g : Vector (BitVec 64) 31)
    (fl : Option (BitVec 4)) (V : Bytes)
    (lo114 hi114 lo115 hi115 lo116 hi116 lo118 hi118 lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 rPtr : BitVec 64)
    (hg19 : g[19] = rPtr) (hrLow : rPtr.toNat + 96 ≤ 2 ^ 55) :
    (∀ q, ¬ InRange rPtr 96 q → b32_V_118 base g sp fl V lo114 hi114 lo115 hi115 lo116 hi116 lo118 hi118 lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 q = V q) ∧
    (∀ q, ¬ InRange rPtr 96 q → b32_V_120 base g sp fl V lo114 hi114 lo115 hi115 lo116 hi116 lo118 hi118 lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 q = V q) ∧
    (∀ q, ¬ InRange rPtr 96 q → b32_V_122 base g sp fl V lo114 hi114 lo115 hi115 lo116 hi116 lo118 hi118 lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 q = V q) ∧
    (∀ q, ¬ InRange rPtr 96 q → b32_V_124 base g sp fl V lo114 hi114 lo115 hi115 lo116 hi116 lo118 hi118 lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 q = V q) ∧
    (∀ q, ¬ InRange rPtr 96 q → b32_V_126 base g sp fl V lo114 hi114 lo115 hi115 lo116 hi116 lo118 hi118 lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 q = V q) ∧
    (∀ q, ¬ InRange rPtr 96 q → b32_V_128 base g sp fl V lo114 hi114 lo115 hi115 lo116 hi116 lo118 hi118 lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 q = V q) ∧
    (∀ j < 16, b32_V_128 base g sp fl V lo114 hi114 lo115 hi115 lo116 hi116 lo118 hi118 lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 (rPtr + BitVec.ofNat 64 j) = some ((IsaWitness.Release.Export.SvebM1b.pair16 lo124 hi124).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b32_V_128 base g sp fl V lo114 hi114 lo115 hi115 lo116 hi116 lo118 hi118 lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 (rPtr + 16#64 + BitVec.ofNat 64 j) = some ((IsaWitness.Release.Export.SvebM1b.pair16 lo126 hi126).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b32_V_128 base g sp fl V lo114 hi114 lo115 hi115 lo116 hi116 lo118 hi118 lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 (rPtr + 32#64 + BitVec.ofNat 64 j) = some ((IsaWitness.Release.Export.SvebM1b.pair16 lo120 hi120).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b32_V_128 base g sp fl V lo114 hi114 lo115 hi115 lo116 hi116 lo118 hi118 lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 (rPtr + 48#64 + BitVec.ofNat 64 j) = some ((IsaWitness.Release.Export.SvebM1b.pair16 lo122 hi122).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b32_V_128 base g sp fl V lo114 hi114 lo115 hi115 lo116 hi116 lo118 hi118 lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 (rPtr + 64#64 + BitVec.ofNat 64 j) = some ((IsaWitness.Release.Export.SvebM1b.pair16 lo114 hi114).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, b32_V_128 base g sp fl V lo114 hi114 lo115 hi115 lo116 hi116 lo118 hi118 lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 (rPtr + 80#64 + BitVec.ofNat 64 j) = some ((IsaWitness.Release.Export.SvebM1b.pair16 lo118 hi118).extractLsb' (8 * j) 8)) := by
  have hr := ecgen_b32_regs base sp g fl V lo114 hi114 lo115 hi115 lo116 hi116 lo118 hi118 lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 rPtr hg19
  generalize hg117 : b32_g_117 base g sp fl V lo114 hi114 lo115 hi115 lo116 hi116 lo118 hi118 lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 = g117
  generalize hg119 : b32_g_119 base g sp fl V lo114 hi114 lo115 hi115 lo116 hi116 lo118 hi118 lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 = g119
  generalize hg121 : b32_g_121 base g sp fl V lo114 hi114 lo115 hi115 lo116 hi116 lo118 hi118 lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 = g121
  generalize hg123 : b32_g_123 base g sp fl V lo114 hi114 lo115 hi115 lo116 hi116 lo118 hi118 lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 = g123
  generalize hg125 : b32_g_125 base g sp fl V lo114 hi114 lo115 hi115 lo116 hi116 lo118 hi118 lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 = g125
  generalize hg127 : b32_g_127 base g sp fl V lo114 hi114 lo115 hi115 lo116 hi116 lo118 hi118 lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 = g127
  rw [hg117, hg119, hg121, hg123, hg125, hg127] at hr
  have hb117 : baseOf g117 sp 19#5 = rPtr := by rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.1
  have hb119 : baseOf g119 sp 19#5 = rPtr := by rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.1
  have hb121 : baseOf g121 sp 19#5 = rPtr := by rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.2.2.2.1
  have hb123 : baseOf g123 sp 19#5 = rPtr := by rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.2.2.2.2.2.2.1
  have hb125 : baseOf g125 sp 19#5 = rPtr := by rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hb127 : baseOf g127 sp 19#5 = rPtr := by rw [baseOf_gpr _ _ 19#5 (by decide)]; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsubR : ∀ {k : Nat}, k < 6 → ∀ q, InRange (rPtr + BitVec.ofNat 64 (16 * k)) 16 q → InRange rPtr 96 q :=
    fun {k} hk _ h => inRange_sub (off := 16 * k) (len := 16) (total := 96) (by omega) h
  have hDisjR : ∀ {k1 k2 : Nat}, k1 < 6 → k2 < 6 → k1 ≠ k2 →
      DisjointRange (rPtr + BitVec.ofNat 64 (16 * k1)) 16 (rPtr + BitVec.ofNat 64 (16 * k2)) 16 :=
    fun {k1 k2} h1 h2 hne => range_sub_disj hrLow (off1 := 16 * k1) (len1 := 16) (off2 := 16 * k2) (len2 := 16) (by omega) (by omega) (by omega)
  have h118 : ∀ q, ¬ InRange rPtr 96 q → b32_V_118 base g sp fl V lo114 hi114 lo115 hi115 lo116 hi116 lo118 hi118 lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 q = V q := by
    intro q hq; unfold b32_V_118; rw [hg117, hb117, ecgen_b32_stp117]; exact patch_outside (fun h => hq (hsubR (k := 4) (by omega) q h))
  have h120 : ∀ q, ¬ InRange rPtr 96 q → b32_V_120 base g sp fl V lo114 hi114 lo115 hi115 lo116 hi116 lo118 hi118 lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 q = V q := by
    intro q hq; unfold b32_V_120; rw [hg119, hb119, ecgen_b32_stp119, patch_outside (fun h => hq (hsubR (k := 5) (by omega) q h))]; exact h118 q hq
  have h122 : ∀ q, ¬ InRange rPtr 96 q → b32_V_122 base g sp fl V lo114 hi114 lo115 hi115 lo116 hi116 lo118 hi118 lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 q = V q := by
    intro q hq; unfold b32_V_122; rw [hg121, hb121, ecgen_b32_stp121, patch_outside (fun h => hq (hsubR (k := 2) (by omega) q h))]; exact h120 q hq
  have h124 : ∀ q, ¬ InRange rPtr 96 q → b32_V_124 base g sp fl V lo114 hi114 lo115 hi115 lo116 hi116 lo118 hi118 lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 q = V q := by
    intro q hq; unfold b32_V_124; rw [hg123, hb123, ecgen_b32_stp123, patch_outside (fun h => hq (hsubR (k := 3) (by omega) q h))]; exact h122 q hq
  have h126 : ∀ q, ¬ InRange rPtr 96 q → b32_V_126 base g sp fl V lo114 hi114 lo115 hi115 lo116 hi116 lo118 hi118 lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 q = V q := by
    intro q hq; unfold b32_V_126; rw [hg125, hb125, ecgen_b32_stp125, patch_outside (fun h => hq (hsubR (k := 0) (by omega) q h))]; exact h124 q hq
  have h128_out : ∀ q, ¬ InRange rPtr 96 q → b32_V_128 base g sp fl V lo114 hi114 lo115 hi115 lo116 hi116 lo118 hi118 lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 q = V q := by
    intro q hq; unfold b32_V_128; rw [hg127, hb127, ecgen_b32_stp127, patch_outside (fun h => hq (hsubR (k := 1) (by omega) q h))]; exact h126 q hq
  have h128 : ∀ q, b32_V_128 base g sp fl V lo114 hi114 lo115 hi115 lo116 hi116 lo118 hi118 lo120 hi120 lo122 hi122 lo124 hi124 lo126 hi126 lo128 hi128 q =
      patch (patch (patch (patch (patch (patch V
        (rPtr + 64#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 lo114 hi114).extractLsb' (8 * j) 8))
        (rPtr + 80#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 lo118 hi118).extractLsb' (8 * j) 8))
        (rPtr + 32#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 lo120 hi120).extractLsb' (8 * j) 8))
        (rPtr + 48#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 lo122 hi122).extractLsb' (8 * j) 8))
        (rPtr + 0#64)  16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 lo124 hi124).extractLsb' (8 * j) 8))
        (rPtr + 16#64) 16 (fun j => (IsaWitness.Release.Export.SvebM1b.pair16 lo126 hi126).extractLsb' (8 * j) 8) q := by
    intro q; unfold b32_V_128 b32_V_126 b32_V_124 b32_V_122 b32_V_120 b32_V_118
    simp only [hg127, hg125, hg123, hg121, hg119, hg117, hb127, hb125, hb123, hb121, hb119, hb117,
               ecgen_b32_stp127, ecgen_b32_stp125, ecgen_b32_stp123, ecgen_b32_stp121, ecgen_b32_stp119, ecgen_b32_stp117,
               fun g => storeData_64_onGpr g 8#5 (by decide), fun g => storeData_64_onGpr g 9#5 (by decide),
               fun g => storeData_64_onGpr g 10#5 (by decide), stpLE_eq_pair16]
    have e117_8  : g117[(8#5).toNat]  = lo114 := hr.2.1
    have e117_9  : g117[(9#5).toNat]  = hi114 := hr.2.2.1
    have e119_8  : g119[(8#5).toNat]  = lo118 := hr.2.2.2.2.1
    have e119_10 : g119[(10#5).toNat] = hi118 := hr.2.2.2.2.2.1
    have e121_9  : g121[(9#5).toNat]  = lo120 := hr.2.2.2.2.2.2.2.1
    have e121_8  : g121[(8#5).toNat]  = hi120 := hr.2.2.2.2.2.2.2.2.1
    have e123_10 : g123[(10#5).toNat] = lo122 := hr.2.2.2.2.2.2.2.2.2.2.1
    have e123_8  : g123[(8#5).toNat]  = hi122 := hr.2.2.2.2.2.2.2.2.2.2.2.1
    have e125_9  : g125[(9#5).toNat]  = lo124 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have e125_8  : g125[(8#5).toNat]  = hi124 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have e127_10 : g127[(10#5).toNat] = lo126 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have e127_8  : g127[(8#5).toNat]  = hi126 := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    simp only [e117_8, e117_9, e119_8, e119_10, e121_9, e121_8, e123_10, e123_8, e125_9, e125_8, e127_10, e127_8]; rfl
  refine ⟨h118, h120, h122, h124, h126, h128_out, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj; rw [h128]
    have hq1 : ¬ InRange (rPtr + 16#64) 16 (rPtr + BitVec.ofNat 64 j) :=
      fun h => hDisjR (k1 := 1) (k2 := 0) (by omega) (by omega) (by omega) _ h ⟨j, hj, by rw [Nat.mul_zero, BitVec.add_zero]⟩
    rw [patch_outside hq1, BitVec.add_zero, patch_inside hj (by decide)]
  · intro j hj; rw [h128]; rw [patch_inside hj (by decide)]
  · intro j hj; rw [h128]
    have hq : ∀ {k}, k < 6 → k ≠ 2 → ¬ InRange (rPtr + BitVec.ofNat 64 (16 * k)) 16 (rPtr + 32#64 + BitVec.ofNat 64 j) :=
      fun hk hne h => hDisjR hk (by omega) hne _ h ⟨j, hj, rfl⟩
    rw [patch_outside (hq (k := 1) (by omega) (by omega)), patch_outside (hq (k := 0) (by omega) (by omega)),
        patch_outside (hq (k := 3) (by omega) (by omega)), patch_inside hj (by decide)]
  · intro j hj; rw [h128]
    have hq : ∀ {k}, k < 6 → k ≠ 3 → ¬ InRange (rPtr + BitVec.ofNat 64 (16 * k)) 16 (rPtr + 48#64 + BitVec.ofNat 64 j) :=
      fun hk hne h => hDisjR hk (by omega) hne _ h ⟨j, hj, rfl⟩
    rw [patch_outside (hq (k := 1) (by omega) (by omega)), patch_outside (hq (k := 0) (by omega) (by omega)),
        patch_inside hj (by decide)]
  · intro j hj; rw [h128]
    have hq : ∀ {k}, k < 6 → k ≠ 4 → ¬ InRange (rPtr + BitVec.ofNat 64 (16 * k)) 16 (rPtr + 64#64 + BitVec.ofNat 64 j) :=
      fun hk hne h => hDisjR hk (by omega) hne _ h ⟨j, hj, rfl⟩
    rw [patch_outside (hq (k := 1) (by omega) (by omega)), patch_outside (hq (k := 0) (by omega) (by omega)),
        patch_outside (hq (k := 3) (by omega) (by omega)), patch_outside (hq (k := 2) (by omega) (by omega)),
        patch_outside (hq (k := 5) (by omega) (by omega)), patch_inside hj (by decide)]
  · intro j hj; rw [h128]
    have hq : ∀ {k}, k < 6 → k ≠ 5 → ¬ InRange (rPtr + BitVec.ofNat 64 (16 * k)) 16 (rPtr + 80#64 + BitVec.ofNat 64 j) :=
      fun hk hne h => hDisjR hk (by omega) hne _ h ⟨j, hj, rfl⟩
    rw [patch_outside (hq (k := 1) (by omega) (by omega)), patch_outside (hq (k := 0) (by omega) (by omega)),
        patch_outside (hq (k := 3) (by omega) (by omega)), patch_outside (hq (k := 2) (by omega) (by omega)),
        patch_inside hj (by decide)]

set_option maxHeartbeats 4000000 in
private theorem ecgen_b32_ret_summary {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base rPtr kPtr retPC : BitVec 64} {dblStack tsStack addGeStack : Nat}
    {dblPre : BitVec 64 → BitVec 64 → State → Prop} {tsPre : BitVec 64 → State → Prop}
    {addGePre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (hRetCode : E.code (pcAt base 130) 0xd65f03c0#32)
    (s₀ s : State) (res : GejVal)
    (hPre : EcmultGenPre E base dblStack tsStack addGeStack dblPre tsPre addGePre rPtr kPtr s₀)
    (hg30 : gprAt s₀ 30 = retPC)
    (hFr : EcGenFrame s₀ rPtr s) (hRes : GejMemAt s (s₀.regs.SP_EL0 - 144#64) res) :
    Contract E (pcAt base 114) retPC (fun s' => s' = s)
      (fun t =>
        GejMemAt t rPtr res ∧
        CalleeSavedEq s₀ t ∧
        MemAgreeOn (fun q => Untagged q ∧ ¬ InRange rPtr 96 q) s t) := by
  intro s' hAt heq; subst s'
  let g0 := s₀.regs.gpr; let sp0 := s₀.regs.SP_EL0
  let g := s.regs.gpr; let V := el0ReadByte? (seeReset s)
  have hS : atState s₀ g (sp0 - 224#64) none V s := by rw [← hFr.sp]; exact atState_of_walk hFr.walk
  have hg19 : g[19] = rPtr := by rw [← gprAt_eq_getElem (by decide)]; exact hFr.x19
  have hr := ecgen_b32_regs base (sp0 - 224#64) g none V
    res.z.d0 res.z.d1 g0[22] g0[21] g0[29] g0[30] res.z.d2 res.z.d3 res.y.d0 res.y.d1 res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19] rPtr hg19
  have hm := ecgen_b32_mem base (sp0 - 224#64) g none V
    res.z.d0 res.z.d1 g0[22] g0[21] g0[29] g0[30] res.z.d2 res.z.d3 res.y.d0 res.y.d1 res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19] rPtr hg19 hPre.rLow
  have hNotR : ∀ {off : Nat}, off + 16 ≤ 224 → ∀ j < 16, ¬ InRange rPtr 96 (sp0 - 224#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    intro off ho j hj hrIn; exact hPre.rDisjFrame _ hrIn ⟨off + j, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩
  have hReadFr : ∀ (V' : Bytes), (∀ q, ¬ InRange rPtr 96 q → V' q = V q) →
      ∀ (off : Nat) (ho : off + 16 ≤ 224) (lo hi : BitVec 64),
      (∀ j < 16, el0ReadByte? s (sp0 - 224#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) = some ((IsaWitness.Release.Export.SvebM1b.pair16 lo hi).extractLsb' (8 * j) 8)) →
      ReadOK s₀ V' (sp0 - 224#64 + BitVec.ofNat 64 off) 16 (IsaWitness.Release.Export.SvebM1b.pair16 lo hi) := by
    intro V' hV' off ho lo hi hmem
    have hFrLow : (sp0 - 224#64).toNat + 224 ≤ 2 ^ 55 := by rw [sp_sub_toNat hPre.spGe224]; have := hPre.spLow; omega
    refine { low := by rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
             normal := fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hPre.frameNormal (off + j) (by omega)
             bytes := fun j hj => by rw [hV' _ (hNotR ho j hj)]; dsimp only [V]; rw [el0ReadByte_seeReset]; exact hmem j hj }
  have hOk32 : Block32Ok E s₀ base g (sp0 - 224#64) none V
      res.z.d0 res.z.d1 g0[22] g0[21] g0[29] g0[30] res.z.d2 res.z.d3 res.y.d0 res.y.d1 res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19] := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [baseOf_sp, ecgen_b32_ldp114]
      exact hReadFr V (fun _ _ => rfl) 144 (by omega) res.z.d0 res.z.d1 (fun j hj => by rw [← ecgen_acc_64]; exact (pair16_of_feMemAt hRes.2.2).1 j hj)
    · exact stackOK_sp hPre.spAl224
    · rw [baseOf_sp, ecgen_b32_ldp115]
      exact hReadFr V (fun _ _ => rfl) 192 (by omega) g0[22] g0[21] (fun j hj => by rw [← gprAt_eq_getElem (by decide), ← gprAt_eq_getElem (by decide)]; exact hFr.saved.2.1 j hj)
    · exact stackOK_sp hPre.spAl224
    · rw [baseOf_sp, ecgen_b32_ldp116]
      exact hReadFr V (fun _ _ => rfl) 176 (by omega) g0[29] g0[30] (fun j hj => by rw [← gprAt_eq_getElem (by decide), ← gprAt_eq_getElem (by decide)]; exact hFr.saved.1 j hj)
    · exact stackOK_sp hPre.spAl224
    · rw [baseOf_gpr _ _ 19#5 (by decide), show (b32_g_117 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)[(19#5).toNat] = rPtr from hr.1, ecgen_b32_stp117]; exact (hPre.rWr 64 (by decide)).1
    · rw [baseOf_gpr _ _ 19#5 (by decide), show (b32_g_117 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)[(19#5).toNat] = rPtr from hr.1, ecgen_b32_stp117]; exact (hPre.rWr 64 (by decide)).2
    · rw [baseOf_sp, ecgen_b32_ldp118]
      exact hReadFr _ hm.1 160 (by omega) res.z.d2 res.z.d3 (fun j hj => by rw [← ecgen_acc_80]; exact (pair16_of_feMemAt hRes.2.2).2 j hj)
    · exact stackOK_sp hPre.spAl224
    · rw [baseOf_gpr _ _ 19#5 (by decide), show (b32_g_119 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)[(19#5).toNat] = rPtr from hr.2.2.2.1, ecgen_b32_stp119]; exact (hPre.rWr 80 (by decide)).1
    · rw [baseOf_gpr _ _ 19#5 (by decide), show (b32_g_119 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)[(19#5).toNat] = rPtr from hr.2.2.2.1, ecgen_b32_stp119]; exact (hPre.rWr 80 (by decide)).2
    · rw [baseOf_sp, ecgen_b32_ldp120]
      exact hReadFr _ hm.2.1 112 (by omega) res.y.d0 res.y.d1 (fun j hj => by rw [← ecgen_acc_32]; exact (pair16_of_feMemAt hRes.2.1).1 j hj)
    · exact stackOK_sp hPre.spAl224
    · rw [baseOf_gpr _ _ 19#5 (by decide), show (b32_g_121 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)[(19#5).toNat] = rPtr from hr.2.2.2.2.2.2.1, ecgen_b32_stp121]; exact (hPre.rWr 32 (by decide)).1
    · rw [baseOf_gpr _ _ 19#5 (by decide), show (b32_g_121 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)[(19#5).toNat] = rPtr from hr.2.2.2.2.2.2.1, ecgen_b32_stp121]; exact (hPre.rWr 32 (by decide)).2
    · rw [baseOf_sp, ecgen_b32_ldp122]
      exact hReadFr _ hm.2.2.1 128 (by omega) res.y.d2 res.y.d3 (fun j hj => by rw [← ecgen_acc_48]; exact (pair16_of_feMemAt hRes.2.1).2 j hj)
    · exact stackOK_sp hPre.spAl224
    · rw [baseOf_gpr _ _ 19#5 (by decide), show (b32_g_123 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)[(19#5).toNat] = rPtr from hr.2.2.2.2.2.2.2.2.2.1, ecgen_b32_stp123]; exact (hPre.rWr 48 (by decide)).1
    · rw [baseOf_gpr _ _ 19#5 (by decide), show (b32_g_123 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)[(19#5).toNat] = rPtr from hr.2.2.2.2.2.2.2.2.2.1, ecgen_b32_stp123]; exact (hPre.rWr 48 (by decide)).2
    · rw [baseOf_sp, ecgen_b32_ldp124]
      exact hReadFr _ hm.2.2.2.1 80 (by omega) res.x.d0 res.x.d1 (fun j hj => by rw [← ecgen_acc_0]; exact (pair16_of_feMemAt hRes.1).1 j hj)
    · exact stackOK_sp hPre.spAl224
    · rw [baseOf_gpr _ _ 19#5 (by decide), show (b32_g_125 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)[(19#5).toNat] = rPtr from hr.2.2.2.2.2.2.2.2.2.2.2.2.1, ecgen_b32_stp125]; exact (hPre.rWr 0 (by decide)).1
    · rw [baseOf_gpr _ _ 19#5 (by decide), show (b32_g_125 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)[(19#5).toNat] = rPtr from hr.2.2.2.2.2.2.2.2.2.2.2.2.1, ecgen_b32_stp125]; exact (hPre.rWr 0 (by decide)).2
    · rw [baseOf_sp, ecgen_b32_ldp126]
      exact hReadFr _ hm.2.2.2.2.1 96 (by omega) res.x.d2 res.x.d3 (fun j hj => by rw [← ecgen_acc_16]; exact (pair16_of_feMemAt hRes.1).2 j hj)
    · exact stackOK_sp hPre.spAl224
    · rw [baseOf_gpr _ _ 19#5 (by decide), show (b32_g_127 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)[(19#5).toNat] = rPtr from hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ecgen_b32_stp127]; exact (hPre.rWr 16 (by decide)).1
    · rw [baseOf_gpr _ _ 19#5 (by decide), show (b32_g_127 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)[(19#5).toNat] = rPtr from hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ecgen_b32_stp127]; exact (hPre.rWr 16 (by decide)).2
    · rw [baseOf_sp, ecgen_b32_ldp128]
      exact hReadFr _ hm.2.2.2.2.2.1 208 (by omega) g0[20] g0[19] (fun j hj => by rw [← gprAt_eq_getElem (by decide), ← gprAt_eq_getElem (by decide)]; exact hFr.saved.2.2 j hj)
    · exact stackOK_sp hPre.spAl224
  obtain ⟨nb, sb, rb, hAtB, hStB⟩ := block32 E good det s₀ base g (sp0 - 224#64) none V
    res.z.d0 res.z.d1 g0[22] g0[21] g0[29] g0[30] res.z.d2 res.z.d3 res.y.d0 res.y.d1 res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19] hCode hOk32 s hAt hS
  dsimp only [atSnap, block32_out] at hStB
  have hRet30 : (b32_g_129 base g (sp0 - 224#64) none V res.z.d0 res.z.d1 g0[22] g0[21] g0[29] g0[30] res.z.d2 res.z.d3 res.y.d0 res.y.d1 res.y.d2 res.y.d3 res.x.d0 res.x.d1 res.x.d2 res.x.d3 g0[20] g0[19])[30] = retPC :=
    hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by rw [← gprAt_eq_getElem (by decide)]; exact hg30)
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
      (fun j hj => by rw [ecgen_r32_16, el0ReadByte_of_atState hStRet (hRU (off := 48) (by omega) j hj)]; exact hm.2.2.2.2.2.2.2.2.2.1 j hj),
     feMemAt_of_pair16
      (fun j hj => by rw [el0ReadByte_of_atState hStRet (hRU (off := 64) (by omega) j hj)]; exact hm.2.2.2.2.2.2.2.2.2.2.1 j hj)
      (fun j hj => by rw [ecgen_r64_16, el0ReadByte_of_atState hStRet (hRU (off := 80) (by omega) j hj)]; exact hm.2.2.2.2.2.2.2.2.2.2.2 j hj)⟩,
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
    by_cases h29 : i = 29
    · subst h29; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    by_cases h30 : i = 30
    · subst h30; exact hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact (hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 i hi (by omega) (by omega)).trans
      (by rw [← gprAt_eq_getElem hi, ← gprAt_eq_getElem hi]; exact hFr.csHi i (by omega) (by omega))
  · rw [hStRet.2.2.1]; unfold b32_sp_130
    rw [addImm_sp_val (pcAt base 129) (sp0 - 224#64) _ 31 224, ecgen_sp_add224]
  · intro q ⟨hu, hq⟩; rw [el0ReadByte_of_atState hStRet hu, hm.2.2.2.2.2.1 q hq]; dsimp only [V]; rw [el0ReadByte_seeReset]

/-! ## Main Theorem: `ct_ecmult_gen_contract` -/

/-- Binary→math functional correctness of `ct_ecmult_gen` (131 words):
computes `out.toJacPt.toAff = embed (smul M k.val G)` in constant time
via 4 unrolled 16-nibble loops, preserving `GejCanonical`, all callee-saved registers,
and all untagged memory outside `rPtr` (96B) and `224 + ecmultGenCalleeStack` stack scratch. -/
theorem ct_ecmult_gen_contract {E : Env} [FL : FieldLaw Fp] (hc : FpCompat FL)
    {α : Type} (M : AddMonoidLaw α) (embed : α → AffPt Fp) (hzero : embed M.zero = .inf) (hadd : ∀ a b, embed (M.add a b) = affAdd (embed a) (embed b))
    (G : α) (hG : embed G = (ctGTableGeVal 1).toAffPt)
    (good : E.Safe) (det : CodeDet E.code)
    {base gejDoublePC tableSelectPC gejAddGePC : BitVec 64}
    {dblStack tsStack addGeStack : Nat}
    {dblPre : BitVec 64 → BitVec 64 → State → Prop} {tsPre : BitVec 64 → State → Prop}
    {addGePre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop}
    (hCode : CodeAt E base) (hRetCode : E.code (pcAt base 130) 0xd65f03c0#32)
    (sites : EcmultGenSites E base gejDoublePC tableSelectPC gejAddGePC)
    (hDbl : GejDoubleCalleeContract E gejDoublePC dblStack dblPre)
    (hTS  : TableSelectCalleeContract E tableSelectPC ctGTableGeVal tsStack tsPre)
    (hAG  : GejAddGeCalleeContract E gejAddGePC addGeStack addGePre) :
    ∀ (s₀ : State) (retPC rPtr kPtr : BitVec 64) (k : Limbs4) (P : BitVec 64 → Prop),
      (∀ va, P va → Untagged va) →
      (∀ va, P va → ¬ InRange rPtr 96 va) →
      (∀ va, P va → ¬ InStackScratch s₀.regs.SP_EL0 (224 + ecmultGenCalleeStack dblStack tsStack addGeStack) va) →
      Contract E (pcAt base 0) retPC
        (fun s =>
          s = s₀ ∧
          EcmultGenPre E base dblStack tsStack addGeStack dblPre tsPre addGePre rPtr kPtr s ∧
          gprAt s 0 = rPtr ∧ gprAt s 1 = kPtr ∧ gprAt s 30 = retPC ∧
          FeMemAt s kPtr k)
        (fun t =>
          (∃ out : GejVal,
            GejMemAt t rPtr out ∧
            GejCanonical out ∧
            out.toJacPt.toAff = embed (smul M k.val G)) ∧
          CalleeSavedEq s₀ t ∧
          MemAgreeOn P s₀ t) := by
  intro s₀ retPC rPtr kPtr k P hP_unt hP_r hP_scr s hAt ⟨heq, hPre, hg0, hg1, hg30, hK0⟩
  subst s
  let maxD := ecmultGenCalleeStack dblStack tsStack addGeStack
  have hKNotS : ∀ q, InRange kPtr 32 q → ¬ InStackScratch s₀.regs.SP_EL0 (224 + maxD) q :=
    fun _ hq => ecgen_k_notStack hPre hq
  -- Block 0: prologue + load k.d3 + init acc0
  obtain ⟨n0, s1, r0, hAt1, hFr1, hAcc1, hx20_1, hL1, hS1, hAg0⟩ :=
    ecgen_b0_summary good det hCode s₀ k hPre hg0 hg1 hK0 s₀ hAt rfl
  have hK1 := feMemAt_of_memAgree_all hK0 hAg0 (fun q hq => ⟨untagged_of_inRange hPre.kLow hq, fun hf => hPre.kDisjFrame q hq hf⟩)
  -- Limb 0 (k.d3)
  have hAff0 : accInitVal.toJacPt.toAff = embed (ecmultGenInner M (fun i => smul M i G) k.d3 (ecmultGenOuter M (fun i => smul M i G) k 0) 0) := by
    change accInitVal.toJacPt.toAff = embed M.zero; rw [hzero, accInitVal_toAff hc]
  have hEntry0 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (224 + ecmultGenCalleeStack dblStack tsStack addGeStack) q) s₀ s1 :=
    fun q hq => hAg0 q ⟨hq.1, fun hf => hq.2 (hPre.stackSplit q hf)⟩
  obtain ⟨nl0, s2, rl0, hAt2, hFr2, ⟨acc2, hAcc2, hCA2, hAff2⟩, hx20_2, hEl0⟩ :=
    ecgen_limb0_run hc M embed hzero hadd G hG good det hCode sites hDbl hTS hAG s₀ _ hPre 15 0 rfl s1 accInitVal accInitVal_canonical hAff0 hEntry0 hFr1 hAcc1 hx20_1 hL1 hS1 s1 hAt1 rfl
  have hK2 := feMemAt_of_memAgree_all hK1 hEl0 (fun q hq => ⟨untagged_of_inRange hPre.kLow hq, hKNotS q hq⟩)
  -- Block 8 + Limb 1 (k.d2)
  obtain ⟨nb8, s2', rb8, hAt2', hFr2', hx20_2', hL2, hS2, hAg8⟩ :=
    ecgen_b8_summary good det hCode s₀ s2 k hPre hFr2 hx20_2 hK2 s2 hAt2 rfl
  have hAcc2' := ecgen_gejMemAt_of_memAgree hAcc2 hAg8 (fun _ h => untagged_of_inRange (ecgen_acc_low hPre.spGe224 hPre.spLow) h)
  have hK2' := feMemAt_of_memAgree_all hK2 hAg8 (fun _ h => untagged_of_inRange hPre.kLow h)
  have hEntry1 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (224 + ecmultGenCalleeStack dblStack tsStack addGeStack) q) s₀ s2' :=
    fun q hq => (hAg8 q hq.1).trans ((hEl0 q hq).trans (hEntry0 q hq))
  obtain ⟨nl1, s3, rl1, hAt3, hFr3, ⟨acc3, hAcc3, hCA3, hAff3⟩, hx20_3, hEl1⟩ :=
    ecgen_limb1_run hc M embed hzero hadd G hG good det hCode sites hDbl hTS hAG s₀ _ hPre 15 0 rfl s2' acc2 hCA2 hAff2 hEntry1 hFr2' hAcc2' hx20_2' hL2 hS2 s2' hAt2' rfl
  have hK3 := feMemAt_of_memAgree_all hK2' hEl1 (fun q hq => ⟨untagged_of_inRange hPre.kLow hq, hKNotS q hq⟩)
  -- Block 16 + Limb 2 (k.d1)
  obtain ⟨nb16, s3', rb16, hAt3', hFr3', hx20_3', hL3, hS3, hAg16⟩ :=
    ecgen_b16_summary good det hCode s₀ s3 k hPre hFr3 hx20_3 hK3 s3 hAt3 rfl
  have hAcc3' := ecgen_gejMemAt_of_memAgree hAcc3 hAg16 (fun _ h => untagged_of_inRange (ecgen_acc_low hPre.spGe224 hPre.spLow) h)
  have hK3' := feMemAt_of_memAgree_all hK3 hAg16 (fun _ h => untagged_of_inRange hPre.kLow h)
  have hEntry2 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (224 + ecmultGenCalleeStack dblStack tsStack addGeStack) q) s₀ s3' :=
    fun q hq => (hAg16 q hq.1).trans ((hEl1 q hq).trans (hEntry1 q hq))
  obtain ⟨nl2, s4, rl2, hAt4, hFr4, ⟨acc4, hAcc4, hCA4, hAff4⟩, hx20_4, hEl2⟩ :=
    ecgen_limb2_run hc M embed hzero hadd G hG good det hCode sites hDbl hTS hAG s₀ _ hPre 15 0 rfl s3' acc3 hCA3 hAff3 hEntry2 hFr3' hAcc3' hx20_3' hL3 hS3 s3' hAt3' rfl
  have hK4 := feMemAt_of_memAgree_all hK3' hEl2 (fun q hq => ⟨untagged_of_inRange hPre.kLow hq, hKNotS q hq⟩)
  -- Block 24 + Limb 3 (k.d0)
  obtain ⟨nb24, s4', rb24, hAt4', hFr4', hL4, hS4, hAg24⟩ :=
    ecgen_b24_summary good det hCode s₀ s4 k hPre hFr4 hx20_4 hK4 s4 hAt4 rfl
  have hAcc4' := ecgen_gejMemAt_of_memAgree hAcc4 hAg24 (fun _ h => untagged_of_inRange (ecgen_acc_low hPre.spGe224 hPre.spLow) h)
  have hEntry3 : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (224 + ecmultGenCalleeStack dblStack tsStack addGeStack) q) s₀ s4' :=
    fun q hq => (hAg24 q hq.1).trans ((hEl2 q hq).trans (hEntry2 q hq))
  obtain ⟨nl3, s5, rl3, hAt5, hFr5, ⟨acc5, hAcc5, hCA5, hAff5⟩, hEl3⟩ :=
    ecgen_limb3_run hc M embed hzero hadd G hG good det hCode sites hDbl hTS hAG s₀ _ hPre 15 0 rfl s4' acc4 hCA4 hAff4 hEntry3 hFr4' hAcc4' hL4 hS4 s4' hAt4' rfl
  -- Block 32 + ret
  obtain ⟨nr, t, rret, hAtRet, hGejR, hCS, hAgRet⟩ :=
    ecgen_b32_ret_summary good det hCode hRetCode s₀ s5 acc5 hPre hg30 hFr5 hAcc5 s5 hAt5 rfl
  have hFinal : acc5.toJacPt.toAff = embed (smul M k.val G) := by
    rw [hAff5]
    exact congrArg embed (ecmultGen_4limb_sound M G (fun i => smul M i G) (fun _ _ => rfl) k)
  refine ⟨n0 + nl0 + nb8 + nl1 + nb16 + nl2 + nb24 + nl3 + nr, t,
    ((((((((r0.append rl0).append rb8).append rl1).append rb16).append rl2).append rb24).append rl3).append rret),
    hAtRet, ⟨acc5, hGejR, hCA5, hFinal⟩, hCS, ?_⟩
  intro q hq
  have hu := hP_unt q hq
  have hns := hP_scr q hq
  exact (hAgRet q ⟨hu, hP_r q hq⟩).trans
    ((hEl3 q ⟨hu, hns⟩).trans ((hAg24 q hu).trans
    ((hEl2 q ⟨hu, hns⟩).trans ((hAg16 q hu).trans
    ((hEl1 q ⟨hu, hns⟩).trans ((hAg8 q hu).trans
    ((hEl0 q ⟨hu, hns⟩).trans (hAg0 q ⟨hu, fun h => hns (hPre.stackSplit q h)⟩))))))))

end CertiFFI.Programs.Signer.Function.CTKernel.EC
end
