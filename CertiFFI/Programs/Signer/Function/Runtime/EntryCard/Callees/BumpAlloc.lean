/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.BumpAllocDefs

/-! D2899 Lean Piece 3. Parameterized 21-cycle straight-line AArch64 fast-path walk
for `lean_alloc_small_object_core(unsigned sz)` in `signer_alloc.c`, plus bridge to
`BumpArena.allocStep` and `BumpArena.ArenaInv` (Piece 1). -/

open IsaWitness.Release.Export.SvebM1b (ExtraKept extraKept_refl)
open IsaWitness.Release.Export.Walk (sumX)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.KitMem (Untagged)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
open CertiFFI.Card.Interrupt.Entry
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open OSWitness.Standard.SealStep
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.CalleeSummary (AbiFrame SysFrame Resumes)
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open IsaWitness.Release.Export.KitMem (Untagged)
open IsaWitness.Release.Export.SvebM1b (ExtraKept extraKept_refl)
open CertiFFI.Card.Walk
open CertiFFI.Card.Walk.Region
open CertiFFI.Card.Walk.OpStep
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms IsaWitness.Forms.Impl.Forms.LoadStore
open IsaWitness.Forms.Impl.LdstKit (dbytes storeData loadVal)
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen

private theorem ldr64_dbytes (off : BitVec 12) (rn rt : BitVec 5) :
    dbytes (LdrImmU.dsz ⟨1#1, off, rn, rt⟩) = 8 := by
  simp [LdrImmU.dsz, dbytes]; decide

private theorem str64_dbytes (off : BitVec 12) (rn rt : BitVec 5) :
    dbytes (StrImmU.dsz ⟨1#1, off, rn, rt⟩) = 8 := by
  simp [StrImmU.dsz, dbytes]; decide

private theorem s1LdrU64 {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (off : BitVec 12) (rn rt : BitVec 5) (d : BitVec 64)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : CertiFFI.Card.Walk.Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdrImmU.form)
    (enc : LdrImmU.encode ⟨1#1, off, rn, rt⟩ = w)
    (hrt : rt.toNat ≠ 31)
    (addr : baseOf g sp rn + LdrImmU.offset ⟨1#1, off, rn, rt⟩ = b)
    (hsp : stackOK sp rn)
    (read : ReadOK s₀ V b 8 d)
    (al : Mem.Store.isAligned b 8 = true) :
    StepContract E 1 pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds rt.toNat d) sp fl V) := by
  have hd8 : dbytes (LdrImmU.dsz ⟨1#1, off, rn, rt⟩) = 8 := ldr64_dbytes off rn rt
  let d' : BitVec (dbytes (LdrImmU.dsz ⟨1#1, off, rn, rt⟩) * 8) :=
    (show 8 * 8 = dbytes (LdrImmU.dsz ⟨1#1, off, rn, rt⟩) * 8 by rw [hd8]) ▸ d
  have hread' : ReadOK s₀ V b (dbytes (LdrImmU.dsz ⟨1#1, off, rn, rt⟩)) d' := by
    dsimp only [d']
    generalize dbytes (LdrImmU.dsz ⟨1#1, off, rn, rt⟩) = m at hd8 ⊢
    subst hd8; exact read
  have h := s1LdrU good det (fl := fl) ⟨1#1, off, rn, rt⟩ d' mem nextMem hw nr hnext cf enc hrt
    addr hsp (Or.inr (Or.inr (Or.inr (Or.inl hd8)))) hread' (by rw [hd8]; exact al)
  have hlv : loadVal (LdrImmU.dsz ⟨1#1, off, rn, rt⟩) (LdrImmU.regsz ⟨1#1, off, rn, rt⟩) false
      (Sail.BitVec.castWidth d') = d := by
    dsimp only [d']
    have hdsz : LdrImmU.dsz ⟨1#1, off, rn, rt⟩ = 64 := by simp [LdrImmU.dsz]
    have hrsz : LdrImmU.regsz ⟨1#1, off, rn, rt⟩ = 64 := by simp [LdrImmU.regsz]
    revert hd8
    rw [hdsz, hrsz]
    intro hd8
    unfold loadVal Sail.BitVec.castWidth Sail.BitVec.zeroExtend
    simp [hd8, BitVec.setWidth_eq]
  rw [hlv] at h
  exact h

private theorem s1StrU64 {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (off : BitVec 12) (rn rt : BitVec 5) (v : BitVec 64)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : CertiFFI.Card.Walk.Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some StrImmU.form)
    (enc : StrImmU.encode ⟨1#1, off, rn, rt⟩ = w)
    (hrt : rt.toNat < 31)
    (hv : g[rt.toNat] = v)
    (addr : baseOf g sp rn + StrImmU.offset ⟨1#1, off, rn, rt⟩ = b)
    (hsp : stackOK sp rn)
    (hwr : WriteOK E s₀ b 8)
    (al : Mem.Store.isAligned b 8 = true) :
    StepContract E 1 pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g sp fl (patch V b 8 (leByte64 v))) := by
  have hs8 : dbytes (StrImmU.dsz ⟨1#1, off, rn, rt⟩) = 8 := str64_dbytes off rn rt
  have h := s1StrU good det (s₀ := s₀) (g := g) (sp := sp) (fl := fl) (V := V) (b := b)
    ⟨1#1, off, rn, rt⟩ mem nextMem hw nr hnext cf enc addr hsp
    (Or.inr (Or.inr (Or.inr (Or.inl hs8)))) (by rw [hs8]; exact hwr) (by rw [hs8]; exact al)
  have hval : (fun j => (Sail.BitVec.castWidth (m := dbytes (StrImmU.dsz ⟨1#1, off, rn, rt⟩) * 8)
      (storeData (StrImmU.dsz ⟨1#1, off, rn, rt⟩) rt (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8) =
      leByte64 v := by
    have hdsz : StrImmU.dsz ⟨1#1, off, rn, rt⟩ = 64 := by simp [StrImmU.dsz]
    have hne : rt.toNat ≠ 31 := Nat.ne_of_lt hrt
    have h64 : Int.toNatChecked (Int.ediv 64 8) * 8 = 64 := by decide
    funext j
    rw [hdsz]
    unfold storeData Sail.BitVec.castWidth IsaWitness.Release.Export.KitL1.onGpr leByte64
    simp [hrt, hne, hv, dbytes, h64]; rfl
  rw [hval, hs8] at h
  exact h

private theorem setIfInBounds_31 (g : Vector (BitVec 64) 31) (v : BitVec 64) :
    g.setIfInBounds 31 v = g := by
  ext i hi
  simp [show 31 ≠ i by omega]

private theorem sub_defaultCap_le (cur sz : BitVec 64)
    (hcur : cur.toNat ≤ BumpArena.defaultCap)
    (hfit : cur.toNat + sz.toNat ≤ BumpArena.defaultCap) :
    sz.toNat ≤ (arenaSizeBV - cur).toNat := by
  have hcap : (arenaSizeBV).toNat = BumpArena.defaultCap := by decide
  have hle : cur ≤ arenaSizeBV := BitVec.le_def.mpr (by rw [hcap]; exact hcur)
  rw [BitVec.toNat_sub_of_le hle, hcap]
  omega

private theorem ba_dest_0 (entry : VA) :
    Table.destination (bumpAllocPC entry 0) 21#19 = entry + 84#64 := by
  unfold Table.destination bumpAllocPC
  have h1 : sign_extend (21#19 +++ 0#2) 64 = 84#64 := by decide
  rw [h1]; bv_omega

private theorem ba_dest_8 (entry : VA) :
    Table.destination (bumpAllocPC entry 8) 13#19 = entry + 84#64 := by
  unfold Table.destination bumpAllocPC
  have h1 : sign_extend (13#19 +++ 0#2) 64 = 52#64 := by decide
  rw [h1]; bv_omega

private theorem ba_dest_12 (entry : VA) :
    Table.destination (bumpAllocPC entry 12) 9#19 = entry + 84#64 := by
  unfold Table.destination bumpAllocPC
  have h1 : sign_extend (9#19 +++ 0#2) 64 = 36#64 := by decide
  rw [h1]; bv_omega

private theorem bumpAllocBody_0_5 {rel : BumpAllocReloc} {entry cur ret : VA}
    {s₀ : State} {g0 : Vector (BitVec 64) 31} {sp0 : BitVec 64} {V0 : Bytes}
    (good : (bumpAllocEnv rel entry cur ret).Safe)
    (hlow : entry.toNat + 84 < 2 ^ 55)
    (hw0 : g0[0].extractLsb' 0 32 ≠ 0#32) :
    StepContract (bumpAllocEnv rel entry cur ret) 5 (bumpAllocPC entry 0) (bumpAllocPC entry 5)
      (atState s₀ g0 sp0 none V0)
      (atState s₀ (baG4 rel entry g0) sp0 none V0) := by
  let E := bumpAllocEnv rel entry cur ret
  have det : CodeDet E.code := bumpAllocCode_det rel entry hlow
  have hcode : ∀ i < 21, E.code (bumpAllocPC entry i) (bumpAllocWord rel i) :=
    fun i hi => ⟨i, hi, rfl, rfl⟩
  have hoom := ba_oom_low hlow
  have c0 : StepContract E 1 (bumpAllocPC entry 0) (bumpAllocPC entry 1)
      (atState s₀ g0 sp0 none V0) (atState s₀ g0 sp0 none V0) :=
    s1CbzFall good det ⟨0#1, 21#19, 0#5⟩
      (hcode 0 (by decide)) (hcode 1 (by decide))
      (continues_of_all bumpAlloc_fixed_ok 0 (by decide))
      (nonRaiser_of_all bumpAlloc_fixed_ok 0 (by decide))
      w0_cf w0_enc
      (by rw [ba_dest_0]; exact hoom)
      (cbz_w0_fall g0 hw0) (ba_pc_succ entry 0)
  have c1 : StepContract E 1 (bumpAllocPC entry 1) (bumpAllocPC entry 2)
      (atState s₀ g0 sp0 none V0) (atState s₀ (baG1 rel entry g0) sp0 none V0) :=
    s1RegKeep good det (hcode 1 (by decide)) (hcode 2 (by decide))
      (continues_of_ok rel.w1_ok) (ba_pc_succ entry 1) fun s atPC cur' _ => by
        obtain ⟨t, hc, hel, rp⟩ := adrp cur'.ready (regGuardOf cur' (continues_of_ok rel.w1_ok) rel.w1_nr)
          rel.bumpAdrp rel.w1_cf rfl
        rw [addrRelU_of_atState (g := g0) (sp := sp0) cur'.ready.el atPC,
            rel.bumpRd, addrRelU_indep] at rp
        exact ⟨t, hc, hel, rp⟩
  have c2 : StepContract E 1 (bumpAllocPC entry 2) (bumpAllocPC entry 3)
      (atState s₀ (baG1 rel entry g0) sp0 none V0) (atState s₀ (baG2 rel entry g0) sp0 none V0) :=
    s1RegKeep good det (hcode 2 (by decide)) (hcode 3 (by decide))
      (continues_of_all bumpAlloc_fixed_ok 2 (by decide)) (ba_pc_succ entry 2) fun s _ cur' hSt => by
        obtain ⟨t, hc, hel, rp⟩ := orr cur'.ready
          (regGuardOf cur' (continues_of_all bumpAlloc_fixed_ok 2 (by decide))
            (nonRaiser_of_all bumpAlloc_fixed_ok 2 (by decide)))
          ⟨0#1, 0#2, 0#5, 0#6, 31#5, 2#5⟩ w2_cf w2_enc w2_ok
        simp only [orrValue, gprVec_of_atState hSt] at rp
        rw [orr_wzr_w0_val (baG1 rel entry g0) 2#5] at rp
        have hg10 : (baG1 rel entry g0)[0] = g0[0] := by simp [baG1]
        rw [hg10] at rp; exact ⟨t, hc, hel, rp⟩
  have c3 : StepContract E 1 (bumpAllocPC entry 3) (bumpAllocPC entry 4)
      (atState s₀ (baG2 rel entry g0) sp0 none V0) (atState s₀ (baG3 rel entry g0) sp0 none V0) :=
    s1RegKeep good det (hcode 3 (by decide)) (hcode 4 (by decide))
      (continues_of_all bumpAlloc_fixed_ok 3 (by decide)) (ba_pc_succ entry 3) fun s _ cur' hSt => by
        obtain ⟨t, hc, hel, rp⟩ := addGpr cur'.ready
          (regGuardOf cur' (continues_of_all bumpAlloc_fixed_ok 3 (by decide))
            (nonRaiser_of_all bumpAlloc_fixed_ok 3 (by decide)))
          ⟨1#1, 2#5, 2#5, 15#12, 0#1⟩ (by decide) w3_cf w3_enc
        rw [addSubImmU_of_atState (pc := bumpAllocPC entry 3) hSt,
            addImm_gpr_val _ (baG2 rel entry g0) sp0 2#5 2#5 15#12 (by decide)] at rp
        have hg22 : (baG2 rel entry g0)[(2#5 : BitVec 5).toNat] = baW0_64 g0 := by simp [baG2]
        rw [hg22] at rp; exact ⟨t, hc, hel, rp⟩
  have c4 : StepContract E 1 (bumpAllocPC entry 4) (bumpAllocPC entry 5)
      (atState s₀ (baG3 rel entry g0) sp0 none V0) (atState s₀ (baG4 rel entry g0) sp0 none V0) :=
    s1RegKeep good det (hcode 4 (by decide)) (hcode 5 (by decide))
      (continues_of_all bumpAlloc_fixed_ok 4 (by decide)) (ba_pc_succ entry 4) fun s _ cur' hSt => by
        obtain ⟨t, hc, hel, rp⟩ := orr cur'.ready
          (regGuardOf cur' (continues_of_all bumpAlloc_fixed_ok 4 (by decide))
            (nonRaiser_of_all bumpAlloc_fixed_ok 4 (by decide)))
          ⟨0#1, 0#2, 0#5, 0#6, 31#5, 3#5⟩ w4_cf w4_enc w4_ok
        simp only [orrValue, gprVec_of_atState hSt] at rp
        rw [orr_wzr_w0_val (baG3 rel entry g0) 3#5] at rp
        have hg30 : (baG3 rel entry g0)[0] = g0[0] := by simp [baG3, baG2, baG1]
        rw [hg30] at rp; exact ⟨t, hc, hel, rp⟩
  exact (((c0.seq c1).seq c2).seq c3).seq c4

private def baFl7 (rel : BumpAllocReloc) (entry cur : VA) (g0 : Vector (BitVec 64) 31) (sp0 : BitVec 64) :
    BitVec 4 :=
  (IsaWitness.Release.Export.KitL1.addSubImmU true ⟨1#1, 31#5, 4#5, 1024#12, 1#1⟩
    (snapRegs (bumpAllocPC entry 7) (baG6 rel entry cur g0) sp0 0#4)).2

private theorem bumpAllocBody_5_10 {rel : BumpAllocReloc} {entry cur ret : VA}
    {s₀ : State} {g0 : Vector (BitVec 64) 31} {sp0 : BitVec 64} {V0 : Bytes}
    (good : (bumpAllocEnv rel entry cur ret).Safe)
    (hlow : entry.toNat + 84 < 2 ^ 55)
    (hcur : cur.toNat ≤ BumpArena.defaultCap)
    (hReadBump : ReadOK s₀ V0 (bumpVarAddr rel entry) 8 cur)
    (hAlBump : Mem.Store.isAligned (bumpVarAddr rel entry) 8 = true) :
    StepContract (bumpAllocEnv rel entry cur ret) 5 (bumpAllocPC entry 5) (bumpAllocPC entry 10)
      (atState s₀ (baG4 rel entry g0) sp0 none V0)
      (atState s₀ (baG9 rel entry cur g0) sp0 (some (baFl7 rel entry cur g0 sp0)) V0) := by
  let E := bumpAllocEnv rel entry cur ret
  have det : CodeDet E.code := bumpAllocCode_det rel entry hlow
  have hcode : ∀ i < 21, E.code (bumpAllocPC entry i) (bumpAllocWord rel i) :=
    fun i hi => ⟨i, hi, rfl, rfl⟩
  have hoom := ba_oom_low hlow
  have c5 : StepContract E 1 (bumpAllocPC entry 5) (bumpAllocPC entry 6)
      (atState s₀ (baG4 rel entry g0) sp0 none V0) (atState s₀ (baG5 rel entry cur g0) sp0 none V0) := by
    have h5 : (baG4 rel entry g0)[5] = bumpPageAddr rel entry := by
      simp only [baG4, baG3, baG2, baG1, Vector.getElem_setIfInBounds,
        show 3 ≠ 5 by decide, show 2 ≠ 5 by decide, ↓reduceIte]
    have haddr : baseOf (baG4 rel entry g0) sp0 5#5 + LdrImmU.offset ⟨1#1, rel.bumpOff, 5#5, 4#5⟩ =
        bumpVarAddr rel entry := by
      rw [baseOf_lt _ _ 5#5 (by decide)]
      change (baG4 rel entry g0)[5] + LdrImmU.offset ⟨1#1, rel.bumpOff, 5#5, 4#5⟩ = _
      rw [h5]; rfl
    exact s1LdrU64 good det (s₀ := s₀) (g := baG4 rel entry g0) (sp := sp0) (fl := none) (V := V0)
      (b := bumpVarAddr rel entry) rel.bumpOff 5#5 4#5 cur
      (hcode 5 (by decide)) (hcode 6 (by decide))
      (continues_of_ok rel.w5_ok) rel.w5_nr (ba_pc_succ entry 5) rel.w5_cf rfl (by decide)
      haddr (by unfold stackOK; simp) hReadBump hAlBump
  have c6 : StepContract E 1 (bumpAllocPC entry 6) (bumpAllocPC entry 7)
      (atState s₀ (baG5 rel entry cur g0) sp0 none V0) (atState s₀ (baG6 rel entry cur g0) sp0 none V0) :=
    s1RegKeep good det (hcode 6 (by decide)) (hcode 7 (by decide))
      (continues_of_all bumpAlloc_fixed_ok 6 (by decide)) (ba_pc_succ entry 6) fun s _ cur' hSt => by
        obtain ⟨t, hc, hel, rp⟩ := andImm cur'.ready
          (regGuardOf cur' (continues_of_all bumpAlloc_fixed_ok 6 (by decide))
            (nonRaiser_of_all bumpAlloc_fixed_ok 6 (by decide)))
          ⟨1#1, 1#1, 60#6, 59#6, 2#5, 2#5⟩ w6_cf w6_enc w6_nr w6_ww w6_hm (by decide)
        rw [gprVec_of_atState hSt, andImm_x2_neg16_val (baG5 rel entry cur g0)] at rp
        have hg52 : (baG5 rel entry cur g0)[2] = baW0_64 g0 + 15#64 := by simp [baG5, baG4, baG3]
        rw [hg52] at rp; exact ⟨t, hc, hel, rp⟩
  have c7 : StepContract E 1 (bumpAllocPC entry 7) (bumpAllocPC entry 8)
      (atState s₀ (baG6 rel entry cur g0) sp0 none V0)
      (atState s₀ (baG6 rel entry cur g0) sp0 (some (baFl7 rel entry cur g0 sp0)) V0) := by
    have h := s1RegFlags good det (s₀ := s₀) (g := baG6 rel entry cur g0) (sp := sp0) (fl := none) (V := V0) (rd := 31) (fl' := baFl7 rel entry cur g0 sp0) (hcode 7 (by decide)) (hcode 8 (by decide))
      (continues_of_all bumpAlloc_fixed_ok 7 (by decide)) (ba_pc_succ entry 7) fun s _ cur' hSt => by
        obtain ⟨t, hc, hel, rp⟩ := subsImm cur'.ready
          (regGuardOf cur' (continues_of_all bumpAlloc_fixed_ok 7 (by decide))
            (nonRaiser_of_all bumpAlloc_fixed_ok 7 (by decide)))
          ⟨1#1, 31#5, 4#5, 1024#12, 1#1⟩ w7_cf w7_enc
        rw [addSubImmU_of_atState (pc := bumpAllocPC entry 7) hSt] at rp
        exact ⟨t, hc, hel, rp⟩
    rw [setIfInBounds_31] at h; exact h
  have c8 : StepContract E 1 (bumpAllocPC entry 8) (bumpAllocPC entry 9)
      (atState s₀ (baG6 rel entry cur g0) sp0 (some (baFl7 rel entry cur g0 sp0)) V0)
      (atState s₀ (baG6 rel entry cur g0) sp0 (some (baFl7 rel entry cur g0 sp0)) V0) :=
    s1Bcond good det ⟨13#19, 8#4⟩
      (hcode 8 (by decide)) (hcode 9 (by decide))
      (continues_of_all bumpAlloc_fixed_ok 8 (by decide))
      (nonRaiser_of_all bumpAlloc_fixed_ok 8 (by decide))
      w8_cf w8_enc
      (by rw [ba_dest_8]; exact hoom)
      (subsImm_bhi_false _ (baG6 rel entry cur g0) sp0 (by simpa [baG6, baG5] using hcur))
      (ba_pc_succ entry 8)
  have c9 : StepContract E 1 (bumpAllocPC entry 9) (bumpAllocPC entry 10)
      (atState s₀ (baG6 rel entry cur g0) sp0 (some (baFl7 rel entry cur g0 sp0)) V0)
      (atState s₀ (baG9 rel entry cur g0) sp0 (some (baFl7 rel entry cur g0 sp0)) V0) :=
    s1RegKeep good det (hcode 9 (by decide)) (hcode 10 (by decide))
      (continues_of_all bumpAlloc_fixed_ok 9 (by decide)) (ba_pc_succ entry 9) fun s _ cur' hSt => by
        obtain ⟨t, hc, hel, rp⟩ := movz cur'.ready
          (regGuardOf cur' (continues_of_all bumpAlloc_fixed_ok 9 (by decide))
            (nonRaiser_of_all bumpAlloc_fixed_ok 9 (by decide)))
          ⟨1#1, 1#2, 64#16, 0#5⟩ w9_cf w9_enc w9_ok
        rw [gprVec_of_atState hSt, movz_4m_val (baG6 rel entry cur g0)] at rp
        exact ⟨t, hc, hel, rp⟩
  exact (((c5.seq c6).seq c7).seq c8).seq c9

private def baFl11 (rel : BumpAllocReloc) (entry cur : VA) (g0 : Vector (BitVec 64) 31) : BitVec 4 :=
  (AddSubShift.result true true ⟨1#1, 0#2, 2#5, 0#6, 0#5, 31#5⟩
    (IsaWitness.Release.Export.KitL1.onGpr (baG10 rel entry cur g0))).2

private theorem bumpAllocBody_10_15 {rel : BumpAllocReloc} {entry cur ret : VA}
    {s₀ : State} {g0 : Vector (BitVec 64) 31} {sp0 : BitVec 64} {V0 : Bytes}
    (good : (bumpAllocEnv rel entry cur ret).Safe)
    (hlow : entry.toNat + 84 < 2 ^ 55)
    (hcur : cur.toNat ≤ BumpArena.defaultCap)
    (hfit : cur.toNat + (baAlignedSz g0).toNat ≤ BumpArena.defaultCap) :
    StepContract (bumpAllocEnv rel entry cur ret) 5 (bumpAllocPC entry 10) (bumpAllocPC entry 15)
      (atState s₀ (baG9 rel entry cur g0) sp0 (some (baFl7 rel entry cur g0 sp0)) V0)
      (atState s₀ (baG14 rel entry cur g0) sp0 (some (baFl11 rel entry cur g0)) V0) := by
  let E := bumpAllocEnv rel entry cur ret
  have det : CodeDet E.code := bumpAllocCode_det rel entry hlow
  have hcode : ∀ i < 21, E.code (bumpAllocPC entry i) (bumpAllocWord rel i) :=
    fun i hi => ⟨i, hi, rfl, rfl⟩
  have hoom := ba_oom_low hlow
  have c10 : StepContract E 1 (bumpAllocPC entry 10) (bumpAllocPC entry 11)
      (atState s₀ (baG9 rel entry cur g0) sp0 (some (baFl7 rel entry cur g0 sp0)) V0)
      (atState s₀ (baG10 rel entry cur g0) sp0 (some (baFl7 rel entry cur g0 sp0)) V0) :=
    s1RegKeep good det (hcode 10 (by decide)) (hcode 11 (by decide))
      (continues_of_all bumpAlloc_fixed_ok 10 (by decide)) (ba_pc_succ entry 10) fun s _ cur' hSt => by
        obtain ⟨t, hc, hel, rp⟩ := subShift cur'.ready
          (regGuardOf cur' (continues_of_all bumpAlloc_fixed_ok 10 (by decide))
            (nonRaiser_of_all bumpAlloc_fixed_ok 10 (by decide)))
          ⟨1#1, 0#2, 4#5, 0#6, 0#5, 0#5⟩ w10_cf w10_enc w10_ok
        rw [gprVec_of_atState hSt, subShift_x0_x4_val (baG9 rel entry cur g0)] at rp
        have hg90 : (baG9 rel entry cur g0)[0] = arenaSizeBV := by simp [baG9]
        have hg94 : (baG9 rel entry cur g0)[4] = cur := by simp [baG9, baG6, baG5]
        rw [hg90, hg94] at rp; exact ⟨t, hc, hel, rp⟩
  have c11 : StepContract E 1 (bumpAllocPC entry 11) (bumpAllocPC entry 12)
      (atState s₀ (baG10 rel entry cur g0) sp0 (some (baFl7 rel entry cur g0 sp0)) V0)
      (atState s₀ (baG10 rel entry cur g0) sp0 (some (baFl11 rel entry cur g0)) V0) := by
    have h := s1RegFlags good det (s₀ := s₀) (g := baG10 rel entry cur g0) (sp := sp0) (fl := some (baFl7 rel entry cur g0 sp0)) (V := V0) (rd := 31) (fl' := baFl11 rel entry cur g0) (hcode 11 (by decide)) (hcode 12 (by decide))
      (continues_of_all bumpAlloc_fixed_ok 11 (by decide)) (ba_pc_succ entry 11) fun s _ cur' hSt => by
        obtain ⟨t, hc, hel, rp⟩ := subsShift cur'.ready
          (regGuardOf cur' (continues_of_all bumpAlloc_fixed_ok 11 (by decide))
            (nonRaiser_of_all bumpAlloc_fixed_ok 11 (by decide)))
          ⟨1#1, 0#2, 2#5, 0#6, 0#5, 31#5⟩ w11_cf w11_enc w11_ok
        rw [gprVec_of_atState hSt] at rp
        exact ⟨t, hc, hel, rp⟩
    rw [setIfInBounds_31] at h; exact h
  have c12 : StepContract E 1 (bumpAllocPC entry 12) (bumpAllocPC entry 13)
      (atState s₀ (baG10 rel entry cur g0) sp0 (some (baFl11 rel entry cur g0)) V0)
      (atState s₀ (baG10 rel entry cur g0) sp0 (some (baFl11 rel entry cur g0)) V0) := by
    have hfl11 : condHolds 3#4 (baFl11 rel entry cur g0) = false := by
      unfold baFl11
      apply subsShift_bcc_false
      have hg10_2 : (baG10 rel entry cur g0)[2] = baAlignedSz g0 := by simp only [baG10, baG9, baG6, Vector.getElem_setIfInBounds, show 0 ≠ 2 by decide, ↓reduceIte]
      have hg10_0 : (baG10 rel entry cur g0)[0] = arenaSizeBV - cur := by simp only [baG10, Vector.getElem_setIfInBounds, ↓reduceIte]
      rw [hg10_2, hg10_0]
      exact sub_defaultCap_le cur (baAlignedSz g0) hcur hfit
    exact s1Bcond good det ⟨9#19, 3#4⟩
      (hcode 12 (by decide)) (hcode 13 (by decide))
      (continues_of_all bumpAlloc_fixed_ok 12 (by decide))
      (nonRaiser_of_all bumpAlloc_fixed_ok 12 (by decide))
      w12_cf w12_enc
      (by rw [ba_dest_12]; exact hoom)
      hfl11 (ba_pc_succ entry 12)
  have c13 : StepContract E 1 (bumpAllocPC entry 13) (bumpAllocPC entry 14)
      (atState s₀ (baG10 rel entry cur g0) sp0 (some (baFl11 rel entry cur g0)) V0)
      (atState s₀ (baG13 rel entry cur g0) sp0 (some (baFl11 rel entry cur g0)) V0) :=
    s1RegKeep good det (hcode 13 (by decide)) (hcode 14 (by decide))
      (continues_of_ok rel.w13_ok) (ba_pc_succ entry 13) fun s atPC cur' _ => by
        obtain ⟨t, hc, hel, rp⟩ := adrp cur'.ready (regGuardOf cur' (continues_of_ok rel.w13_ok) rel.w13_nr)
          rel.arenaAdrp rel.w13_cf rfl
        rw [addrRelU_of_atState (g := baG10 rel entry cur g0) (sp := sp0) cur'.ready.el atPC,
            rel.arenaRd, addrRelU_indep] at rp
        exact ⟨t, hc, hel, rp⟩
  have c14 : StepContract E 1 (bumpAllocPC entry 14) (bumpAllocPC entry 15)
      (atState s₀ (baG13 rel entry cur g0) sp0 (some (baFl11 rel entry cur g0)) V0)
      (atState s₀ (baG14 rel entry cur g0) sp0 (some (baFl11 rel entry cur g0)) V0) :=
    s1RegKeep good det (hcode 14 (by decide)) (hcode 15 (by decide))
      (continues_of_ok rel.w14_ok) (ba_pc_succ entry 14) fun s _ cur' hSt => by
        obtain ⟨t, hc, hel, rp⟩ := addGpr cur'.ready (regGuardOf cur' (continues_of_ok rel.w14_ok) rel.w14_nr)
          ⟨1#1, 1#5, 1#5, rel.arenaOff, 0#1⟩ (by simp) rel.w14_cf rfl
        rw [addSubImmU_of_atState (pc := bumpAllocPC entry 14) hSt,
            addImm_gpr_val _ (baG13 rel entry cur g0) sp0 1#5 1#5 rel.arenaOff (by decide)] at rp
        have hg13_1 : (baG13 rel entry cur g0)[(1#5 : BitVec 5).toNat] = arenaPageAddr rel entry := by simp only [baG13, show (1#5 : BitVec 5).toNat = 1 by decide, Vector.getElem_setIfInBounds, ↓reduceIte]
        rw [hg13_1] at rp; exact ⟨t, hc, hel, rp⟩
  exact (((c10.seq c11).seq c12).seq c13).seq c14

private theorem bumpAllocBody_15_20 {rel : BumpAllocReloc} {entry cur ret : VA}
    {s₀ : State} {g0 : Vector (BitVec 64) 31} {sp0 : BitVec 64} {V0 : Bytes}
    (good : (bumpAllocEnv rel entry cur ret).Safe)
    (hlow : entry.toNat + 84 < 2 ^ 55)
    (hAlBump : Mem.Store.isAligned (bumpVarAddr rel entry) 8 = true)
    (hWrBump : WriteOK (bumpAllocEnv rel entry cur ret) s₀ (bumpVarAddr rel entry) 8)
    (hWrObj : WriteOK (bumpAllocEnv rel entry cur ret) s₀ (arenaBaseAddr rel entry + cur) 8)
    (hAlObj : Mem.Store.isAligned (arenaBaseAddr rel entry + cur) 8 = true) :
    StepContract (bumpAllocEnv rel entry cur ret) 5 (bumpAllocPC entry 15) (bumpAllocPC entry 20)
      (atState s₀ (baG14 rel entry cur g0) sp0 (some (baFl11 rel entry cur g0)) V0)
      (atState s₀ (baG18 rel entry cur g0) sp0 (some (baFl11 rel entry cur g0))
        (bumpAllocMem V0 (bumpVarAddr rel entry) (arenaBaseAddr rel entry + cur)
          (cur + baAlignedSz g0) (BumpArena.leanHeaderWord (baW0 g0)))) := by
  let E := bumpAllocEnv rel entry cur ret
  have det : CodeDet E.code := bumpAllocCode_det rel entry hlow
  have hcode : ∀ i < 21, E.code (bumpAllocPC entry i) (bumpAllocWord rel i) :=
    fun i hi => ⟨i, hi, rfl, rfl⟩
  have c15 : StepContract E 1 (bumpAllocPC entry 15) (bumpAllocPC entry 16)
      (atState s₀ (baG14 rel entry cur g0) sp0 (some (baFl11 rel entry cur g0)) V0)
      (atState s₀ (baG15 rel entry cur g0) sp0 (some (baFl11 rel entry cur g0)) V0) :=
    s1RegKeep good det (hcode 15 (by decide)) (hcode 16 (by decide))
      (continues_of_all bumpAlloc_fixed_ok 15 (by decide)) (ba_pc_succ entry 15) fun s _ cur' hSt => by
        obtain ⟨t, hc, hel, rp⟩ := addShift cur'.ready
          (regGuardOf cur' (continues_of_all bumpAlloc_fixed_ok 15 (by decide))
            (nonRaiser_of_all bumpAlloc_fixed_ok 15 (by decide)))
          ⟨1, 0, 4#5, 0, 2#5, 2#5⟩ w15_cf w15_enc w15_ok
        rw [gprVec_of_atState hSt, sumX (baG14 rel entry cur g0) 4#5 2#5 2#5 (by decide) (by decide)] at rp
        have hg14_2 : (baG14 rel entry cur g0)[(2#5 : BitVec 5).toNat] = baAlignedSz g0 := by simp only [baG14, baG13, baG10, baG9, baG6, show (2#5 : BitVec 5).toNat = 2 by decide, Vector.getElem_setIfInBounds, show 1 ≠ 2 by decide, show 0 ≠ 2 by decide, ↓reduceIte]
        have hg14_4 : (baG14 rel entry cur g0)[(4#5 : BitVec 5).toNat] = cur := by simp only [baG14, baG13, baG10, baG9, baG6, baG5, show (4#5 : BitVec 5).toNat = 4 by decide, Vector.getElem_setIfInBounds, show 1 ≠ 4 by decide, show 0 ≠ 4 by decide, show 2 ≠ 4 by decide, ↓reduceIte]
        rw [hg14_2, hg14_4] at rp; exact ⟨t, hc, hel, rp⟩
  have c16 : StepContract E 1 (bumpAllocPC entry 16) (bumpAllocPC entry 17)
      (atState s₀ (baG15 rel entry cur g0) sp0 (some (baFl11 rel entry cur g0)) V0)
      (atState s₀ (baG16 rel entry cur g0) sp0 (some (baFl11 rel entry cur g0)) V0) :=
    s1RegKeep good det (hcode 16 (by decide)) (hcode 17 (by decide))
      (continues_of_all bumpAlloc_fixed_ok 16 (by decide)) (ba_pc_succ entry 16) fun s _ cur' hSt => by
        obtain ⟨t, hc, hel, rp⟩ := addShift cur'.ready
          (regGuardOf cur' (continues_of_all bumpAlloc_fixed_ok 16 (by decide))
            (nonRaiser_of_all bumpAlloc_fixed_ok 16 (by decide)))
          ⟨1, 0, 1#5, 0, 4#5, 0#5⟩ w16_cf w16_enc w16_ok
        rw [gprVec_of_atState hSt, sumX (baG15 rel entry cur g0) 1#5 4#5 0#5 (by decide) (by decide)] at rp
        have hg15_4 : (baG15 rel entry cur g0)[(4#5 : BitVec 5).toNat] = cur := by simp only [baG15, baG14, baG13, baG10, baG9, baG6, baG5, show (4#5 : BitVec 5).toNat = 4 by decide, Vector.getElem_setIfInBounds, show 2 ≠ 4 by decide, show 1 ≠ 4 by decide, show 0 ≠ 4 by decide, ↓reduceIte]
        have hg15_1 : (baG15 rel entry cur g0)[(1#5 : BitVec 5).toNat] = arenaBaseAddr rel entry := by simp only [baG15, baG14, show (1#5 : BitVec 5).toNat = 1 by decide, Vector.getElem_setIfInBounds, show 2 ≠ 1 by decide, ↓reduceIte]
        rw [hg15_4, hg15_1] at rp; exact ⟨t, hc, hel, rp⟩
  let V1 := patch V0 (bumpVarAddr rel entry) 8 (leByte64 (cur + baAlignedSz g0))
  have c17 : StepContract E 1 (bumpAllocPC entry 17) (bumpAllocPC entry 18)
      (atState s₀ (baG16 rel entry cur g0) sp0 (some (baFl11 rel entry cur g0)) V0)
      (atState s₀ (baG16 rel entry cur g0) sp0 (some (baFl11 rel entry cur g0)) V1) := by
    have h5 : (baG16 rel entry cur g0)[5] = bumpPageAddr rel entry := by
      simp only [baG16, baG15, baG14, baG13, baG10, baG9, baG6, baG5, baG4, baG3, baG2, baG1,
        Vector.getElem_setIfInBounds, show 0 ≠ 5 by decide, show 1 ≠ 5 by decide,
        show 2 ≠ 5 by decide, show 3 ≠ 5 by decide, show 4 ≠ 5 by decide, ↓reduceIte]
    have haddr : baseOf (baG16 rel entry cur g0) sp0 5#5 + StrImmU.offset ⟨1#1, rel.bumpOff, 5#5, 2#5⟩ =
        bumpVarAddr rel entry := by
      rw [baseOf_lt _ _ 5#5 (by decide)]
      change (baG16 rel entry cur g0)[5] + StrImmU.offset ⟨1#1, rel.bumpOff, 5#5, 2#5⟩ = _
      rw [h5]; rfl
    have hg16_2 : (baG16 rel entry cur g0)[(2#5 : BitVec 5).toNat] = cur + baAlignedSz g0 := by
      simp only [show (2#5 : BitVec 5).toNat = 2 by decide, baG16, baG15,
        Vector.getElem_setIfInBounds, show 0 ≠ 2 by decide, ↓reduceIte]
      exact BitVec.add_comm _ _
    exact s1StrU64 good det (s₀ := s₀) (g := baG16 rel entry cur g0) (sp := sp0)
      (fl := some (baFl11 rel entry cur g0)) (V := V0) (b := bumpVarAddr rel entry)
      rel.bumpOff 5#5 2#5 (cur + baAlignedSz g0)
      (hcode 17 (by decide)) (hcode 18 (by decide))
      (continues_of_ok rel.w17_ok) rel.w17_nr (ba_pc_succ entry 17) rel.w17_cf rfl
      (by decide) hg16_2 haddr (by unfold stackOK; simp) hWrBump hAlBump
  have c18 : StepContract E 1 (bumpAllocPC entry 18) (bumpAllocPC entry 19)
      (atState s₀ (baG16 rel entry cur g0) sp0 (some (baFl11 rel entry cur g0)) V1)
      (atState s₀ (baG18 rel entry cur g0) sp0 (some (baFl11 rel entry cur g0)) V1) :=
    s1RegKeep good det (hcode 18 (by decide)) (hcode 19 (by decide))
      (continues_of_all bumpAlloc_fixed_ok 18 (by decide)) (ba_pc_succ entry 18) fun s _ cur' hSt => by
        obtain ⟨t, hc, hel, rp⟩ := ubfm cur'.ready
          (regGuardOf cur' (continues_of_all bumpAlloc_fixed_ok 18 (by decide))
            (nonRaiser_of_all bumpAlloc_fixed_ok 18 (by decide)))
          ⟨1#1, 1#1, 32#6, 15#6, 3#5, 3#5⟩ w18_cf w18_enc w18_nr w18_wf w18_hm
        have hg16_3 : (baG16 rel entry cur g0)[3] = baW0_64 g0 := by
          simp only [baG16, baG15, baG14, baG13, baG10, baG9, baG6, baG5, baG4, Vector.getElem_setIfInBounds, show 0 ≠ 3 by decide, show 2 ≠ 3 by decide, show 1 ≠ 3 by decide, show 4 ≠ 3 by decide, ↓reduceIte]
        rw [gprVec_of_atState hSt, ubfm_header_val (baG16 rel entry cur g0) (baW0 g0) hg16_3] at rp
        exact ⟨t, hc, hel, rp⟩
  let V2 := bumpAllocMem V0 (bumpVarAddr rel entry) (arenaBaseAddr rel entry + cur)
    (cur + baAlignedSz g0) (BumpArena.leanHeaderWord (baW0 g0))
  have c19 : StepContract E 1 (bumpAllocPC entry 19) (bumpAllocPC entry 20)
      (atState s₀ (baG18 rel entry cur g0) sp0 (some (baFl11 rel entry cur g0)) V1)
      (atState s₀ (baG18 rel entry cur g0) sp0 (some (baFl11 rel entry cur g0)) V2) := by
    have h0 : (baG18 rel entry cur g0)[0] = cur + arenaBaseAddr rel entry := by
      simp only [baG18, baG16, Vector.getElem_setIfInBounds, show 3 ≠ 0 by decide, ↓reduceIte]
    have haddr : baseOf (baG18 rel entry cur g0) sp0 0#5 + StrImmU.offset ⟨1#1, 0#12, 0#5, 3#5⟩ =
        arenaBaseAddr rel entry + cur := by
      rw [baseOf_lt _ _ 0#5 (by decide)]
      change (baG18 rel entry cur g0)[0] + StrImmU.offset ⟨1#1, 0#12, 0#5, 3#5⟩ = _
      rw [h0]
      have hoff : StrImmU.offset ⟨1#1, 0#12, 0#5, 3#5⟩ = 0#64 := by decide
      rw [hoff, BitVec.add_zero, BitVec.add_comm]
    have hg18_3 : (baG18 rel entry cur g0)[(3#5 : BitVec 5).toNat] = BumpArena.leanHeaderWord (baW0 g0) := by
      simp only [show (3#5 : BitVec 5).toNat = 3 by decide, baG18, Vector.getElem_setIfInBounds, ↓reduceIte]
    exact s1StrU64 good det (s₀ := s₀) (g := baG18 rel entry cur g0) (sp := sp0)
      (fl := some (baFl11 rel entry cur g0)) (V := V1) (b := arenaBaseAddr rel entry + cur)
      0#12 0#5 3#5 (BumpArena.leanHeaderWord (baW0 g0))
      (hcode 19 (by decide)) (hcode 20 (by decide))
      (continues_of_all bumpAlloc_fixed_ok 19 (by decide))
      (nonRaiser_of_all bumpAlloc_fixed_ok 19 (by decide))
      (ba_pc_succ entry 19) w19_cf w19_enc
      (by decide) hg18_3 haddr (by unfold stackOK; simp) hWrObj hAlObj
  exact (((c15.seq c16).seq c17).seq c18).seq c19

private theorem bumpAllocBody {rel : BumpAllocReloc} {entry cur ret : VA}
    {s₀ : State} {g0 : Vector (BitVec 64) 31} {sp0 : BitVec 64} {V0 : Bytes}
    (good : (bumpAllocEnv rel entry cur ret).Safe)
    (hlow : entry.toNat + 84 < 2 ^ 55)
    (hw0 : g0[0].extractLsb' 0 32 ≠ 0#32)
    (hcur : cur.toNat ≤ BumpArena.defaultCap)
    (hfit : cur.toNat + (((g0[0].extractLsb' 0 32).zeroExtend 64 + 15#64) &&& 0xfffffffffffffff0#64).toNat ≤
      BumpArena.defaultCap)
    (hReadBump : ReadOK s₀ V0 (bumpVarAddr rel entry) 8 cur)
    (hAlBump : Mem.Store.isAligned (bumpVarAddr rel entry) 8 = true)
    (hWrBump : WriteOK (bumpAllocEnv rel entry cur ret) s₀ (bumpVarAddr rel entry) 8)
    (hWrObj : WriteOK (bumpAllocEnv rel entry cur ret) s₀ (arenaBaseAddr rel entry + cur) 8)
    (hAlObj : Mem.Store.isAligned (arenaBaseAddr rel entry + cur) 8 = true) :
    ∃ flFinal, StepContract (bumpAllocEnv rel entry cur ret) 20 (bumpAllocPC entry 0) (bumpAllocPC entry 20)
      (atState s₀ g0 sp0 none V0)
      (atState s₀ (bumpAllocPostGpr rel entry cur g0) sp0 flFinal
        (bumpAllocMem V0 (bumpVarAddr rel entry) (arenaBaseAddr rel entry + cur)
          (cur + (((g0[0].extractLsb' 0 32).zeroExtend 64 + 15#64) &&& 0xfffffffffffffff0#64))
          (BumpArena.leanHeaderWord (g0[0].extractLsb' 0 32)))) :=
  ⟨some (baFl11 rel entry cur g0),
    ((bumpAllocBody_0_5 good hlow hw0).seq
     (bumpAllocBody_5_10 good hlow hcur hReadBump hAlBump)).seq
    ((bumpAllocBody_10_15 good hlow hcur hfit).seq
     (bumpAllocBody_15_20 good hlow hAlBump hWrBump hWrObj hAlObj))⟩

/-! ### 5. Admitted entry `XBA`, `BumpAllocProgress`, and bridge to `BumpArena` (Piece 1) -/

/-- Entry predicate for the 21-cycle fast path of `lean_alloc_small_object_core`
at arbitrary low `entry : VA` with relocation bundle `rel : BumpAllocReloc`. -/
structure XBA (r : LaunchRecord) (P : VA → Prop) (rel : BumpAllocReloc)
    (entry cur : VA) (k : LinuxK) (s : State) : Prop where
  env : Environment r P k s
  entryLow : entry.toNat + 84 < 2 ^ 55
  pc : s.regs._PC = entry
  retAligned : s.regs.gpr[30].toNat % 4 = 0
  retLow : s.regs.gpr[30].toNat + 4 ≤ 2 ^ 55
  retOutside : ∀ i < 21, bumpAllocPC entry i ≠ s.regs.gpr[30]
  codeClear : ∀ i < 21, ∀ j < 4,
    ¬ TagClosed (bumpAllocFoot (bumpVarAddr rel entry) (arenaBaseAddr rel entry + cur))
      (bumpAllocPC entry i + BitVec.ofNat 64 j)
  retClear : ∀ j < 4,
    ¬ TagClosed (bumpAllocFoot (bumpVarAddr rel entry) (arenaBaseAddr rel entry + cur))
      (s.regs.gpr[30] + BitVec.ofNat 64 j)
  ready : Ready s entry (bumpAllocWord rel 0)
  small : Small s
  btype : s.regs.PSTATE.BTYPE = 0#2
  sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)
  fetch : ∀ i < 21, FetchAt s (bumpAllocPC entry i) (bumpAllocWord rel i)
  -- Allocator fast-path preconditions:
  szNonZero : s.regs.gpr[0].extractLsb' 0 32 ≠ 0#32
  curLeCap : cur.toNat ≤ BumpArena.defaultCap
  fitsCap : cur.toNat +
    (((s.regs.gpr[0].extractLsb' 0 32).zeroExtend 64 + 15#64) &&& 0xfffffffffffffff0#64).toNat ≤
    BumpArena.defaultCap
  readBump : ReadOK s (el0ReadByte? (seeReset s)) (bumpVarAddr rel entry) 8 cur
  alBump : Mem.Store.isAligned (bumpVarAddr rel entry) 8 = true
  wrBump : WriteOK (bumpAllocEnv rel entry cur s.regs.gpr[30]) s (bumpVarAddr rel entry) 8
  wrObj : WriteOK (bumpAllocEnv rel entry cur s.regs.gpr[30]) s (arenaBaseAddr rel entry + cur) 8
  alObj : Mem.Store.isAligned (arenaBaseAddr rel entry + cur) 8 = true

/-- Machine-level postcondition of `lean_alloc_small_object_core` fast path. -/
def bumpAllocPost (r : LaunchRecord) (rel : BumpAllocReloc) (entry cur : VA)
    (k : LinuxK) (s t : State) : Prop :=
  let w0 := s.regs.gpr[0].extractLsb' 0 32
  let alignedSz := (w0.zeroExtend 64 + 15#64) &&& 0xfffffffffffffff0#64
  let bumpAddr := bumpVarAddr rel entry
  let va := arenaBaseAddr rel entry + cur
  t.regs.gpr[0] = va ∧
  (∀ i (hi : i < 31), 6 ≤ i → t.regs.gpr[i] = s.regs.gpr[i]) ∧
  t.regs.SP_EL0 = s.regs.SP_EL0 ∧
  (∀ q : VA, Untagged q →
    el0ReadByte? (seeReset t) q =
      bumpAllocMem (el0ReadByte? (seeReset s)) bumpAddr va (cur + alignedSz)
        (BumpArena.leanHeaderWord w0) q) ∧
  Callees.Continues (bumpAllocFoot bumpAddr va) s t ∧
  CertiFFI.Card.CardFrame r.os.space Low (TagClosed (bumpAllocFoot bumpAddr va)) 0 k
    (userSide s) k (userSide t)

/-- D2899 Lean Piece 3 contract: from every admitted entry at `entry`, 21
uninterrupted cycles return to `X30`, stay inside `[entry, entry + 84)`, write
only inside the 16-byte tag-closed footprint `[bumpAddr, bumpAddr+8) ∪ [va, va+8)`,
and establish `bumpAllocPost`. -/
def BumpAllocProgress : Prop :=
  ∀ r P rel entry cur k s, XBA r P rel entry cur k s →
    confined r.main 21 s.regs.gpr[30] (bumpAllocRegion entry)
      (fun _ => bumpAllocFoot (bumpVarAddr rel entry) (arenaBaseAddr rel entry + cur))
      (bumpAllocPost r rel entry cur k s) k s

private theorem XBA.envSafe {r : LaunchRecord} {P : VA → Prop} {rel : BumpAllocReloc}
    {entry cur : VA} {k : LinuxK} {s : State} (x : XBA r P rel entry cur k s) :
    (bumpAllocEnv rel entry cur s.regs.gpr[30]).Safe where
  region := by rintro p w ⟨i, hi, rfl, _⟩; exact ⟨i, hi, rfl⟩
  miss := by rintro p w ⟨i, hi, rfl, _⟩; exact x.retOutside i hi
  low := by
    rintro p w ⟨i, hi, rfl, _⟩
    simp only [bumpAllocPC, BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1 := x.entryLow
    have h0 : 4 * i % 2 ^ 64 = 4 * i := Nat.mod_eq_of_lt (by omega)
    have h2 : (entry.toNat + 4 * i) % 2 ^ 64 = entry.toNat + 4 * i :=
      Nat.mod_eq_of_lt (by omega)
    rw [h0, h2]
    omega
  clear := by rintro p w ⟨i, hi, rfl, _⟩ j hj; exact x.codeClear i hi j hj

/-- Proof of `BumpAllocProgress` for every parameterized relocation bundle `rel`
and entry address `entry`. -/
theorem bumpAllocProgress : BumpAllocProgress := by
  intro r P rel entry cur k s x
  let E := bumpAllocEnv rel entry cur s.regs.gpr[30]
  have good : E.Safe := x.envSafe
  have det : CodeDet E.code := bumpAllocCode_det rel entry x.entryLow
  have hAt0 : Region.At E (bumpAllocPC entry 0) s := by
    refine ⟨by simpa [bumpAllocPC] using x.pc, bumpAllocWord rel 0, ⟨0, by decide, rfl, rfl⟩,
      ⟨by simpa [bumpAllocPC] using x.ready, x.small, x.btype, x.sep, ?_⟩⟩
    rintro p w ⟨i, hi, rfl, rfl⟩
    exact x.fetch i hi
  have hSt0 : atState s s.regs.gpr s.regs.SP_EL0 none (el0ReadByte? (seeReset s)) s :=
    ⟨.refl _, rfl, rfl, trivial, fun _ _ => rfl⟩
  obtain ⟨flFinal, body⟩ := bumpAllocBody (rel := rel) (entry := entry) (cur := cur)
    (ret := s.regs.gpr[30]) (s₀ := s) (g0 := s.regs.gpr) (sp0 := s.regs.SP_EL0)
    (V0 := el0ReadByte? (seeReset s)) good x.entryLow x.szNonZero x.curLeCap x.fitsCap
    x.readBump x.alBump x.wrBump x.wrObj x.alObj
  obtain ⟨s20, run20, hAt20, hSt20⟩ := body s hAt0 hSt0
  have hlr : (bumpAllocPostGpr rel entry cur s.regs.gpr)[30] = E.ret :=
    bumpAllocPostGpr_kept rel entry cur s.regs.gpr 30 (by decide) (by decide)
  have site : RegionReturnSite E s := ⟨rfl, x.retAligned, x.retLow, x.retClear⟩
  obtain ⟨t, ret, hgpr, hsp, hview⟩ := finishRetLR good det
    ⟨20, by decide, rfl, rfl⟩ run20 hAt20 hSt20 site hlr
  obtain ⟨xs, ks, os, path, len, each, writes⟩ := ret.run.bounded r.main k
  have abi : AbiFrame s t := by
    refine ⟨fun i hi h19 => ?_, hsp, ret.el⟩
    rw [hgpr]
    exact bumpAllocPostGpr_kept rel entry cur s.regs.gpr i hi (Nat.le_trans (by decide : 6 ≤ 19) h19)
  have fr := ret.run.frame
  refine ⟨xs, ks, os, t, path, Nat.le_of_eq len, ⟨ret.el, ret.pc⟩,
    fun st mem => ⟨fun h => (each st mem).1 h.2, (each st mem).2⟩, ?_, writes⟩
  refine ⟨?_, fun i hi h6 => ?_, hsp, hview,
    ⟨abi, regionRunSys ret.run, ret.bt, ret.quiet, ret.resumes, ret.run.vec, ret.run.extra,
     ret.run.walk, ?_⟩,
    cardFrame x.env.level abi ret.run.extra fr⟩
  · rw [hgpr]; exact bumpAllocPostGpr_x0 rel entry cur s.regs.gpr
  · rw [hgpr]; exact bumpAllocPostGpr_kept rel entry cur s.regs.gpr i hi h6
  · intro q lo out
    rw [IsaWitness.Release.Export.SvebM1b.el0_seeReset, IsaWitness.Release.Export.SvebM1b.el0_seeReset]
    exact fr q lo out

/-- Bridge from the machine-level fast-path post-state to Piece 1's mathematical
`BumpArena.allocStep` and `BumpArena.ArenaInv`. -/
theorem bumpAlloc_matches_allocStep (rel : BumpAllocReloc) (entry : VA)
    (st : BumpArena.State) (live : List (Nat × Nat)) (w0 : BitVec 32)
    (hbase : st.base = arenaBaseAddr rel entry)
    (hcap : st.cap = BumpArena.defaultCap)
    (hinv : BumpArena.ArenaInv st live)
    (_hw0 : w0 ≠ 0#32)
    (hfit : st.bump + BumpArena.align16 w0.toNat ≤ BumpArena.defaultCap) :
    let cur := BitVec.ofNat 64 st.bump
    let alignedSz := (w0.zeroExtend 64 + 15#64) &&& 0xfffffffffffffff0#64
    ∃ s', BumpArena.allocStep st w0.toNat = some (arenaBaseAddr rel entry + cur, s') ∧
      cur + alignedSz = BitVec.ofNat 64 s'.bump ∧
      BumpArena.ArenaInv s' ((st.bump, BumpArena.align16 w0.toNat) :: live) := by
  have hcur_le : st.bump ≤ st.cap := hinv.bumpLeCap
  have hcap_lt : st.cap < 2 ^ 64 := by rw [hcap]; decide
  have hfit' : st.bump + BumpArena.align16 w0.toNat ≤ st.cap := by rw [hcap]; exact hfit
  have hstep : BumpArena.allocStep st w0.toNat =
      some (st.base + BitVec.ofNat 64 st.bump, { st with bump := st.bump + BumpArena.align16 w0.toNat }) := by
    simp [BumpArena.allocStep, hfit']
  refine ⟨{ st with bump := st.bump + BumpArena.align16 w0.toNat }, ?_, ?_, ?_⟩
  · rw [← hbase]; exact hstep
  · have hzero : w0.zeroExtend 64 = BitVec.ofNat 64 w0.toNat := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (Nat.lt_trans w0.isLt (by decide : 2 ^ 32 < 2 ^ 64))]
    rw [hzero, BumpArena.align16_bv64_eq w0.toNat w0.isLt]
    apply BitVec.eq_of_toNat_eq
    have hsum_lt : st.bump + BumpArena.align16 w0.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt hfit' hcap_lt
    have hcur_lt : st.bump < 2 ^ 64 := Nat.lt_of_le_of_lt hcur_le hcap_lt
    have hal_lt : BumpArena.align16 w0.toNat < 2 ^ 64 := by
      have := BumpArena.align16_lt_add w0.toNat; have := w0.isLt; omega
    simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur_lt,
          Nat.mod_eq_of_lt hal_lt, Nat.mod_eq_of_lt hsum_lt]
  · exact BumpArena.allocStep_preserves_inv hinv hstep

end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
end
