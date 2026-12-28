/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Scalar.InvSpill

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScInv
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScInvBlocks
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.SnapEval
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.SimStep
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.Math
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScMul (Disjoint64 patchLimbs4 patchStack48 ct_sc_mul_ret_contract)
open CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScSqrN
open CertiFFI.Math.Limbs4
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open SvebM1b
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

private theorem alloc (pc sp : W) (g : Regs) :
    (IsaWitness.Release.Export.KitL1.addSubImmU true ⟨1, 31, 31, 400, 0⟩ (snapRegs pc g sp 0#4)).1 = sp + (-400#64) := by
  have hop : IsaWitness.Release.Export.KitL1.op64U 31 (snapRegs pc g sp 0#4) = sp := by
    simp only [IsaWitness.Release.Export.KitL1.op64U, snapRegs, show ¬ (31 : BitVec 5).toNat < 31 by decide, ↓reduceDIte]
  unfold IsaWitness.Release.Export.KitL1.addSubImmU
  simp only [hop, AddSubImm.opnd2, AddSubImm.immOf, AddSubImm.cin]
  have h := (awc_sub64_cz sp (BitVec.setWidth 64 400#12)).1
  have h2 : sp - BitVec.setWidth 64 400#12 = sp + (-400#64) := by bv_omega
  exact h.trans h2

private theorem initial (s : State) (p : W) (V : Bytes) (a : ScLimbs)
    (h : Reads s V (slot p 3) a) : Bank s p V a.toNat [0,0,0,1,0,0,0,0,0,0,0] := by
  refine ⟨rfl, ?_⟩
  intro i hi hn
  have e : i = 3 := by
    have aux : ∀ j : Fin 11, ([0,0,0,1,0,0,0,0,0,0,0] : List Nat).getD j.val 0 ≠ 0 → j.val = 3 := by decide
    exact aux ⟨i, hi⟩ hn
  subst i
  refine ⟨a, h, ?_⟩
  change Power a.toNat 1 a
  exact ⟨by rw [Nat.pow_one], fun e => False.elim ((Nat.lt_irrefl 1) e)⟩

theorem prologue {E : Env} {s : State} {base mul sq p sp : W} (c : Code E base mul sq)
    (g : Regs) (fl : Option (BitVec 4)) (V : Bytes) (a : ScLimbs) (hp : sp + (-400#64) = p)
    (h : Budget E s p) (w : WriteOK E s (p + 368#64) 8)
    (dis : Disjoint64 (p + (-112#64)) 512 g[1] 32) (r : Reads s V g[1] a) :
    ∃ g₀ : Regs, g₀[19] = g[0] ∧ g₀[20] = p + 96#64 ∧
      (∀ (i : Nat) (hi : i < 31), 21 ≤ i → i ≤ 27 → g₀[i]'hi = g[i]'hi) ∧
      Contract E (pcAt base 0) (pcAt base 15) (atState s g sp fl V)
        (Live s p (savedBytes V p g a) g₀ a.toNat [0,0,2,1,0,0,0,0,0,0,0]) := by
  have b := own h
  have al := b.alignBits 0 (by decide)
  rw [BitVec.add_zero] at al
  have hsp : b0_sp_1 base g sp fl V a.d0 a.d1 a.d2 a.d3 = p := (alloc _ sp g).trans hp
  have addr3 : baseOf (b0_g_3 base g sp fl V a.d0 a.d1 a.d2 a.d3) (b0_sp_1 base g sp fl V a.d0 a.d1 a.d2 a.d3) 31#5 +
      LoadStore.StpOffset.offset ⟨1, 48, 19, 31, 20⟩ = p + 384#64 := by
    simp only [baseOf, show (31#5 : BitVec 5).toNat = 31 by decide, ↓reduceIte, hsp]
    rfl
  have addr6 : baseOf (b0_g_6 base g sp fl V a.d0 a.d1 a.d2 a.d3) (b0_sp_1 base g sp fl V a.d0 a.d1 a.d2 a.d3) 31#5 +
      LoadStore.StpOffset.offset ⟨1, 44, 30, 31, 29⟩ = p + 352#64 := by
    simp only [baseOf, show (31#5 : BitVec 5).toNat = 31 by decide, ↓reduceIte, hsp]
    rfl
  have addr9 : baseOf (b0_g_9 base g sp fl V a.d0 a.d1 a.d2 a.d3) (b0_sp_1 base g sp fl V a.d0 a.d1 a.d2 a.d3) 31#5 +
      LoadStore.StpOffset.offset ⟨1, 12, 9, 31, 8⟩ = p + 96#64 := by
    simp only [baseOf, show (31#5 : BitVec 5).toNat = 31 by decide, ↓reduceIte, hsp]
    rfl
  have addr12 : baseOf (b0_g_12 base g sp fl V a.d0 a.d1 a.d2 a.d3) (b0_sp_1 base g sp fl V a.d0 a.d1 a.d2 a.d3) 31#5 +
      LoadStore.StrImmU.offset ⟨1, 46, 31, 28⟩ = p + 368#64 := by
    simp only [baseOf, show (31#5 : BitVec 5).toNat = 31 by decide, ↓reduceIte, hsp]
    rfl
  have addr13 : baseOf (b0_g_12 base g sp fl V a.d0 a.d1 a.d2 a.d3) (b0_sp_1 base g sp fl V a.d0 a.d1 a.d2 a.d3) 31#5 +
      LoadStore.StpOffset.offset ⟨1, 14, 10, 31, 8⟩ = p + 112#64 := by
    simp only [baseOf, show (31#5 : BitVec 5).toNat = 31 by decide, ↓reduceIte, hsp]
    rfl
  have v3_20 : (b0_g_3 base g sp fl V a.d0 a.d1 a.d2 a.d3)[20] = g[20] := by
    unfold b0_g_3
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_2
    rw [gpr_set_ne (by decide) (by decide)]
    rw [gpr_set_ne (by decide) (by decide)]
  have v3_19 : (b0_g_3 base g sp fl V a.d0 a.d1 a.d2 a.d3)[19] = g[19] := by
    unfold b0_g_3
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_2
    rw [gpr_set_ne (by decide) (by decide)]
    rw [gpr_set_ne (by decide) (by decide)]
  have v6_29 : (b0_g_6 base g sp fl V a.d0 a.d1 a.d2 a.d3)[29] = g[29] := by
    unfold b0_g_6
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_5
    rw [show (LogicalShift.Orr.operands ⟨1, 0, 0, 0, 31, 19⟩).Rd.toNat = 19 by decide]
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_3
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_2
    rw [gpr_set_ne (by decide) (by decide)]
    rw [gpr_set_ne (by decide) (by decide)]
  have v6_30 : (b0_g_6 base g sp fl V a.d0 a.d1 a.d2 a.d3)[30] = g[30] := by
    unfold b0_g_6
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_5
    rw [show (LogicalShift.Orr.operands ⟨1, 0, 0, 0, 31, 19⟩).Rd.toNat = 19 by decide]
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_3
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_2
    rw [gpr_set_ne (by decide) (by decide)]
    rw [gpr_set_ne (by decide) (by decide)]
  have v9_8 : (b0_g_9 base g sp fl V a.d0 a.d1 a.d2 a.d3)[8] = a.d0 := by
    unfold b0_g_9
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_8
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_6
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_5
    rw [show (LogicalShift.Orr.operands ⟨1, 0, 0, 0, 31, 19⟩).Rd.toNat = 19 by decide]
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_3
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_2
    rw [gpr_set_ne (by decide) (by decide)]
    rw [gpr_set_eq (by decide)]
  have v9_9 : (b0_g_9 base g sp fl V a.d0 a.d1 a.d2 a.d3)[9] = a.d1 := by
    unfold b0_g_9
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_8
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_6
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_5
    rw [show (LogicalShift.Orr.operands ⟨1, 0, 0, 0, 31, 19⟩).Rd.toNat = 19 by decide]
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_3
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_2
    rw [gpr_set_eq (by decide)]
  have v9_1 : (b0_g_9 base g sp fl V a.d0 a.d1 a.d2 a.d3)[1] = g[1] := by
    unfold b0_g_9
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_8
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_6
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_5
    rw [show (LogicalShift.Orr.operands ⟨1, 0, 0, 0, 31, 19⟩).Rd.toNat = 19 by decide]
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_3
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_2
    rw [gpr_set_ne (by decide) (by decide)]
    rw [gpr_set_ne (by decide) (by decide)]
  have v12_28 : (b0_g_12 base g sp fl V a.d0 a.d1 a.d2 a.d3)[28] = g[28] := by
    unfold b0_g_12
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_11
    rw [gpr_set_ne (by decide) (by decide)]
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_9
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_8
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_6
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_5
    rw [show (LogicalShift.Orr.operands ⟨1, 0, 0, 0, 31, 19⟩).Rd.toNat = 19 by decide]
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_3
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_2
    rw [gpr_set_ne (by decide) (by decide)]
    rw [gpr_set_ne (by decide) (by decide)]
  have v12_8 : (b0_g_12 base g sp fl V a.d0 a.d1 a.d2 a.d3)[8] = a.d2 := by
    unfold b0_g_12
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_11
    rw [gpr_set_ne (by decide) (by decide)]
    rw [gpr_set_eq (by decide)]
  have v12_10 : (b0_g_12 base g sp fl V a.d0 a.d1 a.d2 a.d3)[10] = a.d3 := by
    unfold b0_g_12
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_11
    rw [gpr_set_eq (by decide)]
  have v12_0 : (b0_g_12 base g sp fl V a.d0 a.d1 a.d2 a.d3)[0] = slot p 2 := by
    unfold b0_g_12
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_11
    rw [gpr_set_ne (by decide) (by decide)]
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_9
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_8
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_6
    rw [gpr_set_eq (by decide)]
    rw [addSP, hsp]; rfl
  have v12_1 : (b0_g_12 base g sp fl V a.d0 a.d1 a.d2 a.d3)[1] = slot p 3 := by
    unfold b0_g_12
    rw [gpr_set_eq (by decide)]
    rw [addSP, hsp]; rfl
  have v12_2 : (b0_g_12 base g sp fl V a.d0 a.d1 a.d2 a.d3)[2] = slot p 3 := by
    unfold b0_g_12
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_11
    rw [gpr_set_ne (by decide) (by decide)]
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_9
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_8
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_6
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_5
    rw [show (LogicalShift.Orr.operands ⟨1, 0, 0, 0, 31, 19⟩).Rd.toNat = 19 by decide]
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_3
    rw [gpr_set_eq (by decide)]
    rw [addSP, hsp]; rfl
  have v12_20 : (b0_g_12 base g sp fl V a.d0 a.d1 a.d2 a.d3)[20] = p + 96#64 := by
    unfold b0_g_12
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_11
    rw [gpr_set_ne (by decide) (by decide)]
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_9
    rw [gpr_set_eq (by decide)]
    rw [addSP, hsp]; rfl
  have v12_19 : (b0_g_12 base g sp fl V a.d0 a.d1 a.d2 a.d3)[19] = g[0] := by
    unfold b0_g_12
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_11
    rw [gpr_set_ne (by decide) (by decide)]
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_9
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_8
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_6
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_5
    rw [show (LogicalShift.Orr.operands ⟨1, 0, 0, 0, 31, 19⟩).Rd.toNat = 19 by decide]
    rw [gpr_set_eq (by decide)]
    rw [orr64_mov_val _ _ _ (by decide)]
    unfold b0_g_3
    rw [gpr_set_ne (by decide) (by decide)]
    unfold b0_g_2
    rw [gpr_set_ne (by decide) (by decide)]
    rw [gpr_set_ne (by decide) (by decide)]
    rfl
  have low : b0_V_10 base g sp fl V a.d0 a.d1 a.d2 a.d3 = saveLow V p g a := by
    unfold b0_V_10 b0_V_7 b0_V_4
    rw [addr9, addr6, addr3]
    rw [storeData64_onGpr _ 8#5 (by decide),
        storeData64_onGpr _ 9#5 (by decide),
        storeData64_onGpr _ 29#5 (by decide),
        storeData64_onGpr _ 30#5 (by decide),
        storeData64_onGpr _ 20#5 (by decide),
        storeData64_onGpr _ 19#5 (by decide)]
    simp only [BitVec.toNat_ofNat, v9_8, v9_9, v6_29, v6_30, v3_20, v3_19]
    rfl
  have mem : b0_V_14 base g sp fl V a.d0 a.d1 a.d2 a.d3 = savedBytes V p g a := by
    unfold b0_V_14 b0_V_13
    rw [addr13, addr12, low, storeData64_onGpr _ 8#5 (by decide), storeData64_onGpr _ 10#5 (by decide)]
    rw [show LoadStore.StrImmU.dsz ⟨1, 46, 31, 28⟩ = 64 by decide, storeData64_onGpr _ 28#5 (by decide)]
    simp only [BitVec.toNat_ofNat, v12_8, v12_10, v12_28]
    rfl
  have ok : Block0Ok E s base g sp fl V a.d0 a.d1 a.d2 a.d3 := {
    hRead_1 := by
      rw [baseOf_gpr _ _ 1#5 (by decide), show LoadStore.LdpOffset.offset ⟨1,0,9,1,8⟩ = 0#64 by decide, BitVec.add_zero]
      exact r.lo
    hRead_10 := by
      rw [baseOf_gpr _ _ 1#5 (by decide), show LoadStore.LdpOffset.offset ⟨1,2,10,1,8⟩ = 16#64 by decide, low]
      simp only [BitVec.toNat_ofNat, v9_1]
      exact readHigh dis r
    hWr_3 := by rw [addr3]; exact b.writeNormal16 (k := 24) (by decide)
    hAl_3 := by rw [addr3]; exact b.align8_at 48
    hSp_3 := fun _ => by rw [hsp]; exact al
    hWr_6 := by rw [addr6]; exact b.writeNormal16 (k := 22) (by decide)
    hAl_6 := by rw [addr6]; exact b.align8_at 44
    hSp_6 := fun _ => by rw [hsp]; exact al
    hWr_9 := by rw [addr9]; exact b.writeNormal16 (k := 6) (by decide)
    hAl_9 := by rw [addr9]; exact b.align8_at 12
    hSp_9 := fun _ => by rw [hsp]; exact al
    hWr_12 := by rw [addr12]; exact w
    hAl_12 := by rw [addr12]; exact b.align8_at 46
    hSp_12 := fun _ => by rw [hsp]; exact al
    hWr_13 := by rw [addr13]; exact b.writeNormal16 (k := 7) (by decide)
    hAl_13 := by rw [addr13]; exact b.align8_at 14
    hSp_13 := fun _ => by rw [hsp]; exact al
  }
  have body := block0 E c.good c.det s base g sp fl V a.d0 a.d1 a.d2 a.d3 c.inv ok
  unfold block0_out atSnap at body
  rw [hsp, mem] at body
  refine ⟨b0_g_12 base g sp fl V a.d0 a.d1 a.d2 a.d3, v12_19, v12_20, ?_, ?_⟩
  · intro i hi lo hi'
    unfold b0_g_12 b0_g_11 b0_g_9 b0_g_8 b0_g_6 b0_g_5 b0_g_3 b0_g_2
    rw [show (LogicalShift.Orr.operands ⟨1, 0, 0, 0, 31, 19⟩).Rd.toNat = 19 by decide]
    rw [gpr_set_ne hi (by omega)]
    rw [gpr_set_ne hi (by omega)]
    rw [gpr_set_ne hi (by omega)]
    rw [gpr_set_ne hi (by omega)]
    rw [gpr_set_ne hi (by omega)]
    rw [gpr_set_ne hi (by omega)]
    rw [gpr_set_ne hi (by omega)]
    rw [gpr_set_ne hi (by omega)]
    rw [gpr_set_ne hi (by omega)]
    rw [gpr_set_ne hi (by omega)]
  · refine Contract.seq ?_ (mulCall (ks := [0,0,0,1,0,0,0,0,0,0,0]) (i := 0) (d := 2) (a := 3) (b := 3)
      c h (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    intro u hu st
    obtain ⟨n,t,run,atT,post⟩ := body u hu st
    exact ⟨n,t,run,atT,_,_,fl,fun _ _ _ _ => rfl,fun _ _ => rfl,
      initial s p _ a (savedReads (V := V) (g := g) h).2, v12_0, v12_1, v12_2, post⟩

end CertiFFI.Programs.Signer.Function.CTKernel.Scalar.CtScInv
end
