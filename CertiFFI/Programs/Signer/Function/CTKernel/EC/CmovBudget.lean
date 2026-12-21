/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.CmovLink
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.GeCmov
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.GejCmov
public import CertiFFI.Card.Walk.ByteBudget

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.EC
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open OSWitness.Machine KitMem
set_option autoImplicit false

variable {E : Env} {s t : State} {p r a : BitVec 64} {n : Nat}

/-- Byte-level permissions are needed for STR and for register pairs
straddling two 16-byte slots. -/
theorem fieldSlot (h : ByteBudget E s p n) (k : Nat) (fit : 8*k + 32 ≤ n) :
    FE.FeReadAccess s (p + BitVec.ofNat 64 (8*k)) ∧
    FE.FeWrite8Access E s (p + BitVec.ofNat 64 (8*k)) := by
  have al := h.align8_at k
  have low : (p + BitVec.ofNat 64 (8*k)).toNat + 32 ≤ 2^55 := by
    have := h.low
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine ⟨⟨(h.write _ _ fit).2,al,low⟩,⟨⟨?_,al,low,(h.write _ _ fit).1.2⟩,?_⟩⟩
  · intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact (h.write _ _ (by omega)).1.1
  · intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact (h.write _ _ (by omega)).1.1

structure MoveBuffers (E : Env) (s : State) (r a : BitVec 64) (n : Nat) : Prop where
  rLow : r.toNat + n ≤ 2^55
  aLow : a.toNat + n ≤ 2^55
  sep : DisjointRange r n a n ∨ r = a
  dst : ∀ i, i + 32 ≤ n → 32 ∣ i →
    FE.FeReadAccess s (r + BitVec.ofNat 64 i) ∧ FE.FeWrite8Access E s (r + BitVec.ofNat 64 i)
  src : ∀ i, i + 32 ≤ n → 32 ∣ i → FE.FeReadAccess s (a + BitVec.ofNat 64 i)

theorem MoveBuffers.slot (h : MoveBuffers E s r a n) (w : Walks (seeReset s) (seeReset t))
    (lr : ∃ x, E.code (gprAt t 30) x) (i : Nat) (fit : i + 32 ≤ n) (al : 32 ∣ i) :
    CmovAccess E (r + BitVec.ofNat 64 i) (a + BitVec.ofNat 64 i) t := by
  obtain ⟨rd,wr⟩ := h.dst i fit al
  refine ⟨rd.carry w,(h.src i fit al).carry w,wr.carry w,?_,lr⟩
  rcases h.sep with sep|rfl
  · right
    have := h.rLow
    have := h.aLow
    unfold FE.Disjoint32
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    by_cases le : r.toNat ≤ a.toNat
    · left
      apply Classical.byContradiction
      intro bad
      apply sep a ⟨a.toNat-r.toNat,by omega,?_⟩ ⟨0,by omega,by simp⟩
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    · right
      apply Classical.byContradiction
      intro bad
      apply sep r ⟨0,by omega,by simp⟩ ⟨r.toNat-a.toNat,by omega,?_⟩
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
  · exact Or.inl rfl

private theorem zeroRange (p q : BitVec 64) (m : Nat) : DisjointRange p m q 0 := by
  rintro _ _ ⟨i,hi,_⟩
  omega

private structure MoveFrame (E : Env) (s : State) : Prop where
  spAlign : (s.regs.SP_EL0 != ArmFull.Functions.Align_bits s.regs.SP_EL0 16) = false
  sp48Align : ((s.regs.SP_EL0 - 48#64) != ArmFull.Functions.Align_bits (s.regs.SP_EL0 - 48#64) 16) = false
  spGe48 : 48 ≤ s.regs.SP_EL0.toNat
  spLow : s.regs.SP_EL0.toNat ≤ 2 ^ 55
  wr0 : WriteOK E s (s.regs.SP_EL0 - 48#64) 16
  al0 : Mem.Store.isAligned (s.regs.SP_EL0 - 48#64) 16 = true
  wr1 : WriteOK E s (s.regs.SP_EL0 - 32#64) 8
  al1 : Mem.Store.isAligned (s.regs.SP_EL0 - 32#64) 8 = true
  wr4 : WriteNormalOK E s (s.regs.SP_EL0 - 16#64) 16
  al4 : Mem.Store.isAligned (s.regs.SP_EL0 - 16#64) 8 = true
  frameNormal : ∀ j < 48,
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s)
      (s.regs.SP_EL0 - 48#64 + BitVec.ofNat 64 j)

private theorem moveFrame (h : ByteBudget E s (s.regs.SP_EL0 - 48#64) 48) :
    MoveFrame E s := by
  have top : s.regs.SP_EL0 - 48#64 + BitVec.ofNat 64 (16*3) = s.regs.SP_EL0 := by bv_omega
  have one : s.regs.SP_EL0 - 48#64 + 16#64 = s.regs.SP_EL0 - 32#64 := by bv_omega
  have two : s.regs.SP_EL0 - 48#64 + 32#64 = s.regs.SP_EL0 - 16#64 := by bv_omega
  have lo := h.low
  rw [BitVec.toNat_sub, show (48#64).toNat = 48 by decide] at lo
  refine ⟨?_,?_,by omega,by omega,?_,h.alignBot,?_,?_,?_,?_,h.normal⟩
  · have htop := h.alignBits 3 (by decide)
    rwa [top] at htop
  · simpa using h.alignBits 0 (by decide)
  · simpa using (h.write 0 16 (by decide)).1
  · rw [← one]; exact (h.write 16 8 (by decide)).1
  · rw [← one]; exact h.align8_at 2
  · rw [← two]; exact h.write 32 16 (by decide)
  · rw [← two]; exact h.align8_at 4

theorem gejCmovBudget (h : ByteBudget E s (s.regs.SP_EL0 - 48#64) 48)
    (args : MoveBuffers E s r a 96)
    (hr : DisjointRange r 96 (s.regs.SP_EL0 - 48#64) 48)
    (ha : DisjointRange a 96 (s.regs.SP_EL0 - 48#64) 48)
    (lr : ∃ x, E.code (gprAt s 30) x) :
    GejCmovPre E 0 (CmovAccess E) r a s := by
  have f := moveFrame h
  refine ⟨f.spAlign,f.sp48Align,f.spGe48,f.spLow,f.wr0,f.al0,f.wr1,f.al1,f.wr4,f.al4,
    f.frameNormal,args.rLow,args.aLow,
    hr,ha,zeroRange _ _ _,zeroRange _ _ _,zeroRange _ _ _,args.sep,?_,lr,
    fun _ hq => hq,?_⟩
  · intro t w mapped _
    exact ⟨by simpa using args.slot w mapped 0 (by decide) (by decide),
      args.slot w mapped 32 (by decide) (by decide),args.slot w mapped 64 (by decide) (by decide)⟩
  · rintro q ⟨i,hi,_⟩
    omega


theorem geCmovBudget (h : ByteBudget E s (s.regs.SP_EL0 - 48#64) 48)
    (args : MoveBuffers E s r a 72)
    (hr : DisjointRange r 72 (s.regs.SP_EL0 - 48#64) 48)
    (ha : DisjointRange a 72 (s.regs.SP_EL0 - 48#64) 48)
    (inf : WriteNormalOK E s (r + 64#64) 8)
    (ral : Mem.Store.isAligned (r + 64#64) 8 = true)
    (aal : Mem.Store.isAligned (a + 64#64) 8 = true)
    (normal : ∀ j < 8, IsaWitness.Release.Export.ReadReadyView.NormalLeaf
      (seeReset s) (a + 64#64 + BitVec.ofNat 64 j))
    (lr : ∃ x, E.code (gprAt s 30) x) :
    GeCmovPre E 0 (CmovAccess E) r a s := by
  have f := moveFrame h
  refine ⟨f.spAlign,f.sp48Align,f.spGe48,f.spLow,f.wr0,f.al0,f.wr1,f.al1,f.wr4,f.al4,
    f.frameNormal,args.rLow,args.aLow,inf.1,ral,aal,inf.2,normal,
    hr,ha,zeroRange _ _ _,zeroRange _ _ _,zeroRange _ _ _,args.sep,?_,lr,
    fun _ hq => hq,?_⟩
  · intro t w mapped _
    exact ⟨by simpa using args.slot w mapped 0 (by decide) (by decide),
      args.slot w mapped 32 (by decide) (by decide)⟩
  · rintro q ⟨i,hi,_⟩
    omega

end CertiFFI.Programs.Signer.Function.CTKernel.EC
end
