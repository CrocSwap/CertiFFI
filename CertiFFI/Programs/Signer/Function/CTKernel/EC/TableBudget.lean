/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.DoubleBudget
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.TableSelect

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.EC
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open OSWitness.Machine KitMem
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open Gen.CtTableSelectBlocks
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {E : Env} {s t : State} {p sp q : BitVec 64} {n : Nat}

theorem carryBudget (h : ByteBudget E s p n) (w : Walks (seeReset s) (seeReset t)) :
    ByteBudget E t p n :=
  ⟨h.toStackBudget.carry w, fun j hj => (h.byte j hj).carry w⟩

structure TableData (s : State) (p : BitVec 64) : Prop where
  low : p.toNat + 15 * 72 ≤ 2^55
  mem : ∀ k < 15, GeMemAt s (p + BitVec.ofNat 64 (72*k)) (ctGTableGeVal (k+1))
  read : ∀ k < 15, PointRead s (p + BitVec.ofNat 64 (72*k)) 72
  align : ∀ k < 15, Mem.Store.isAligned (p + BitVec.ofNat 64 (72*k) + 64#64) 8 = true
  normal : ∀ k < 15, ∀ j < 8, IsaWitness.Release.Export.ReadReadyView.NormalLeaf
    (seeReset s) (p + BitVec.ofNat 64 (72*k) + 64#64 + BitVec.ofNat 64 j)

theorem TableData.carry (h : TableData s p) (w : Walks (seeReset s) (seeReset t))
    (disj : DisjointRange p (15*72) (sp - BitVec.ofNat 64 n) n)
    (agree : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch sp n q) s t) :
    TableData t p := by
  refine ⟨h.low,?_,fun k hk => ⟨(h.read k hk).low,fun i hi =>
    ((h.read k hk).field i hi).carry w⟩,h.align,fun k hk j hj => w.normal (h.normal k hk j hj)⟩
  intro k hk
  have preserved : ∀ q, InRange (p + BitVec.ofNat 64 (72*k)) 72 q →
      Untagged q ∧ ¬ InStackScratch sp n q := by
    intro q hq
    have inside := inRange_sub (base := p) (total := 15*72) (off := 72*k) (len := 72) (by omega) hq
    exact ⟨untagged_of_inRange h.low inside,disj q inside⟩
  have hg := h.mem k hk
  exact ⟨feMemAt_of_memAgree_all hg.1 agree (fun _ hq => preserved _ (inRange_sub
      (off := 0) (len := 32) (total := 72) (by decide) (by simpa using hq))),
    feMemAt_of_memAgree_all hg.2.1 agree (fun _ hq => preserved _ (inRange_sub
      (off := 32) (len := 32) (total := 72) (by decide) hq)),
    word64At_of_memAgree_all hg.2.2 agree (fun _ hq => preserved _ (inRange_sub
      (off := 64) (len := 8) (total := 72) (by decide) hq))⟩

private theorem tableMove (h : ByteBudget E s (sp - 176#64) 176)
    (tbl : TableData s p) (sep : DisjointRange p (15*72) (sp - 176#64) 176)
    (w : Walks (seeReset s) (seeReset t)) (lr : ∃ x, E.code (gprAt t 30) x)
    (ht : t.regs.SP_EL0 = sp - 128#64) (k : Nat) (hk : k < 15) :
    GeCmovPre E 0 (CmovAccess E) (sp - 120#64) (p + BitVec.ofNat 64 (72*k)) t := by
  have win : StackWindow E s sp 128 48 := h.toStackBudget
  have b := carryBudget h w
  have bot : t.regs.SP_EL0 - 48#64 = sp - 176#64 := by rw [ht]; bv_omega
  have dst : sp - 120#64 = sp - 176#64 + 56#64 := by bv_omega
  have low := h.low
  have dl : (sp - 120#64).toNat + 72 ≤ 2^55 := by
    rw [dst,BitVec.toNat_add,show (56#64).toNat = 56 by decide]; omega
  have inside : ∀ q, InRange (sp - 120#64) 72 q → InRange (sp - 128#64) 128 q := by
    rw [show sp - 120#64 = sp - 128#64 + 8#64 by bv_omega]
    exact fun _ => inRange_sub (off := 8) (len := 72) (by decide)
  have outside : ∀ q, InRange (p + BitVec.ofNat 64 (72*k)) 72 q → ¬ InStackScratch sp 176 q :=
    fun q hq => sep q (inRange_sub (off := 72*k) (len := 72) (by omega) hq)
  have args : MoveBuffers E t (sp - 120#64) (p + BitVec.ofNat 64 (72*k)) 72 := by
    refine ⟨dl,(tbl.read k hk).low,Or.inl (fun q hq hq' =>
      outside q hq' (frame_subset_scratch sp 128 48 q (inside q hq))),?_,?_⟩
    · rintro i fit ⟨j,rfl⟩
      rw [dst,BitVec.add_assoc]
      have off : 56#64 + BitVec.ofNat 64 (32*j) = BitVec.ofNat 64 (8*(7+4*j)) := by
        rw [show 8*(7+4*j) = 56 + 32*j by omega,BitVec.ofNat_add]
      rw [off]
      exact fieldSlot b _ (by omega)
    · rintro i fit ⟨j,rfl⟩
      exact ((tbl.read k hk).field j fit).carry w
  have inf : sp - 120#64 + 64#64 = sp - 176#64 + 120#64 := by bv_omega
  apply geCmovBudget _ args _ _ _ _ (tbl.align k hk)
    (fun j hj => w.normal (tbl.normal k hk j hj)) lr
  · rw [bot]; simpa using b.slice 0 48 (by decide)
  · rw [ht]; exact fun q hq => win.separate (d := 48) (by decide) q (inside q hq)
  · rw [ht]; exact fun q hq hs => outside q hq (callee_subset_scratch sp 128 (d := 48)
      (depth := 48) (by decide) q hs)
  · rw [inf]; exact b.write 120 8 (by decide)
  · rw [inf]; exact b.align8_at 15

theorem tableBudget {base out : BitVec 64}
    (h : ByteBudget E s (s.regs.SP_EL0 - 176#64) 176)
    (tbl : TableData s p) (sep : DisjointRange p (15*72) (s.regs.SP_EL0 - 176#64) 176)
    (reloc : (b0_g_5 base s.regs.gpr s.regs.SP_EL0 none (el0ReadByte? (seeReset s)))[21] = p)
    (branch : (Table.destination (pcAt base 25) (⟨524278,1⟩ : Branch.BCond.Fields).imm19).toNat < 2^55)
    (low : out.toNat + 72 ≤ 2^55)
    (pairs : ∀ off ∈ ([0,16,32,56] : List Nat),
      WriteNormalOK E s (out + BitVec.ofNat 64 off) 16 ∧ Mem.Store.isAligned (out + BitVec.ofNat 64 off) 8 = true)
    (word : WriteOK E s (out + 48#64) 8 ∧ Mem.Store.isAligned (out + 48#64) 8 = true)
    (disj : DisjointRange out 72 (s.regs.SP_EL0 - 128#64) 128)
    (lr : ∃ x, E.code (gprAt s 30) x) :
    TableSelectPre E base p ctGTableGeVal 48 (GeCmovPre E 0 (CmovAccess E)) out s := by
  let sp := s.regs.SP_EL0
  have win : StackWindow E s sp 128 48 := h.toStackBudget
  have own : ByteBudget E s (sp - 128#64) 128 := by
    have sl := h.slice 3 128 (by decide)
    rwa [show s.regs.SP_EL0 - 176#64 + BitVec.ofNat 64 (16*3) = sp - 128#64 by dsimp [sp]; bv_omega] at sl
  have lo := own.low
  rw [BitVec.toNat_sub,show (128#64).toNat = 128 by decide] at lo
  refine ⟨reloc,rfl,tbl.mem,tbl.low,?_,?_,branch,?_,?_,?_,?_,
    ⟨(own.write 72 8 (by decide)).1,own.align8_at 9⟩,own.normal,low,pairs,word,
    disj,win.separate (d := 48) (by decide),?_,lr,frame_subset_scratch sp 128 48,?_⟩
  · exact fun q hq hs => sep q hq (frame_subset_scratch sp 128 48 q hs)
  · exact fun q hq hs => sep q hq (callee_subset_scratch sp 128 (depth := 48) (d := 48) (by decide) q hs)
  · simpa using own.alignBits 0 (by decide)
  · change 128 ≤ sp.toNat; omega
  · change sp.toNat ≤ 2^55; omega
  · intro off hoff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hoff
    obtain ⟨k,rfl⟩ : 8 ∣ off := by omega
    exact ⟨own.write _ _ (by omega),own.align8_at k⟩
  · intro t w mapped ht
    exact tableMove h tbl sep w mapped ht
  · exact callee_subset_scratch sp 128 (depth := 48) (d := 48) (by decide)

end CertiFFI.Programs.Signer.Function.CTKernel.EC
end
