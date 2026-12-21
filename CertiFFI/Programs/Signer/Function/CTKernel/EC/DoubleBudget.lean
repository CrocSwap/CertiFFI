/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.FieldAccess
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.GejDouble

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.EC
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open OSWitness.Machine KitMem
set_option autoImplicit false

variable {E : Env} {s t : State} {r a sp : BitVec 64} {d : Nat}

structure PointRead (s : State) (a : BitVec 64) (n : Nat) : Prop where
  low : a.toNat + n ≤ 2^55
  field : ∀ i, 32 * i + 32 ≤ n → FE.FeReadAccess s (a + BitVec.ofNat 64 (32 * i))

structure PointWrite (E : Env) (s : State) (r : BitVec 64) (n : Nat) : Prop where
  low : r.toNat + n ≤ 2^55
  write : ∀ k, 16 * k + 16 ≤ n → WriteNormalOK E s (r + BitVec.ofNat 64 (16 * k)) 16
  align : ∀ k, 16 * k + 16 ≤ n → Mem.Store.isAligned (r + BitVec.ofNat 64 (16 * k)) 8 = true

theorem PointRead.atCall {n frame depth : Nat} (rd : PointRead s a n)
    (sep : DisjointRange a n (sp - BitVec.ofNat 64 (frame+depth)) (frame+depth))
    (w : Walks (seeReset s) (seeReset t)) (ht : t.regs.SP_EL0 = sp - BitVec.ofNat 64 frame)
    (hd : d ≤ depth) (i : Nat) (fit : 32 * i + 32 ≤ n) :
    FieldSource t d (a + BitVec.ofNat 64 (32 * i)) := by
  apply externalSource (rd.field i fit) _ w ht hd
  rintro q ⟨j,hj,rfl⟩
  apply sep
  exact ⟨32 * i+j,by omega,by rw [BitVec.add_assoc,BitVec.ofNat_add]⟩

theorem doubleBudget (h : ByteBudget E s (s.regs.SP_EL0 - 304#64) 304)
    (rd : PointRead s a 96) (wr : PointWrite E s r 96)
    (hr : DisjointRange r 96 (s.regs.SP_EL0 - 224#64) 224)
    (ha : DisjointRange a 96 (s.regs.SP_EL0 - 304#64) 304)
    (lr : ∃ x, E.code (gprAt s 30) x) :
    GejDoublePre E fieldDepths (fieldPres E) r a s := by
  let sp := s.regs.SP_EL0
  have win : StackWindow E s sp 224 80 := h.toStackBudget
  have own : ByteBudget E s (sp - 224#64) 224 := by
    have sl := h.slice 5 224 (by decide)
    rwa [show s.regs.SP_EL0 - 304#64 + BitVec.ofNat 64 (16*5) = sp - 224#64 by dsimp [sp]; bv_omega] at sl
  have slot : ∀ {t : State} {d : Nat}, Walks (seeReset s) (seeReset t) →
      t.regs.SP_EL0 = sp - 224#64 → d ≤ 80 → ∀ k < 6, FieldTarget E t d (dblSlot sp k) :=
    fun w ht hd k hk => win.target own w ht hd k (by omega)
  have src : ∀ {t : State} {d : Nat}, Walks (seeReset s) (seeReset t) →
      t.regs.SP_EL0 = sp - 224#64 → d ≤ 80 → ∀ x,
      ((∃ m < 6, x = dblSlot sp m) ∨ x = a ∨ x = a + 32#64 ∨ x = a + 64#64) → FieldSource t d x := by
    intro t d w ht hd x hx
    have atArg := rd.atCall (frame := 224) (depth := 80) (sp := sp) ha w ht hd
    rcases hx with ⟨m,hm,rfl⟩|rfl|rfl|rfl
    · exact (slot w ht hd m hm).toFieldSource
    · simpa using atArg 0 (by decide)
    · exact atArg 1 (by decide)
    · exact atArg 2 (by decide)
  have lo := own.low
  rw [BitVec.toNat_sub,show (224#64).toNat = 224 by decide] at lo
  have top : s.regs.SP_EL0 - 16#64 = sp - 224#64 + 208#64 := by dsimp [sp]; bv_omega
  have prev : s.regs.SP_EL0 - 32#64 = sp - 224#64 + 192#64 := by dsimp [sp]; bv_omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,own.normal,wr.low,rd.low,
    fun k hk => wr.write k (by omega),fun k hk => wr.align k (by omega),hr,?_,?_,?_,
    ?_,?_,?_,?_,lr,frame_subset_scratch sp 224 80,?_⟩
  · simpa [sp] using own.alignBits 0 (by decide)
  · change 224 ≤ sp.toNat; omega
  · change sp.toNat ≤ 2^55; omega
  · rw [top]; exact own.write 208 16 (by decide)
  · rw [top]; exact own.align8_at 26
  · rw [prev]; exact own.write 192 16 (by decide)
  · rw [prev]; exact own.align8_at 24
  · exact fun q hq hs => ha q hq (frame_subset_scratch sp 224 80 q hs)
  · exact fun d hd q hq hs => ha q hq (callee_subset_scratch sp 224 (depth := 80) hd q hs)
  · exact fun _ hd => win.separate hd
  · intro t w mapped ht k hk x y hx hy
    have hd : 64 ≤ 80 := by decide
    exact ⟨⟨win.atCall w ht hd (by decide),mapped⟩,slot w ht hd k hk,
      src w ht hd x hx,src w ht hd y hy⟩
  · intro t w mapped ht k hk x hx
    have hd : 80 ≤ 80 := by decide
    exact ⟨⟨win.atCall w ht hd (by decide),mapped⟩,slot w ht hd k hk,
      src w ht hd x hx⟩
  · intro t w mapped ht k hk x y hx hy
    have hd : 16 ≤ 80 := by decide
    exact ⟨⟨win.atCall w ht hd (by decide),mapped⟩,slot w ht hd k hk,
      src w ht hd x hx,src w ht hd y hy⟩
  · intro t w mapped ht k hk x y hx hy
    have hd : 16 ≤ 80 := by decide
    exact ⟨⟨win.atCall w ht hd (by decide),mapped⟩,slot w ht hd k hk,
      src w ht hd x hx,src w ht hd y hy⟩
  · exact fun _ hd => callee_subset_scratch sp 224 (depth := 80) hd

end CertiFFI.Programs.Signer.Function.CTKernel.EC
end
