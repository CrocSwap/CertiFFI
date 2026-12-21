/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.PointSlots
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.GejAdd
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.GejAddGe

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.EC
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open OSWitness.Machine KitMem
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {E : Env} {s t : State} {r a b sp : BitVec 64} {n d : Nat}

private structure AddCall (E : Env) (sp : BitVec 64) (t : State) : Prop where
  budget : ByteBudget E t (sp - 976#64) 976
  ht : t.regs.SP_EL0 = sp - 672#64
  lr : ∃ x, E.code (gprAt t 30) x

private theorem addOwn (h : ByteBudget E s (sp - 976#64) 976) :
    ByteBudget E s (sp - 672#64) 672 :=
  upperBudget (sp := sp) (n := 976) (k := 19) (m := 672) h (by decide)

private theorem AddCall.stack (h : AddCall E sp t) :
    ByteBudget E t (t.regs.SP_EL0 - 304#64) 304 := by
  rw [h.ht,show sp - 672#64 - 304#64 = sp - 976#64 by bv_omega]
  simpa using h.budget.slice 0 304 (by decide)

private theorem AddCall.slot (h : AddCall E sp t) (hd : d ≤ 304) (k : Nat) (hk : k < 18) :
    FieldTarget E t d (addSlot sp k) := by
  have own := addOwn (sp := sp) h.budget
  have win : StackWindow E t sp 672 304 := h.budget.toStackBudget
  refine ⟨⟨?_,?_⟩,?_⟩
  · unfold addSlot
    rw [show 32*k = 8*(4*k) by omega]
    exact (fieldSlot own _ (by omega)).1
  · rw [h.ht]
    exact localOutside win (k := 32*k) (m := 32) (by omega) hd
  · unfold addSlot
    rw [show 32*k = 8*(4*k) by omega]
    exact (fieldSlot own _ (by omega)).2.toFeWriteAccess

private theorem AddCall.fieldCall (h : AddCall E sp t) (hd : d ≤ 304) (al : 16 ∣ 304-d) :
    FieldCall E d t := by
  have b : StackBudget E t (t.regs.SP_EL0 - BitVec.ofNat 64 304) (304 + 0) := h.stack.toStackBudget
  exact ⟨b.callee hd al,h.lr⟩

private theorem addOutside (ha : DisjointRange a n (sp - 976#64) 976) (hd : d ≤ 304) :
    DisjointRange a n (sp - 672#64 - BitVec.ofNat 64 d) d :=
  fun q hq hs => ha q hq (callee_subset_scratch sp 672 hd q hs)

private theorem addAbove (ha : DisjointRange a n (sp - 976#64) 976) :
    DisjointRange a n (sp - 672#64) 672 :=
  fun q hq hs => ha q hq (frame_subset_scratch sp 672 304 q hs)

private theorem AddCall.dbl (h : AddCall E sp t) (rd : PointRead t a 96)
    (ha : DisjointRange a 96 (sp - 976#64) 976) (k : Nat) (hk : k ≤ 3) :
    GejDoublePre E fieldDepths (fieldPres E) (addSlot sp k) a t := by
  have own := addOwn (sp := sp) h.budget
  have win : StackWindow E t sp 672 304 := h.budget.toStackBudget
  have dst : PointWrite E t (addSlot sp k) 96 := by
    unfold addSlot
    rw [show 32*k = 8*(4*k) by omega]
    exact (pointSlot own (by omega)).2
  apply doubleBudget h.stack rd dst _ _ h.lr
  · rw [h.ht]
    exact localOutside win (k := 32*k) (m := 96) (sub := 224) (by omega) (by decide)
  · rw [h.ht]
    exact addOutside (sp := sp) ha (d := 304) (by decide)

private theorem AddCall.move (h : AddCall E sp t) (rd : PointRead t a 96)
    (ha : DisjointRange a 96 (sp - 672#64 - 48#64) 48)
    (k : Nat) (hk : k ≤ 6) (sep : DisjointRange (addSlot sp k) 96 a 96) :
    GejCmovPre E 0 (CmovAccess E) (addSlot sp k) a t := by
  have own := addOwn (sp := sp) h.budget
  have win : StackWindow E t sp 672 304 := h.budget.toStackBudget
  have args : MoveBuffers E t (addSlot sp k) a 96 := by
    unfold addSlot at sep ⊢
    rw [show 32*k = 8*(4*k) by omega] at sep ⊢
    exact pointMove own (by omega) rd sep
  apply gejCmovBudget _ args _ _ h.lr
  · exact upperBudget (sp := t.regs.SP_EL0) (n := 304) (m := 48) (k := 16) h.stack (by decide)
  · rw [h.ht]
    exact localOutside win (k := 32*k) (m := 96) (sub := 48) (by omega) (by decide)
  · rwa [h.ht]

private theorem AddCall.externalMove (h : AddCall E sp t) (rd : PointRead t a 96)
    (ha : DisjointRange a 96 (sp - 976#64) 976) (k : Nat) (hk : k ≤ 6) :
    GejCmovPre E 0 (CmovAccess E) (addSlot sp k) a t :=
  h.move rd (addOutside (sp := sp) (d := 48) ha (by decide)) k hk
    (fun q hq hq' => addAbove (sp := sp) ha q hq' (inRange_sub (off := 32*k) (len := 96) (by omega) hq))

private theorem AddCall.localMove (h : AddCall E sp t) (k j : Nat) (hk : k ≤ 6) (hj : j+3 ≤ k) :
    GejCmovPre E 0 (CmovAccess E) (addSlot sp k) (addSlot sp j) t := by
  have own := addOwn (sp := sp) h.budget
  have win : StackWindow E t sp 672 304 := h.budget.toStackBudget
  apply h.move _ (localOutside win (k := 32*j) (m := 96) (sub := 48) (by omega) (by decide)) k hk
    (separateSlots _ (i := 32*k) (j := 32*j) (by omega) (by omega))
  rw [show 32*j = 8*(4*j) by omega]
  exact (pointSlot own (by omega)).1

private theorem AddCall.source (h : AddCall E sp t) (hd : d ≤ 304)
    (rd : PointRead t a n) (ha : DisjointRange a n (sp - 976#64) 976)
    (i : Nat) (fit : 32 * i + 32 ≤ n) :
    FieldSource t d (a + BitVec.ofNat 64 (32 * i)) := by
  refine ⟨rd.field i fit,?_⟩
  rw [h.ht]
  exact fun q hq => addOutside (sp := sp) ha hd q
    (inRange_sub (off := 32 * i) (len := 32) fit hq)

private theorem addSaved (h : ByteBudget E s (sp - 976#64) 976) :
    ByteBudget E s (sp - 96#64) 96 :=
  upperBudget (sp := sp) (n := 976) (k := 55) (m := 96) h (by decide)

private theorem addSavedPair (h : ByteBudget E s (sp - 96#64) 96)
    (off : Nat) (al : 8 ∣ off) (fit : off+16 ≤ 96) :
    WriteNormalOK E s (sp - 96#64 + BitVec.ofNat 64 off) 16 ∧
    Mem.Store.isAligned (sp - 96#64 + BitVec.ofNat 64 off) 8 = true := by
  obtain ⟨j,rfl⟩ := al
  exact ⟨h.write _ _ fit,h.align8_at j⟩

private theorem pointPairs (wr : PointWrite E s r 96) (off : Nat)
    (al : 16 ∣ off) (fit : off+16 ≤ 96) :
    WriteNormalOK E s (r + BitVec.ofNat 64 off) 16 ∧
    Mem.Store.isAligned (r + BitVec.ofNat 64 off) 8 = true := by
  obtain ⟨j,rfl⟩ := al
  exact ⟨wr.write j fit,wr.align j fit⟩

theorem gejAddBudget (h : ByteBudget E s (s.regs.SP_EL0 - 976#64) 976)
    (wr : PointWrite E s r 96) (ra : PointRead s a 96) (rb : PointRead s b 96)
    (hr : DisjointRange r 96 (s.regs.SP_EL0 - 976#64) 976)
    (ha : DisjointRange a 96 (s.regs.SP_EL0 - 976#64) 976)
    (hb : DisjointRange b 96 (s.regs.SP_EL0 - 976#64) 976)
    (lr : ∃ x, E.code (gprAt s 30) x) :
    GejAddPre E fieldDepths (fieldPres E) 304 48
      (GejDoublePre E fieldDepths (fieldPres E)) (GejCmovPre E 0 (CmovAccess E)) r a b s := by
  let sp := s.regs.SP_EL0
  have own := addOwn (sp := sp) h
  have save := addSaved (sp := sp) h
  have win : StackWindow E s sp 672 304 := h.toStackBudget
  have lo := own.low
  rw [BitVec.toNat_sub,show (672#64).toNat = 672 by decide] at lo
  have top := save.alignBits 6 (by decide)
  rw [show sp - 96#64 + BitVec.ofNat 64 (16*6) = sp by bv_omega] at top
  have w0 : WriteOK E s (sp - 96#64) 16 := by simpa using (save.write 0 16 (by decide)).1
  have w1 := (save.write 16 8 (by decide)).1
  have a1 := save.align8_at 2
  rw [show sp - 96#64 + BitVec.ofNat 64 16 = sp - 80#64 by bv_omega] at w1
  rw [show sp - 96#64 + BitVec.ofNat 64 (8*2) = sp - 80#64 by bv_omega] at a1
  have p32 := addSavedPair (sp := sp) save 32 (by decide) (by decide)
  rw [show sp - 96#64 + BitVec.ofNat 64 32 = sp - 64#64 by bv_omega] at p32
  have p48 := addSavedPair (sp := sp) save 48 (by decide) (by decide)
  rw [show sp - 96#64 + BitVec.ofNat 64 48 = sp - 48#64 by bv_omega] at p48
  have p64 := addSavedPair (sp := sp) save 64 (by decide) (by decide)
  rw [show sp - 96#64 + BitVec.ofNat 64 64 = sp - 32#64 by bv_omega] at p64
  have p80 := addSavedPair (sp := sp) save 80 (by decide) (by decide)
  rw [show sp - 96#64 + BitVec.ofNat 64 80 = sp - 16#64 by bv_omega] at p80
  refine ⟨top,?_,?_,?_,?_,w0,save.alignBot,w1,a1,p32.1,p32.2,p48.1,p48.2,p64.1,p64.2,p80.1,p80.2,
    own.normal,wr.low,ra.low,rb.low,fun k hk => wr.write k (by omega),fun k hk => wr.align k (by omega),
    addAbove (sp := sp) hr,addAbove (sp := sp) ha,addAbove (sp := sp) hb,
    fun d hd => addOutside (sp := sp) hr hd,fun d hd => addOutside (sp := sp) ha hd,
    fun d hd => addOutside (sp := sp) hb hd,fun d hd => win.separate hd,?_,lr,
    frame_subset_scratch sp 672 304,fun d hd => callee_subset_scratch sp 672 (depth := 304) hd⟩
  · simpa [sp] using save.alignBits 0 (by decide)
  · simpa [sp] using own.alignBits 0 (by decide)
  · change 672 ≤ sp.toNat; omega
  · change sp.toNat ≤ 2^55; omega
  · intro t w mapped ht
    have c : AddCall E sp t := ⟨carryBudget h w,ht,mapped⟩
    have src : ∀ d ≤ 304, ∀ x, ((∃ m < 18, x = addSlot sp m) ∨
        (x = a ∨ x = a + 32#64 ∨ x = a + 64#64) ∨ (x = b ∨ x = b + 32#64 ∨ x = b + 64#64)) → FieldSource t d x := by
      intro d hd x hx
      rcases hx with ⟨m,hm,rfl⟩|(rfl|rfl|rfl)|(rfl|rfl|rfl)
      · exact (c.slot hd m hm).toFieldSource
      · simpa using c.source hd (ra.carry w) ha 0 (by decide)
      · exact c.source hd (ra.carry w) ha 1 (by decide)
      · exact c.source hd (ra.carry w) ha 2 (by decide)
      · simpa using c.source hd (rb.carry w) hb 0 (by decide)
      · exact c.source hd (rb.carry w) hb 1 (by decide)
      · exact c.source hd (rb.carry w) hb 2 (by decide)
    refine ⟨?_,?_,?_,c.dbl (ra.carry w) ha 0 (by decide),
      c.localMove 3 0 (by decide) (by decide),c.externalMove (rb.carry w) hb 3 (by decide),
      c.externalMove (ra.carry w) ha 3 (by decide)⟩
    · rintro _ x ⟨k,hk,rfl⟩ hx
      exact ⟨c.fieldCall (d := 80) (by decide) (by decide),c.slot (d := 80) (by decide) k hk,
        src 80 (by decide) x hx⟩
    · rintro _ x y ⟨k,hk,rfl⟩ hx hy
      exact ⟨⟨c.fieldCall (d := 64) (by decide) (by decide),c.slot (d := 64) (by decide) k hk,
        src 64 (by decide) x hx,src 64 (by decide) y hy⟩,
        ⟨c.fieldCall (d := 16) (by decide) (by decide),c.slot (d := 16) (by decide) k hk,
        src 16 (by decide) x hx,src 16 (by decide) y hy⟩⟩
    · intro x hx
      refine ⟨c.fieldCall (d := 48) (by decide) (by decide),?_⟩
      exact src 48 (by decide) x hx

theorem gejAddGeBudget (h : ByteBudget E s (s.regs.SP_EL0 - 976#64) 976)
    (wr : PointWrite E s r 96) (ra : PointRead s a 96) (rb : PointRead s b 72)
    (bn : ∀ j < 72, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) (b + BitVec.ofNat 64 j))
    (ba : Mem.Store.isAligned (b + 64#64) 8 = true)
    (hr : DisjointRange r 96 (s.regs.SP_EL0 - 976#64) 976)
    (ha : DisjointRange a 96 (s.regs.SP_EL0 - 976#64) 976)
    (hb : DisjointRange b 72 (s.regs.SP_EL0 - 976#64) 976)
    (lr : ∃ x, E.code (gprAt s 30) x) :
    GejAddGePre E fieldDepths (fieldPres E) 304 48
      (GejDoublePre E fieldDepths (fieldPres E)) (GejCmovPre E 0 (CmovAccess E)) r a b s := by
  let sp := s.regs.SP_EL0
  have own := addOwn (sp := sp) h
  have save := addSaved (sp := sp) h
  have win : StackWindow E s sp 672 304 := h.toStackBudget
  have lo := own.low
  rw [BitVec.toNat_sub,show (672#64).toNat = 672 by decide] at lo
  have top := save.alignBits 6 (by decide)
  rw [show sp - 96#64 + BitVec.ofNat 64 (16*6) = sp by bv_omega] at top
  have w0 : WriteOK E s (sp - 96#64) 16 := by simpa using (save.write 0 16 (by decide)).1
  have w1 := (save.write 16 8 (by decide)).1
  have a1 := save.align8_at 2
  rw [show sp - 96#64 + BitVec.ofNat 64 16 = sp - 80#64 by bv_omega] at w1
  rw [show sp - 96#64 + BitVec.ofNat 64 (8*2) = sp - 80#64 by bv_omega] at a1
  refine ⟨top,?_,?_,?_,?_,⟨w0,save.alignBot⟩,⟨w1,a1⟩,?_,?_,
    own.normal,wr.low,ra.low,rb.low,bn,ba,?_,addAbove (sp := sp) hr,addAbove (sp := sp) ha,
    addAbove (sp := sp) hb,addOutside (sp := sp) ha (d := 304) (by decide),
    addOutside (sp := sp) hb (d := 304) (by decide),win.separate (d := 304) (by decide),?_,lr,
    frame_subset_scratch sp 672 304,fun d hd => callee_subset_scratch sp 672 (depth := 304) hd⟩
  · simpa [sp] using save.alignBits 0 (by decide)
  · simpa [sp] using own.alignBits 0 (by decide)
  · change 672 ≤ sp.toNat; omega
  · change sp.toNat ≤ 2^55; omega
  · intro off hoff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hoff
    exact addSavedPair (sp := sp) save off (by omega) (by omega)
  · intro off hoff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hoff
    obtain ⟨j,rfl⟩ : 8 ∣ off := by omega
    exact ⟨own.write _ _ (by omega),own.align8_at j⟩
  · intro off hoff
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hoff
    exact pointPairs wr off (by omega) (by omega)
  · intro t w mapped ht
    have c : AddCall E sp t := ⟨carryBudget h w,ht,mapped⟩
    have src : ∀ d ≤ 304, ∀ x, ((∃ m < 18, x = addSlot sp m) ∨
        x = a ∨ x = a + 32#64 ∨ x = a + 64#64 ∨ x = b ∨ x = b + 32#64) → FieldSource t d x := by
      intro d hd x hx
      rcases hx with ⟨m,hm,rfl⟩|rfl|rfl|rfl|rfl|rfl
      · exact (c.slot hd m hm).toFieldSource
      · simpa using c.source hd (ra.carry w) ha 0 (by decide)
      · exact c.source hd (ra.carry w) ha 1 (by decide)
      · exact c.source hd (ra.carry w) ha 2 (by decide)
      · simpa using c.source hd (rb.carry w) hb 0 (by decide)
      · exact c.source hd (rb.carry w) hb 1 (by decide)
    refine ⟨?_,?_,?_,c.dbl (ra.carry w) ha 3 (by decide),
      c.localMove 6 3 (by decide) (by decide),c.localMove 6 0 (by decide) (by decide),
      c.externalMove (ra.carry w) ha 6 (by decide)⟩
    · intro k hk x hx
      exact ⟨c.fieldCall (d := 80) (by decide) (by decide),c.slot (d := 80) (by decide) k hk,
        src 80 (by decide) x hx⟩
    · intro k hk x y hx hy
      exact ⟨⟨c.fieldCall (d := 64) (by decide) (by decide),c.slot (d := 64) (by decide) k hk,
        src 64 (by decide) x hx,src 64 (by decide) y hy⟩,
        ⟨c.fieldCall (d := 16) (by decide) (by decide),c.slot (d := 16) (by decide) k hk,
        src 16 (by decide) x hx,src 16 (by decide) y hy⟩⟩
    · intro x hx
      refine ⟨c.fieldCall (d := 48) (by decide) (by decide),?_⟩
      rcases hx with hm|hz
      · exact src 48 (by decide) x (.inl hm)
      · exact src 48 (by decide) x (.inr (.inr (.inr (.inl hz))))

end CertiFFI.Programs.Signer.Function.CTKernel.EC
end
