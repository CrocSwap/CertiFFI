/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.AddBudget
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.Ecmult
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.EcmultGen

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.EC
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open OSWitness.Machine KitMem
set_option autoImplicit false
set_option maxHeartbeats 800000
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
variable {E : Env} {s t : State} {r a p k sp base : BitVec 64} {f : Nat}

abbrev doublePre (E : Env) := GejDoublePre E fieldDepths (fieldPres E)
abbrev movePre (E : Env) := GejCmovPre E 0 (CmovAccess E)
abbrev mixedPre (E : Env) :=
  GejAddGePre E fieldDepths (fieldPres E) 304 48 (doublePre E) (movePre E)

private theorem scalarAlign (h : FE.FeReadAccess s k) (off : Nat) (al : 8 ∣ off) :
    Mem.Store.isAligned (k + BitVec.ofNat 64 off) 8 = true := by
  have hal := h.align
  unfold Mem.Store.isAligned at hal ⊢
  simp only [beq_iff_eq] at hal ⊢
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h1 : 8 ∣ 2 ^ 64 := ⟨2 ^ 61, by decide⟩
  rw [Nat.mod_mod_of_dvd _ h1]
  omega

private theorem subStack (h : ByteBudget E s (sp - BitVec.ofNat 64 (f+976)) (f+976))
    (w : Walks (seeReset s) (seeReset t)) (ht : t.regs.SP_EL0 = sp - BitVec.ofNat 64 f) :
    ByteBudget E t (t.regs.SP_EL0 - 976#64) 976 := by
  rw [ht]
  simpa [BitVec.ofNat_add,← BitVec.sub_sub] using (carryBudget h w).slice 0 976 (by omega)

private theorem multDouble (h : ByteBudget E t (t.regs.SP_EL0 - 976#64) 976)
    (rd : PointRead t a 96) (wr : PointWrite E t a 96)
    (sep : DisjointRange a 96 (t.regs.SP_EL0 - 976#64) 976)
    (lr : ∃ x, E.code (gprAt t 30) x) : doublePre E a a t := by
  apply doubleBudget (upperBudget (sp := t.regs.SP_EL0) (n := 976) (k := 42) (m := 304) h (by decide)) rd wr _ _ lr
  · exact fun q hq hs => sep q hq (frame_subset_scratch t.regs.SP_EL0 224 752 q hs)
  · exact fun q hq hs => sep q hq (frame_subset_scratch t.regs.SP_EL0 304 672 q hs)

structure MultBranches (base : BitVec 64) : Prop where
  low : ∀ i ∈ ([32,49,66,83] : List Nat),
    (Table.destination (Gen.CtEcmultBlocks.pcAt base i) (⟨524274,1⟩ : Branch.BCond.Fields).imm19).toNat < 2^55

theorem ecmultBudget (h : ByteBudget E s (s.regs.SP_EL0 - 1232#64) 1232)
    (wr : PointWrite E s r 96) (rd : PointRead s p 72) (sc : FE.FeReadAccess s k)
    (pn : ∀ j < 72, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) (p + BitVec.ofNat 64 j))
    (pa : Mem.Store.isAligned (p + 64#64) 8 = true)
    (hr : DisjointRange r 96 (s.regs.SP_EL0 - 1232#64) 1232)
    (hp : DisjointRange p 72 (s.regs.SP_EL0 - 1232#64) 1232)
    (hk : DisjointRange k 32 (s.regs.SP_EL0 - 1232#64) 1232)
    (br : MultBranches base) (lr : ∃ x, E.code (gprAt s 30) x) :
    EcmultPre E base 304 976 48 (doublePre E) (mixedPre E) (movePre E) r p k s := by
  let sp := s.regs.SP_EL0
  have own := upperBudget (sp := sp) (n := 1232) (k := 61) (m := 256) h (by decide)
  have win : StackWindow E s sp 256 976 := h.toStackBudget
  have lo := own.low
  rw [BitVec.toNat_sub,BitVec.toNat_ofNat] at lo
  have above := frame_subset_scratch sp 256 976
  have below := callee_subset_scratch sp 256 (depth := 976) (d := 976) (by decide)
  refine ⟨?_,?_,?_,?_,wr.low,rd.low,sc.low,own.normal,sc.normal,?_,?_,
    fun q hq hs => hr q hq (above q hs),fun q hq hs => hp q hq (above q hs),
    fun q hq hs => hk q hq (above q hs),fun q hq hs => hp q hq (below q hs),
    fun q hq hs => hk q hq (below q hs),win.separate (d := 976) (by decide),
    br.low 32 (by decide),br.low 49 (by decide),br.low 66 (by decide),br.low 83 (by decide),
    ?_,lr,above,fun d hd => callee_subset_scratch sp 256 (depth := 976) hd⟩
  · simpa [sp] using own.alignBits 0 (by decide)
  · change 256 ≤ sp.toNat; omega
  · change sp.toNat ≤ 2^55; omega
  · intro off hof
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hof
    obtain ⟨j,rfl⟩ : 8 ∣ off := by omega
    exact ⟨own.write _ _ (by omega),own.align8_at j⟩
  · intro off hof
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hof
    exact scalarAlign sc off (by omega)
  · intro off hof
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hof
    obtain ⟨j,rfl⟩ : 16 ∣ off := by omega
    exact ⟨wr.write j (by omega),wr.align j (by omega)⟩
  · intro t w mapped ht
    have st := subStack (sp := sp) (f := 256) h w ht
    have fr := carryBudget own w
    have acc := pointSlot fr (k := 12) (m := 96) (by decide)
    have tmp := pointSlot fr (k := 0) (m := 96) (by decide)
    have sep := localOutside win (k := 96) (m := 96) (sub := 976) (by decide) (by decide)
    have z := localOutside win (k := 0) (m := 96) (sub := 976) (by decide) (by decide)
    rw [show s.regs.SP_EL0 - 160#64 = sp - 256#64 + BitVec.ofNat 64 (8*12) by unfold sp; bv_omega]
    refine ⟨multDouble st acc.1 acc.2 (by rw [ht]; exact sep) mapped,?_,?_⟩
    · apply gejAddGeBudget st (by simpa [sp] using tmp.2) acc.1 (rd.carry w)
        (fun j hj => w.normal (pn j hj)) pa _ _ _ mapped
      · rw [ht]; simpa [sp] using z
      · rw [ht]; exact sep
      · rw [ht]; exact fun q hq hs => hp q hq (below q hs)
    · have args := pointMove fr (k := 12) (by decide) tmp.1
        (separateSlots _ (i := 8*12) (j := 8*0) (by decide) (by decide))
      apply gejCmovBudget (upperBudget (sp := t.regs.SP_EL0) (n := 976) (k := 58) (m := 48) st (by decide))
        (by simpa [sp] using args) _ _ mapped
      · rw [ht]; exact localOutside win (k := 96) (m := 96) (sub := 48) (by decide) (by decide)
      · rw [ht]; simpa [sp] using localOutside win (k := 0) (m := 96) (sub := 48) (by decide) (by decide)

structure GenBranches (base : BitVec 64) : Prop where
  low : ∀ i ∈ ([38,63,88,113] : List Nat),
    (Table.destination (Gen.CtEcmultGenBlocks.pcAt base i) (⟨524266,1⟩ : Branch.BCond.Fields).imm19).toNat < 2^55

structure TableBinding (ts p : BitVec 64) : Prop where
  reloc : ∀ s : State, (Gen.CtTableSelectBlocks.b0_g_5 ts s.regs.gpr s.regs.SP_EL0 none
    (el0ReadByte? (seeReset s)))[21] = p
  branch : (Table.destination (Gen.CtTableSelectBlocks.pcAt ts 25)
    (⟨524278,1⟩ : Branch.BCond.Fields).imm19).toNat < 2^55

theorem ecmultGenBudget {ts : BitVec 64} (h : ByteBudget E s (s.regs.SP_EL0 - 1200#64) 1200)
    (wr : PointWrite E s r 96) (tbl : TableData s p) (sc : FE.FeReadAccess s k)
    (binding : TableBinding ts p)
    (hr : DisjointRange r 96 (s.regs.SP_EL0 - 1200#64) 1200)
    (hp : DisjointRange p (15*72) (s.regs.SP_EL0 - 1200#64) 1200)
    (hk : DisjointRange k 32 (s.regs.SP_EL0 - 1200#64) 1200)
    (br : GenBranches base) (lr : ∃ x, E.code (gprAt s 30) x) :
    EcmultGenPre E base 304 176 976 (doublePre E)
      (TableSelectPre E ts p ctGTableGeVal 48 (GeCmovPre E 0 (CmovAccess E))) (mixedPre E) r k s := by
  let sp := s.regs.SP_EL0
  have own := upperBudget (sp := sp) (n := 1200) (k := 61) (m := 224) h (by decide)
  have win : StackWindow E s sp 224 976 := h.toStackBudget
  have lo := own.low
  rw [BitVec.toNat_sub,BitVec.toNat_ofNat] at lo
  have above := frame_subset_scratch sp 224 976
  have below := callee_subset_scratch sp 224 (depth := 976) (d := 976) (by decide)
  refine ⟨?_,?_,?_,?_,wr.low,sc.low,own.normal,sc.normal,?_,?_,
    fun q hq hs => hr q hq (above q hs),
    fun q hq hs => hk q hq (above q hs),
    fun q hq hs => hk q hq (below q hs),win.separate (d := 976) (by decide),
    br.low 38 (by decide),br.low 63 (by decide),br.low 88 (by decide),br.low 113 (by decide),
    ?_,lr,above,fun d hd => callee_subset_scratch sp 224 (depth := 976) hd⟩
  · simpa [sp] using own.alignBits 0 (by decide)
  · change 224 ≤ sp.toNat; omega
  · change sp.toNat ≤ 2^55; omega
  · intro off hof
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hof
    obtain ⟨j,rfl⟩ : 8 ∣ off := by omega
    exact ⟨own.write _ _ (by omega),own.align8_at j⟩
  · intro off hof
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hof
    exact scalarAlign sc off (by omega)
  · intro off hof
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hof
    obtain ⟨j,rfl⟩ : 16 ∣ off := by omega
    exact ⟨wr.write j (by omega),wr.align j (by omega)⟩
  · intro t w mapped ht
    have st := subStack (sp := sp) (f := 224) h w ht
    have fr := carryBudget own w
    have acc := pointSlot fr (k := 10) (m := 96) (by decide)
    have tmp := pointSlot fr (k := 1) (m := 72) (by decide)
    have sep := localOutside win (k := 80) (m := 96) (sub := 976) (by decide) (by decide)
    have z := localOutside win (k := 8) (m := 72) (sub := 976) (by decide) (by decide)
    rw [show s.regs.SP_EL0 - 144#64 = sp - 224#64 + BitVec.ofNat 64 (8*10) by unfold sp; bv_omega,
        show s.regs.SP_EL0 - 216#64 = sp - 224#64 + BitVec.ofNat 64 (8*1) by unfold sp; bv_omega]
    refine ⟨multDouble st acc.1 acc.2 (by rw [ht]; exact sep) mapped,?_,?_⟩
    · intro agree
      have data := tbl.carry (sp := sp) (n := 1200) w hp agree
      apply tableBudget (upperBudget (sp := t.regs.SP_EL0) (n := 976) (k := 50) (m := 176) st (by decide))
        data _ (binding.reloc t) binding.branch tmp.1.low _ _ _ mapped
      · rw [ht]
        exact fun q hq hs => hp q hq (callee_subset_scratch sp 224 (depth := 976) (d := 176) (by decide) q hs)
      · intro off hof
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hof
        rw [BitVec.add_assoc,← BitVec.ofNat_add]
        obtain ⟨j,hj⟩ : 8 ∣ 8*1 + off := by omega
        rw [hj]
        exact ⟨fr.write _ _ (by omega),fr.align8_at j⟩
      · rw [BitVec.add_assoc]
        exact ⟨(fr.write 56 8 (by decide)).1,fr.align8_at 7⟩
      · rw [ht]; exact localOutside win (k := 8) (m := 72) (sub := 128) (by decide) (by decide)
    · apply gejAddGeBudget st acc.2 acc.1 tmp.1 _ _ _ _ _ mapped
      · intro j hj
        rw [BitVec.add_assoc,← BitVec.ofNat_add]
        exact fr.normal _ (by omega)
      · rw [BitVec.add_assoc]; exact fr.align8_at 9
      · rw [ht]; exact sep
      · rw [ht]; exact sep
      · rw [ht]; exact z

end CertiFFI.Programs.Signer.Function.CTKernel.EC
end
