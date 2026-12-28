/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.FE.Spec
public import CertiFFI.Card.Walk.RegionTemplates
public import CertiFFI.Card.Walk.PairOff
public import CertiFFI.Card.Walk.LoadImm
public import CertiFFI.Card.Walk.WriteU
public import CertiFFI.Card.Walk.LogicalImm
public import CertiFFI.Card.Walk.LogicalShift
public import CertiFFI.Card.Walk.SubShift
public import CertiFFI.Card.Walk.AddSub
public import CertiFFI.Card.Walk.Orr
public import CertiFFI.Card.Walk.Memory
public import CertiFFI.Card.Walk.Values
public import CertiFFI.Card.Walk.Immediate
public import CertiFFI.Card.Walk.Movk
public import CertiFFI.Card.Walk.MovnAdr
public import CertiFFI.Card.Walk.Adds
public import CertiFFI.Card.Walk.AddSubCarry
public import CertiFFI.Card.Walk.Csel
public import CertiFFI.Card.Walk.WritePair
public import CertiFFI.Card.Walk.StpPre
public import CertiFFI.Card.Walk.LdpPost
public import CertiFFI.Card.Walk.Bl
public import CertiFFI.Card.Walk.CalleeFrame

/-! Shared single-step `Region.Contract` lifters, memory-access predicates, and 64-bit
ALU evaluation lemmas for D2902/D2903 `ct_fe.c` walk proofs. -/

open IsaWitness.Release.Export.KitStore (storeVAB)
open IsaWitness.Release.Export.SvebM1b (pair16)
open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
open IsaWitness.Release.Export.KitMem (InFoot TagEq untag)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.FE
open CertiFFI.Card.Walk
open CertiFFI.Card.Walk.Region
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.KitMem
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Release.Export.KitStore (storeVAB)
open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Forms.Impl
open IsaWitness.Forms.Impl.Forms.LoadStore
open IsaWitness.Forms.Impl.LdstKit (dbytes loadVal storeData)
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

/-! ### 1. Deterministic code image helper -/

/-- Code image has at most one instruction word per address. -/
def CodeDet (E : Env) : Prop :=
  ∀ p w₁ w₂, E.code p w₁ → E.code p w₂ → w₁ = w₂

theorem cursor_of_mem {E : Env} {pc : BitVec 64} {w : BitVec 32} {s : State}
    (hdet : CodeDet E) (hAt : At E pc s) (hmem : E.code pc w) :
    Cursor E.code s pc w := by
  obtain ⟨_, w', hw', hcur⟩ := hAt
  cases hdet pc w' w hw' hmem
  exact hcur

/-! ### 2. Field-element memory access predicates & preservation -/

/-- Read access for a 32-byte `fe_t` buffer (8-byte aligned, low half, normal leaf). -/
structure FeReadAccess (s : State) (ptr : BitVec 64) : Prop where
  normal : ∀ i < 32, NormalLeaf (seeReset s) (ptr + BitVec.ofNat 64 i)
  align : IsaWitness.Std.Mem.Store.isAligned ptr 8 = true
  low : ptr.toNat + 32 ≤ 2 ^ 55

theorem FeReadAccess.carry {s t : State} {ptr : BitVec 64}
    (h : FeReadAccess s ptr) (w : Walks (seeReset s) (seeReset t)) :
    FeReadAccess t ptr :=
  ⟨fun i hi => w.normal (h.normal i hi), h.align, h.low⟩

/-- Write access for a 32-byte `fe_t` buffer (each 16B pair writable, 8B-aligned, in `E.writes`). -/
structure FeWriteAccess (E : Env) (s : State) (ptr : BitVec 64) : Prop where
  w16 : ∀ k < 2, StoreAccess s (ptr + BitVec.ofNat 64 (16 * k)) 16
  align : IsaWitness.Std.Mem.Store.isAligned ptr 8 = true
  low : ptr.toNat + 32 ≤ 2 ^ 55
  inW : ∀ q, InFoot ptr 32 q → TagClosed E.writes q

theorem FeWriteAccess.carry {E : Env} {s t : State} {ptr : BitVec 64}
    (h : FeWriteAccess E s ptr) (w : Walks (seeReset s) (seeReset t)) :
    FeWriteAccess E t ptr :=
  ⟨fun k hk => (h.w16 k hk).carry w, h.align, h.low, h.inW⟩

/-- 8-byte-granularity write access for a 32-byte `fe_t` buffer (for `STR`-based functions
`ct_fe_cmov` and `ct_fe_from_bytes`), extending `FeWriteAccess`. -/
structure FeWrite8Access (E : Env) (s : State) (ptr : BitVec 64) : Prop extends FeWriteAccess E s ptr where
  w8 : ∀ k < 4, StoreAccess s (ptr + BitVec.ofNat 64 (8 * k)) 8

theorem FeWrite8Access.carry {E : Env} {s t : State} {ptr : BitVec 64}
    (h : FeWrite8Access E s ptr) (w : Walks (seeReset s) (seeReset t)) :
    FeWrite8Access E t ptr :=
  ⟨h.toFeWriteAccess.carry w, fun k hk => (h.w8 k hk).carry w⟩

theorem inFoot_sub {ptr : BitVec 64} {off m n : Nat} (hm : off + m ≤ n)
    {q : BitVec 64} (hq : InFoot (ptr + BitVec.ofNat 64 off) m q) :
    InFoot ptr n q := by
  obtain ⟨j, hj, heq⟩ := hq
  refine ⟨off + j, by omega, ?_⟩
  simpa only [BitVec.add_assoc, BitVec.ofNat_add] using heq

theorem FeWrite8Access.inW8 {E : Env} {s : State} {ptr : BitVec 64}
    (h : FeWrite8Access E s ptr) {k : Nat} (hk : k < 4)
    {q : BitVec 64} (hq : InFoot (ptr + BitVec.ofNat 64 (8 * k)) 8 q) :
    TagClosed E.writes q :=
  h.inW q (inFoot_sub (by omega) hq)

/-! ### 3. `Word64At` memory read/write/frame bridges -/

theorem word64At_of_writePost {s t : State} {va v : BitVec 64}
    (r : WritePost s t va 8 v) : Word64At t va v :=
  r.bytes

theorem low_getLsbD55 {va : BitVec 64} {n j : Nat} (hlow : va.toNat + n ≤ 2 ^ 55) (hj : j < n) :
    (va + BitVec.ofNat 64 j).getLsbD 55 = false := by
  have hlt : (va + BitVec.ofNat 64 j).toNat < 2 ^ 55 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : j % 2 ^ 64 = j := Nat.mod_eq_of_lt (by omega)
    rw [this, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow hlt

theorem word64At_frame_of_noWrite {s t : State} {va v : BitVec 64}
    (hframe : ∀ q : BitVec 64, q.getLsbD 55 = false →
      el0ReadByte? t q = el0ReadByte? (seeReset s) q)
    (hlow : va.toNat + 8 ≤ 2 ^ 55) (hw : Word64At s va v) : Word64At t va v :=
  hw.mono fun j hj => by
    rw [hframe _ (low_getLsbD55 hlow hj), el0ReadByte_seeReset]

theorem word64At_frame_of_writePost {s t : State} {va va' v v' : BitVec 64}
    (r : WritePost s t va 8 v) (hlow : va'.toNat + 8 ≤ 2 ^ 55)
    (hdisj : ∀ j < 8, ¬ InFoot va 8 (va' + BitVec.ofNat 64 j))
    (hw : Word64At s va' v') : Word64At t va' v' :=
  hw.mono fun j hj => by
    rw [r.frame _ (low_getLsbD55 hlow hj) (hdisj j hj), el0ReadByte_seeReset]

theorem untag_eq_self_of_lt {a : BitVec 64} (ha : a.toNat < 2 ^ 55) : untag a = a := by
  unfold untag
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_and]
  by_cases h56 : i < 56
  · have hmask : (0x00ffffffffffffff#64 : BitVec 64)[i] = true := by
      have h1 : (0x00ffffffffffffff#64 : BitVec 64).toNat = 2 ^ 56 - 1 := by decide
      rw [BitVec.getElem_eq_testBit_toNat, h1, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true h56
    rw [hmask, Bool.and_true]
  · have hzero : a[i] = false := by
      rw [BitVec.getElem_eq_testBit_toNat]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [hzero, Bool.false_and]

theorem tagEq_low_toNat {a b : BitVec 64} (ha : a.toNat < 2 ^ 55) (hb : b.toNat < 2 ^ 55)
    (h : TagEq a b) : a.toNat = b.toNat := by
  unfold TagEq at h
  rw [untag_eq_self_of_lt ha, untag_eq_self_of_lt hb] at h
  exact congrArg BitVec.toNat h

theorem disjoint_foot8_of_ne_limb {ptr : BitVec 64} (hlow : ptr.toNat + 32 ≤ 2 ^ 55)
    {k₁ k₂ : Nat} (hk₁ : k₁ < 4) (hk₂ : k₂ < 4) (hne : k₁ ≠ k₂) :
    ∀ j < 8, ¬ InFoot (ptr + BitVec.ofNat 64 (8 * k₁)) 8
      (ptr + BitVec.ofNat 64 (8 * k₂) + BitVec.ofNat 64 j) := by
  intro j hj ⟨i, hi, heq⟩
  have ha : (ptr + BitVec.ofNat 64 (8 * k₂) + BitVec.ofNat 64 j).toNat < 2 ^ 55 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hb : (ptr + BitVec.ofNat 64 (8 * k₁) + BitVec.ofNat 64 i).toNat < 2 ^ 55 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hnat := tagEq_low_toNat ha hb heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
  omega

theorem isAligned_add8 {ptr : BitVec 64} (hal : IsaWitness.Std.Mem.Store.isAligned ptr 8 = true)
    (k : Nat) : IsaWitness.Std.Mem.Store.isAligned (ptr + BitVec.ofNat 64 (8 * k)) 8 = true := by
  unfold IsaWitness.Std.Mem.Store.isAligned at hal ⊢
  simp only [beq_iff_eq] at hal ⊢
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h64 : (ptr.toNat + (8 * k) % 2 ^ 64) % 2 ^ 64 % 8 = (ptr.toNat + 8 * k) % 8 := by
    have h1 : 8 ∣ 2 ^ 64 := ⟨2 ^ 61, by decide⟩
    rw [Nat.mod_mod_of_dvd _ h1]
    omega
  rw [h64]; omega

/-- Construct `LineCert.LdpView` from two adjacent `Word64At` limbs. -/
theorem ldpView_of_word64At {s : State} {va lo hi : BitVec 64}
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s))
    (hlo : Word64At s va lo) (hhi : Word64At s (va + 8#64) hi)
    (hnorm : ∀ i < 16, NormalLeaf (seeReset s) (va + BitVec.ofNat 64 i))
    (hlow : va.toNat + 16 ≤ 2 ^ 55) :
    LineCert.LdpView va lo hi (seeReset s) := by
  refine ⟨sep, ?_, hnorm, hlow⟩
  intro i hi16
  rw [el0ReadByte_seeReset]
  by_cases hlt : i < 8
  · have h1 := hlo i hlt
    rw [h1]; congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro b
    simp only [pair16, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
    by_cases hb : b < 8
    · have hlt64 : 8 * i + b < 64 := by omega
      simp [hb, hlt64]
    · simp [hb]
  · have h2 := hhi (i - 8) (by omega)
    have haddr : va + BitVec.ofNat 64 i = va + 8#64 + BitVec.ofNat 64 (i - 8) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [haddr, h2]; congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro b
    simp only [pair16, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
    by_cases hb : b < 8
    · have hge64 : ¬ (8 * i + b < 64) := by omega
      have hidx : 8 * i + b - 64 = 8 * (i - 8) + b := by omega
      simp [hb, hge64, hidx]
    · simp [hb]

/-! ### 4. 64-bit ALU & load/store value simplification lemmas -/

theorem gprVec_projRegs_bv (s : State) (r : BitVec 5) (i : Nat) (hi : i < 31) (h : r.toNat = i) :
    (IsaWitness.Release.Export.KitL1.gprVec (projRegs s))[r.toNat] = s.regs.gpr[i] := by
  subst h; simp [IsaWitness.Release.Export.KitL1.gprVec, projRegs]

theorem andX_val (g : Vector (BitVec 64) 31) (rm rn rd : BitVec 5)
    (lm : rm.toNat < 31) (ln : rn.toNat < 31) :
    (IsaWitness.Forms.Impl.Forms.LogicalShift.result .LogicalOp_AND false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.And.operands ⟨1, 0, rm, 0, rn, rd⟩)
      (IsaWitness.Release.Export.KitL1.onGpr g)).1 =
      g[rn.toNat] &&& g[rm.toNat] := by
  change (IsaWitness.Release.Export.KitL1.rd64G rn g &&& (IsaWitness.Release.Export.KitL1.rd64G rm g <<< (0 : Nat))) = _
  rw [BitVec.shiftLeft_zero]
  simp only [IsaWitness.Release.Export.KitL1.rd64G, ite_eq_right (Nat.ne_of_lt ln), ite_eq_right (Nat.ne_of_lt lm),
    Vector.getElem?_eq_getElem ln, Vector.getElem?_eq_getElem lm, Option.getD_some]

theorem orrX_val (g : Vector (BitVec 64) 31) (rm rn rd : BitVec 5)
    (lm : rm.toNat < 31) (ln : rn.toNat < 31) :
    (IsaWitness.Forms.Impl.Forms.LogicalShift.result .LogicalOp_ORR false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands ⟨1, 0, rm, 0, rn, rd⟩)
      (IsaWitness.Release.Export.KitL1.onGpr g)).1 =
      g[rn.toNat] ||| g[rm.toNat] := by
  change (IsaWitness.Release.Export.KitL1.rd64G rn g ||| (IsaWitness.Release.Export.KitL1.rd64G rm g <<< (0 : Nat))) = _
  rw [BitVec.shiftLeft_zero]
  simp only [IsaWitness.Release.Export.KitL1.rd64G, ite_eq_right (Nat.ne_of_lt ln), ite_eq_right (Nat.ne_of_lt lm),
    Vector.getElem?_eq_getElem ln, Vector.getElem?_eq_getElem lm, Option.getD_some]

theorem negX_val (g : Vector (BitVec 64) 31) (rm rd : BitVec 5)
    (lm : rm.toNat < 31) :
    (IsaWitness.Forms.Impl.Forms.AddSubShift.result false true ⟨1, 0, rm, 0, 31, rd⟩
      (IsaWitness.Release.Export.KitL1.onGpr g)).1 =
      0#64 - g[rm.toNat] := by
  change (AddWithCarry (IsaWitness.Release.Export.KitL1.rd64G 31 g)
    (IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2 true (IsaWitness.Release.Export.KitL1.rd64G rm g <<< (0 : Nat)))
    (IsaWitness.Forms.Impl.Forms.AddSubImm.cin true)).1 = _
  rw [IsaWitness.Release.Export.KitL1.awc_sub64, BitVec.shiftLeft_zero]
  simp only [IsaWitness.Release.Export.KitL1.rd64G, ite_eq_right (Nat.ne_of_lt lm),
    Vector.getElem?_eq_getElem lm, Option.getD_some]
  rfl

theorem subImmX_val (s : State) (rd rn : BitVec 5) (imm : BitVec 12)
    (i : Nat) (hi : i < 31) (h : rn.toNat = i) :
    (IsaWitness.Release.Export.KitL1.addSubImmU true ⟨1, rd, rn, imm, 0⟩ (projRegs s)).1 =
      s.regs.gpr[i] - imm.setWidth 64 := by
  have ln : rn.toNat < 31 := h ▸ hi
  unfold IsaWitness.Release.Export.KitL1.addSubImmU IsaWitness.Release.Export.KitL1.op64U IsaWitness.Forms.Impl.Forms.AddSubImm.immOf
  simp only [dite_eq_left ln, IsaWitness.Release.Export.KitL1.awc_sub64, projRegs]
  subst h; rfl

theorem addImmX_val (s : State) (rd rn : BitVec 5) (imm : BitVec 12)
    (ln : rn.toNat < 31) :
    (IsaWitness.Release.Export.KitL1.addSubImmU false ⟨1, rd, rn, imm, 0⟩ (projRegs s)).1 =
      s.regs.gpr[rn.toNat] + imm.setWidth 64 := by
  unfold IsaWitness.Release.Export.KitL1.addSubImmU IsaWitness.Release.Export.KitL1.op64U IsaWitness.Forms.Impl.Forms.AddSubImm.immOf
  simp only [dite_eq_left ln, IsaWitness.Release.Export.KitL1.awc_add64, projRegs]
  rfl

/-! ### 5. Single-step `Region.Contract` lifters -/

/-- Lift any `RegPost`-producing step into a 1-step `Region.Contract`. -/
theorem step_reg_contract {E : Env} (good : E.Safe) (hdet : CodeDet E)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32} {P Q : State → Prop}
    (mem : E.code pc w) (nextMem : E.code nextPC nextW)
    (hw : Continues w) (hpc : pc + 4#64 = nextPC)
    (hstep : ∀ s, At E pc s → Cursor E.code s pc w → P s →
      ∃ d v fl t, RegPost s t w d v fl ∧ (Walks (seeReset s) (seeReset t) → Q t)) :
    Contract E pc nextPC P Q := by
  refine Contract.ofSingle fun s hAt hP => ?_
  have cur := cursor_of_mem hdet hAt mem
  obtain ⟨d, v, fl, t, r, hQ⟩ := hstep s hAt cur hP
  have hp : t.regs._PC = nextPC := r.out.1.trans (by rw [hAt.1, hpc])
  obtain ⟨hrun, hAt'⟩ := stepReg good mem nextMem hAt.1 cur hw r hp
  exact ⟨t, hrun, hAt', hQ hrun.walk⟩

/-- Lift a 64-bit `LDP` (`PairOff.pairOff`) into a 1-step `Region.Contract`. -/
theorem step_ldp_contract {E : Env} (good : E.Safe) (hdet : CodeDet E)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32} {P Q : State → Prop}
    (mem : E.code pc w) (nextMem : E.code nextPC nextW)
    (hw : Continues w) (hpc : pc + 4#64 = nextPC)
    (x : LdpOffset.Fields)
    (hstep : ∀ s, At E pc s → Cursor E.code s pc w → P s →
      ∃ lo hi, PairGuard s w x lo hi ∧
        ∀ t, PairResult s t x lo hi → Walks (seeReset s) (seeReset t) → Q t) :
    Contract E pc nextPC P Q := by
  refine Contract.ofSingle fun s hAt hP => ?_
  have cur := cursor_of_mem hdet hAt mem
  obtain ⟨lo, hi, g, hQ⟩ := hstep s hAt cur hP
  obtain ⟨t, _, _, r⟩ := pairOff cur.ready g
  have hp : t.regs._PC = nextPC := r.pc.trans (by rw [hAt.1, hpc])
  obtain ⟨hrun, hAt'⟩ := stepNoWrite good mem nextMem hAt.1 cur hw r.cycle hp r.extra r.vec r.frame
  exact ⟨t, hrun, hAt', hQ t r hrun.walk⟩

/-- Lift a 64-bit `LDR` (`LoadImm.ldr`) into a 1-step `Region.Contract`. -/
theorem step_ldr64_contract {E : Env} (good : E.Safe) (hdet : CodeDet E)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32} {P Q : State → Prop}
    (mem : E.code pc w) (nextMem : E.code nextPC nextW)
    (hw : Continues w) (hpc : pc + 4#64 = nextPC)
    (x : LdrImmU.Fields) (cf : classifyForm w = some LdrImmU.form)
    (enc : LdrImmU.encode x = w) (rt : x.Rt.toNat ≠ 31)
    (hstep : ∀ s, At E pc s → Cursor E.code s pc w → P s →
      ∃ d : BitVec (dbytes (LdrImmU.dsz x) * 8),
        LoadView s w LdrImmU.form.seeIndex (LdrImmU.dsz x) x.Rn (LdrImmU.offset x) d ∧
        ∀ t, LoadPost s t x.Rt (loadVal (LdrImmU.dsz x) (LdrImmU.regsz x) false (Sail.BitVec.castWidth d)) →
          Walks (seeReset s) (seeReset t) → Q t) :
    Contract E pc nextPC P Q := by
  refine Contract.ofSingle fun s hAt hP => ?_
  have cur := cursor_of_mem hdet hAt mem
  obtain ⟨d, g, hQ⟩ := hstep s hAt cur hP
  obtain ⟨t, _, _, r⟩ := ldr cur.ready x cf enc rt d g
  have hp : t.regs._PC = nextPC := r.pc.trans (by rw [hAt.1, hpc])
  obtain ⟨hrun, hAt'⟩ := stepLoad good mem nextMem hAt.1 cur hw r hp
  exact ⟨t, hrun, hAt', hQ t r hrun.walk⟩

/-- Lift a 64-bit `STR` (`WriteU.strU`) into a 1-step `Region.Contract`. -/
theorem step_str64_contract {E : Env} (good : E.Safe) (hdet : CodeDet E)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32} {P Q : State → Prop}
    (mem : E.code pc w) (nextMem : E.code nextPC nextW)
    (hw : Continues w) (hpc : pc + 4#64 = nextPC)
    (x : StrImmU.Fields) (cf : classifyForm w = some StrImmU.form)
    (enc : StrImmU.encode x = w)
    (hstep : ∀ s, At E pc s → Cursor E.code s pc w → P s →
      WriteGuard s w x.Rn (storeVAB x.Rn (StrImmU.offset x) s.regs) (dbytes (StrImmU.dsz x)) ∧
      (∀ q, InFoot (storeVAB x.Rn (StrImmU.offset x) s.regs) (dbytes (StrImmU.dsz x)) q →
        TagClosed E.writes q) ∧
      ∀ t, WritePost s t (storeVAB x.Rn (StrImmU.offset x) s.regs) (dbytes (StrImmU.dsz x))
          (Sail.BitVec.castWidth (storeData (StrImmU.dsz x) x.Rt s.regs)) →
        Walks (seeReset s) (seeReset t) → Q t) :
    Contract E pc nextPC P Q := by
  refine Contract.ofSingle fun s hAt hP => ?_
  have cur := cursor_of_mem hdet hAt mem
  obtain ⟨g, inW, hQ⟩ := hstep s hAt cur hP
  obtain ⟨t, _, _, r⟩ := strU cur.ready x cf enc g
  have hp : t.regs._PC = nextPC := r.pc.trans (by rw [hAt.1, hpc])
  obtain ⟨hrun, hAt'⟩ := stepStore good mem nextMem hAt.1 cur hw r hp inW
  exact ⟨t, hrun, hAt', hQ t r hrun.walk⟩


/-! ### 6. Extended lifters & evaluators (`stp`, `AddWithCarry`, `movz`/`movk`/`movn`, `csinc`) -/

theorem FeWriteAccess.inW16 {E : Env} {s : State} {ptr : BitVec 64}
    (h : FeWriteAccess E s ptr) {k : Nat} (hk : k < 2)
    {q : BitVec 64} (hq : InFoot (ptr + BitVec.ofNat 64 (16 * k)) 16 q) :
    TagClosed E.writes q :=
  h.inW q (inFoot_sub (by omega) hq)

theorem stpLE_extractLsb_lo (lo hi : BitVec 64) {j : Nat} (hj : j < 8) :
    (IsaWitness.Release.Export.KitStp.stpLE lo hi).extractLsb' (8 * j) 8 = lo.extractLsb' (8 * j) 8 := by
  change (pair16 lo hi).extractLsb' (8 * j) 8 = lo.extractLsb' (8 * j) 8
  apply BitVec.eq_of_getLsbD_eq
  intro b
  simp only [pair16, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
  by_cases hb : b < 8
  · have hlt64 : 8 * j + b < 64 := by omega
    simp [hb, hlt64]
  · simp [hb]

theorem stpLE_extractLsb_hi (lo hi : BitVec 64) {j : Nat} (hj : j < 8) :
    (IsaWitness.Release.Export.KitStp.stpLE lo hi).extractLsb' (8 * (8 + j)) 8 = hi.extractLsb' (8 * j) 8 := by
  change (pair16 lo hi).extractLsb' (8 * (8 + j)) 8 = hi.extractLsb' (8 * j) 8
  apply BitVec.eq_of_getLsbD_eq
  intro b
  simp only [pair16, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
  by_cases hb : b < 8
  · have hge64 : ¬ (8 * (8 + j) + b < 64) := by omega
    have hidx : 8 * (8 + j) + b - 64 = 8 * j + b := by omega
    simp [hb, hge64, hidx]
  · simp [hb]

theorem word64At_of_pairPost_lo {s t : State} {va lo hi : BitVec 64}
    (r : PairPost s t va (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) (IsaWitness.Release.Export.KitStp.stpLE lo hi)) :
    Word64At t va lo := by
  intro j hj
  have h1 := r.bytes j (by change j < 16; omega)
  rw [h1, stpLE_extractLsb_lo lo hi hj]

theorem word64At_of_pairPost_hi {s t : State} {va lo hi : BitVec 64}
    (r : PairPost s t va (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) (IsaWitness.Release.Export.KitStp.stpLE lo hi)) :
    Word64At t (va + 8#64) hi := by
  intro j hj
  have h1 := r.bytes (8 + j) (by change 8 + j < 16; omega)
  have haddr : va + BitVec.ofNat 64 (8 + j) = va + 8#64 + BitVec.ofNat 64 j := by
    simp only [BitVec.add_assoc, BitVec.ofNat_add]
  rw [haddr] at h1
  rw [h1, stpLE_extractLsb_hi lo hi hj]

theorem word64At_frame_of_pairPost {s t : State} {va va' v' : BitVec 64}
    {v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)}
    (r : PairPost s t va (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) v)
    (hlow : va'.toNat + 8 ≤ 2 ^ 55)
    (hdisj : ∀ j < 8, ¬ InFoot va 16 (va' + BitVec.ofNat 64 j))
    (hw : Word64At s va' v') : Word64At t va' v' :=
  hw.mono fun j hj => by
    rw [r.frame _ (low_getLsbD55 hlow hj) (hdisj j hj), el0ReadByte_seeReset]

/-- Lift a 64-bit `STP` (`WritePair.stpOff`) into a 1-step `Region.Contract`. -/
theorem step_stp_contract {E : Env} (good : E.Safe) (hdet : CodeDet E)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32} {P Q : State → Prop}
    (mem : E.code pc w) (nextMem : E.code nextPC nextW)
    (hw : Continues w) (hpc : pc + 4#64 = nextPC)
    (x : StpOffset.Fields) (cf : classifyForm w = some StpOffset.form)
    (enc : StpOffset.encode x = w) (sf : x.sf = 1#1) (ov : StpOffset.ovST x = false)
    (hstep : ∀ s, At E pc s → Cursor E.code s pc w → P s →
      WriteGuard s w x.Rn (pairVa x s) (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) ∧
      (∀ q, InFoot (pairVa x s) (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) q →
        TagClosed E.writes q) ∧
      ∀ t, PairPost s t (pairVa x s) (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
          (IsaWitness.Release.Export.KitStp.stpLE (storeData 64 x.Rt s.regs) (storeData 64 x.Rt2 s.regs)) →
        Walks (seeReset s) (seeReset t) → Q t) :
    Contract E pc nextPC P Q := by
  refine Contract.ofSingle fun s hAt hP => ?_
  have cur := cursor_of_mem hdet hAt mem
  obtain ⟨g, inW, hQ⟩ := hstep s hAt cur hP
  obtain ⟨t, _, _, r⟩ := stpOff cur.ready x cf enc sf ov g
  have hp : t.regs._PC = nextPC := r.pc.trans (by rw [hAt.1, hpc])
  obtain ⟨hrun, hAt'⟩ := stepWrite good mem nextMem hAt.1 cur hw r.cycle hp r.extra r.vec r.frame inW
  exact ⟨t, hrun, hAt', hQ t r hrun.walk⟩

/-- Lift a 64-bit `STP` (`WritePair.stpOffHalf`, 8-byte alignment + `NormalLeaf`) into a 1-step `Region.Contract`. -/
theorem step_stp_half_contract {E : Env} (good : E.Safe) (hdet : CodeDet E)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32} {P Q : State → Prop}
    (mem : E.code pc w) (nextMem : E.code nextPC nextW)
    (hw : Continues w) (hpc : pc + 4#64 = nextPC)
    (x : StpOffset.Fields) (cf : classifyForm w = some StpOffset.form)
    (enc : StpOffset.encode x = w) (sf : x.sf = 1#1) (ov : StpOffset.ovST x = false)
    (hstep : ∀ s, At E pc s → Cursor E.code s pc w → P s →
      WriteHalfGuard s w x.Rn (pairVa x s) (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) ∧
      (∀ q, InFoot (pairVa x s) (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) q →
        TagClosed E.writes q) ∧
      ∀ t, PairPost s t (pairVa x s) (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
          (IsaWitness.Release.Export.KitStp.stpLE (storeData 64 x.Rt s.regs) (storeData 64 x.Rt2 s.regs)) →
        Walks (seeReset s) (seeReset t) → Q t) :
    Contract E pc nextPC P Q := by
  refine Contract.ofSingle fun s hAt hP => ?_
  have cur := cursor_of_mem hdet hAt mem
  obtain ⟨g, inW, hQ⟩ := hstep s hAt cur hP
  obtain ⟨t, _, _, r⟩ := stpOffHalf cur.ready x cf enc sf ov g
  have hp : t.regs._PC = nextPC := r.pc.trans (by rw [hAt.1, hpc])
  obtain ⟨hrun, hAt'⟩ := stepWrite good mem nextMem hAt.1 cur hw r.cycle hp r.extra r.vec r.frame inW
  exact ⟨t, hrun, hAt', hQ t r hrun.walk⟩

theorem isAligned8_add16 {ptr : BitVec 64} (hal : IsaWitness.Std.Mem.Store.isAligned ptr 8 = true)
    (k : Nat) : IsaWitness.Std.Mem.Store.isAligned (ptr + BitVec.ofNat 64 (16 * k)) 8 = true := by
  unfold IsaWitness.Std.Mem.Store.isAligned at hal ⊢
  simp only [beq_iff_eq] at hal ⊢
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h1 : 8 ∣ 2 ^ 64 := ⟨2 ^ 61, by decide⟩
  rw [Nat.mod_mod_of_dvd _ h1]
  omega

/-- Extract `FeReadAccess` for a 32-byte slot at `spBot + 16*m` inside a `StackBudget`. -/
theorem FeReadAccess.of_stackBudget {E : Env} {s : State} {spBot : BitVec 64} {size : Nat}
    (h : CalleeFrame.StackBudget E s spBot size) (m : Nat) (hfit : 16 * m + 32 ≤ size) :
    FeReadAccess s (spBot + BitVec.ofNat 64 (16 * m)) where
  normal := fun j hj => by
    have hadd : spBot + BitVec.ofNat 64 (16 * m) + BitVec.ofNat 64 j =
        spBot + BitVec.ofNat 64 (16 * m + j) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hadd]; exact h.normal (16 * m + j) (by omega)
  align := by
    rw [show 16 * m = 8 * (2 * m) by omega]; exact h.align8_at (2 * m)
  low := by
    have hlow := h.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- Extract `FeWriteAccess` for a 32-byte slot at `spBot + 16*m` inside a `StackBudget`. -/
theorem FeWriteAccess.of_stackBudget {E : Env} {s : State} {spBot : BitVec 64} {size : Nat}
    (h : CalleeFrame.StackBudget E s spBot size) (m : Nat) (hfit : 16 * m + 32 ≤ size) :
    FeWriteAccess E s (spBot + BitVec.ofNat 64 (16 * m)) where
  w16 := fun k hk => by
    have hadd : spBot + BitVec.ofNat 64 (16 * m) + BitVec.ofNat 64 (16 * k) =
        spBot + BitVec.ofNat 64 (16 * (m + k)) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hadd]; exact h.w16 (m + k) (by omega)
  align := by
    rw [show 16 * m = 8 * (2 * m) by omega]; exact h.align8_at (2 * m)
  low := by
    have hlow := h.low; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  inW := fun q hq => h.inW q (CalleeFrame.inFoot_sub_window hfit hq)

/-- Bridge `ArmFull.Functions.AddWithCarry` to `CertiFFI.Math.Limbs4.adc64` (value and carry-out bit). -/
theorem addWithCarry64_eq_adc64 (a b : BitVec 64) (cin : BitVec 1) :
    let rr := ArmFull.Functions.AddWithCarry a b cin
    let cNat : Nat := cin.toNat
    rr.1 = (CertiFFI.Math.Limbs4.adc64 a b cNat).1 ∧
    Sail.BitVec.extractLsb rr.2 1 1 =
      BitVec.ofNat 1 (CertiFFI.Math.Limbs4.adc64 a b cNat).2 := by
  dsimp only
  unfold CertiFFI.Math.Limbs4.adc64
  have ha := a.isLt; have hb := b.isLt; have hc := cin.isLt
  constructor
  · rw [IsaWitness.ModelIface.SvebCardVal.awc64]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  · rw [IsaWitness.ModelIface.KitL1BitsM.awc64_snd]
    have hbit : ∀ (x y z w : BitVec 1),
        Sail.BitVec.extractLsb (x +++ y +++ z +++ w) 1 1 = z := by
      decide
    rw [hbit]
    have hsum : (a + b + BitVec.setWidth 64 cin).toNat = (a.toNat + b.toNat + cin.toNat) % 2 ^ 64 := by
      simp only [BitVec.toNat_add, BitVec.toNat_setWidth]
      omega
    by_cases hov : a.toNat + b.toNat + cin.toNat < 2 ^ 64
    · have h1 : (a.toNat + b.toNat + cin.toNat) / 2 ^ 64 = 0 := Nat.div_eq_of_lt hov
      have h2 : ((a + b + BitVec.setWidth 64 cin).toNat : Int) =
          (a.toNat : Int) + (b.toNat : Int) + (cin.toNat : Int) := by
        rw [hsum, Nat.mod_eq_of_lt hov]; omega
      simp only [h1, h2, ↓reduceIte]
    · have h1 : (a.toNat + b.toNat + cin.toNat) / 2 ^ 64 = 1 := by omega
      have h2 : ¬ (((a + b + BitVec.setWidth 64 cin).toNat : Int) =
          (a.toNat : Int) + (b.toNat : Int) + (cin.toNat : Int)) := by
        rw [hsum]; omega
      simp only [h1, h2, ↓reduceIte]

open CertiFFI.Math.Limbs4 IsaWitness.Forms.Impl.Forms in
theorem addsShift_eq (g : Vector (BitVec 64) 31) (rm rn rd : BitVec 5) :
    let res := AddSubShift.result true false ⟨1, 0, rm, 0, rn, rd⟩ (IsaWitness.Release.Export.KitL1.onGpr g)
    res.1 = (adc64 (IsaWitness.Release.Export.KitL1.rd64G rn g) (IsaWitness.Release.Export.KitL1.rd64G rm g) 0).1 ∧
    Sail.BitVec.extractLsb res.2 1 1 = BitVec.ofNat 1 (adc64 (IsaWitness.Release.Export.KitL1.rd64G rn g) (IsaWitness.Release.Export.KitL1.rd64G rm g) 0).2 := by
  dsimp only
  have hres : AddSubShift.result true false ⟨1, 0, rm, 0, rn, rd⟩ (IsaWitness.Release.Export.KitL1.onGpr g) =
      ArmFull.Functions.AddWithCarry (IsaWitness.Release.Export.KitL1.rd64G rn g) (IsaWitness.Release.Export.KitL1.rd64G rm g) 0#1 := by
    change ArmFull.Functions.AddWithCarry (IsaWitness.Release.Export.KitL1.rd64G rn g)
      (AddSubImm.opnd2 false (IsaWitness.Release.Export.KitL1.rd64G rm g <<< (0 : Nat))) (AddSubImm.cin false) = _
    rw [BitVec.shiftLeft_zero]; rfl
  rw [hres]
  exact addWithCarry64_eq_adc64 (IsaWitness.Release.Export.KitL1.rd64G rn g) (IsaWitness.Release.Export.KitL1.rd64G rm g) 0#1

theorem holdsU_3 (u : UserRegs) : IsaWitness.Release.Export.KitL1.holdsU 3 u = (u.c == 0#1) := by
  have hc2 : u.c = 0#1 ∨ u.c = 1#1 := by
    have hlt := u.c.isLt
    by_cases h0 : u.c.toNat = 0
    · left; exact BitVec.eq_of_toNat_eq (by simp [h0])
    · right; exact BitVec.eq_of_toNat_eq (by simp; omega)
  rcases hc2 with h | h <;> (unfold IsaWitness.Release.Export.KitL1.holdsU; rw [h]; rfl)

/-! ### 7. Stack-frame lifters (`stpPre`, `ldpPost`, `subSp`/`addSp`) -/

theorem word64At_of_stpPre_lo {s t : State} {x : StpPre.Fields}
    (r : StpPrePost s t x) :
    Word64At t (pairAddr s x) (storeData 64 x.Rt s.regs) := by
  intro j hj
  have h1 := r.bytes j (by change j < 16; omega)
  rw [h1, stpLE_extractLsb_lo _ _ hj]

theorem word64At_of_stpPre_hi {s t : State} {x : StpPre.Fields}
    (r : StpPrePost s t x) :
    Word64At t (pairAddr s x + 8#64) (storeData 64 x.Rt2 s.regs) := by
  intro j hj
  have h1 := r.bytes (8 + j) (by change 8 + j < 16; omega)
  have haddr : pairAddr s x + BitVec.ofNat 64 (8 + j) = pairAddr s x + 8#64 + BitVec.ofNat 64 j := by
    simp only [BitVec.add_assoc, BitVec.ofNat_add]
  rw [haddr] at h1
  rw [h1, stpLE_extractLsb_hi _ _ hj]

theorem word64At_frame_of_stpPre {s t : State} {x : StpPre.Fields} {va' v' : BitVec 64}
    (r : StpPrePost s t x) (hlow : va'.toNat + 8 ≤ 2 ^ 55)
    (hdisj : ∀ j < 8, ¬ InFoot (pairAddr s x) 16 (va' + BitVec.ofNat 64 j))
    (hw : Word64At s va' v') : Word64At t va' v' :=
  hw.mono fun j hj => by
    rw [r.frame _ (low_getLsbD55 hlow hj) (hdisj j hj), el0ReadByte_seeReset]

/-- Lift a 64-bit pre-indexed `STP` (`StpPre.stpPre`, e.g. `stp x29, x30, [sp, #-16]!`) into a 1-step `Region.Contract`. -/
theorem step_stpPre_contract {E : Env} (good : E.Safe) (hdet : CodeDet E)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32} {P Q : State → Prop}
    (mem : E.code pc w) (nextMem : E.code nextPC nextW)
    (hw : Continues w) (hpc : pc + 4#64 = nextPC)
    (x : StpPre.Fields)
    (hstep : ∀ s, At E pc s → Cursor E.code s pc w → P s →
      StpPreGuard s w x ∧
      (∀ q, InFoot (pairAddr s x) (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) q →
        TagClosed E.writes q) ∧
      ∀ t, StpPrePost s t x → Walks (seeReset s) (seeReset t) → Q t) :
    Contract E pc nextPC P Q := by
  refine Contract.ofSingle fun s hAt hP => ?_
  have cur := cursor_of_mem hdet hAt mem
  obtain ⟨g, inW, hQ⟩ := hstep s hAt cur hP
  obtain ⟨t, _, _, r⟩ := stpPre cur.ready g
  have hp : t.regs._PC = nextPC := r.pc.trans (by rw [hAt.1, hpc])
  obtain ⟨hrun, hAt'⟩ := stepWrite good mem nextMem hAt.1 cur hw r.cycle hp r.extra r.vec r.frame inW
  exact ⟨t, hrun, hAt', hQ t r hrun.walk⟩

/-- Lift a 64-bit post-indexed `LDP` (`LdpPost.ldpPost`, e.g. `ldp x29, x30, [sp], #16`) into a 1-step `Region.Contract`. -/
theorem step_ldpPost_contract {E : Env} (good : E.Safe) (hdet : CodeDet E)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32} {P Q : State → Prop}
    (mem : E.code pc w) (nextMem : E.code nextPC nextW)
    (hw : Continues w) (hpc : pc + 4#64 = nextPC)
    (x : LdpPost.Fields)
    (hstep : ∀ s, At E pc s → Cursor E.code s pc w → P s →
      ∃ lo hi, LdpPostGuard s w x lo hi ∧
        ∀ t, LdpPostResult s t x lo hi → Walks (seeReset s) (seeReset t) → Q t) :
    Contract E pc nextPC P Q := by
  refine Contract.ofSingle fun s hAt hP => ?_
  have cur := cursor_of_mem hdet hAt mem
  obtain ⟨lo, hi, g, hQ⟩ := hstep s hAt cur hP
  obtain ⟨t, _, _, r⟩ := ldpPost cur.ready g
  have hp : t.regs._PC = nextPC := r.pc.trans (by rw [hAt.1, hpc])
  obtain ⟨hrun, hAt'⟩ := stepNoWrite good mem nextMem hAt.1 cur hw r.cycle hp r.extra r.vec r.frame
  exact ⟨t, hrun, hAt', hQ t r hrun.walk⟩

/-- Lift any `SpPost`-producing step (`add sp, sp, #N` / `sub sp, sp, #N`) into a 1-step `Region.Contract`. -/
theorem step_sp_contract {E : Env} (good : E.Safe) (hdet : CodeDet E)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32} {P Q : State → Prop}
    (mem : E.code pc w) (nextMem : E.code nextPC nextW)
    (hw : Continues w) (hpc : pc + 4#64 = nextPC)
    (hstep : ∀ s, At E pc s → Cursor E.code s pc w → P s →
      ∃ v t, SpPost s t v ∧ (Walks (seeReset s) (seeReset t) → Q t)) :
    Contract E pc nextPC P Q := by
  refine Contract.ofSingle fun s hAt hP => ?_
  have cur := cursor_of_mem hdet hAt mem
  obtain ⟨v, t, r, hQ⟩ := hstep s hAt cur hP
  have hp : t.regs._PC = nextPC := r.pc.trans (by rw [hAt.1, hpc])
  obtain ⟨hrun, hAt'⟩ := stepNoWrite good mem nextMem hAt.1 cur hw r.cycle hp r.extra r.vec (fun q _ => r.frame q)
  exact ⟨t, hrun, hAt', hQ hrun.walk⟩

end CertiFFI.Programs.Signer.Function.CTKernel.FE
end
