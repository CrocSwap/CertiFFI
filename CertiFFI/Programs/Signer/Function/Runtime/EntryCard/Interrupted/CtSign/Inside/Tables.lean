/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.CtSign.Inside.Fetch
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.CtSign.Inside.Words
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.CtSign.Start
public import CertiFFI.Card.Walk.Region
public import CertiFFI.Card.Walk.ReadPresent
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.CtSign.Back

/-! The kernel's return instruction and the four table words that map it, after any number of
steps of the program. Of the table words only the "accessed" flag may have changed. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Inside
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Walk CertiFFI.Card.Interrupt
open CertiFFI.Programs.Signer.Runtime.Seal CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open IsaWitness.ModelIface.Arch.L3A.Chain (startLevel0)
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Inside.Fetch ReturnPage
open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open CertiFFI.Programs.Signer.Function.Card.CTKernel OSWitness.Machine OSWitness.Contract
open IsaWitness.Cycle.Proof.User.Translation (ReadDescDisjoint readPA_before)
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- `w` is `d`, perhaps with the "accessed" flag set. -/
def Up (d w : BitVec 64) : Prop :=
  (∀ k, k ≠ 10 → w.toNat.testBit k = d.toNat.testBit k) ∧
    (d.toNat.testBit 10 = true → w.toNat.testBit 10 = true)

theorem Up.step {c : Cfg} {d w u : BitVec 64} (h : Up d w) (s : DescStep c w u)
    (no : d.toNat.testBit 51 = false) : Up d u := by
  obtain ⟨flags, stays, _, dirty⟩ := s
  have seven : u.toNat.testBit 7 = w.toNat.testBit 7 := by
    rcases dirty with a | a
    · unfold Cfg.dbmWritable at a
      rw [h.1 51 (by decide), no, Bool.and_false] at a
      cases a
    · exact a
  refine ⟨fun k hk => ?_, fun a => stays (h.2 a)⟩
  by_cases e : k = 7
  · subst e; exact seven.trans (h.1 7 hk)
  · exact (flags k e hk).trans (h.1 k hk)

theorem Up.cases {d w : BitVec 64} (h : Up d w) : w = d ∨ w = d ||| 0x400#64 := by
  have ten : (0x400#64).toNat = 2^10 := by decide
  by_cases e : w.toNat.testBit 10 = d.toNat.testBit 10
  · left
    apply BitVec.eq_of_toNat_eq
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k = 10
    · subst hk; exact e
    · exact h.1 k hk
  · right
    apply BitVec.eq_of_toNat_eq
    apply Nat.eq_of_testBit_eq
    intro k
    rw [BitVec.toNat_or, Nat.testBit_or, ten, Nat.testBit_two_pow]
    by_cases hk : k = 10
    · subst hk
      have a := h.2
      revert e a
      cases d.toNat.testBit 10 <;> cases w.toNat.testBit 10 <;> simp
    · rw [h.1 k hk]; simp [Ne.symm hk]

/-- The words `D` of a page-table walk keep everything but the "accessed" flag. -/
theorem walked {s t : State} (p : Walks s t) {v : BitVec 64} {c : Cfg} (hc : cfgAt s v = some c)
    (a : Access) (D : List Nat) (sub : ∀ d ∈ D, d ∈ (translate c (memOf s) a v).reads)
    (no : ∀ d ∈ D, (readDesc (memOf s) c.ee d).toNat.testBit 51 = false) :
    cfgAt t v = some c ∧ (translate c (memOf t) a v).reads = (translate c (memOf s) a v).reads ∧
    (∀ d ∈ D, Up (readDesc (memOf s) c.ee d) (readDesc (memOf t) c.ee d)) ∧
    ∀ q, (s.mem.get? q).isSome → (t.mem.get? q).isSome := by
  induction p with
  | refl => exact ⟨hc, rfl, fun _ _ => ⟨fun _ _ => rfl, id⟩, fun _ => id⟩
  | snoc _ hop ih =>
    obtain ⟨cfg, reads, up, there⟩ := ih
    refine ⟨(hop.2 v).trans cfg, (takenInv_translate' hop.1 cfg a).1.trans reads, ?_,
      fun q h => hop.1.2.2.2 q (there q h)⟩
    intro d hd
    have hr := sub d hd
    rw [← reads] at hr
    exact (up d hd).step (hop.1.2.2.1 v c a cfg d hr) (no d hd)

variable {bt : ProgramWitness.Boot} {c : Cfg} {v : BitVec 64} {p l j q : Nat}

/-- A walk reads its first word. -/
theorem readHere (hc : Low c) (fuel : Nat) (hj : j < 1028*512)
    (addr : c.descAddr l (baseAt p) v = atWord j) :
    atWord j ∈ (c.walkFrom (memOf (stateOf bt)) v (fuel+1) l (baseAt p) {}).1 := by
  have oa := within hc (a := atWord j) (by unfold atWord root; omega)
  rw [Cfg.walkFrom]
  simp only [addr, oa, Bool.false_eq_true, ↓reduceIte]
  exact List.mem_cons_self

/-- A walk goes on at the next table. -/
theorem readNext (hc : Low c) (fuel : Nat) (hl : l < 3) (hj : j < 1028*512) (hq : q < 1028)
    (addr : c.descAddr l (baseAt p) v = atWord j) (ptr : (slot j).toNat = root + q*4096 + 3) {d : Nat}
    (h : d ∈ (c.walkFrom (memOf (stateOf bt)) v fuel (l+1) (baseAt q) {}).1) :
    d ∈ (c.walkFrom (memOf (stateOf bt)) v (fuel+1) l (baseAt p) {}).1 := by
  have skip : (if c.hpd then ({} : TablePerms) else ({} : TablePerms).add (root+q*4096+3)) = {} := by
    have e : ({} : TablePerms).add (root+q*4096+3) = {} := by
      simp [TablePerms.add,field,Nat.shiftRight_eq_div_pow,Nat.testBit_eq_decide_div_mod_eq,root]
      all_goals omega
    simp [e]
  have t0 : (root+q*4096+3).testBit 0 = true := by
    simp [Nat.testBit_eq_decide_div_mod_eq,root]; omega
  have rd : readDesc (memOf (stateOf bt)) c.ee (atWord j) = slot j := by
    rw [hc.ee]; exact tableWord j (by omega)
  have oa := within hc (a := atWord j) (by unfold atWord root; omega)
  obtain ⟨t1,nt⟩ := next hc hq
  rw [Cfg.walkFrom]
  simp only [addr,oa,rd,ptr,t0,t1,show (l != 3) = true by simp; omega,
    Bool.not_true,Bool.and_self, Bool.false_eq_true,↓reduceIte,nt,skip]
  exact List.mem_cons_of_mem _ h

/-- The address of the return instruction. -/
def eretVA : BitVec 64 := 0x510800#64

/-- The four table words that map the return instruction. -/
def four : List Nat := [0x500000000, 0x500001000, 0x500002010, 0x500006880]

theorem fourReads (hc : Low c) (tb : c.tbid = false) (a : Access) :
    ∀ d ∈ four, d ∈ (translate c (memOf (stateOf bt)) a eretVA).reads := by
  have n : eretVA.toNat = 0x510800 := by decide +kernel
  have ok : ¬ (c.epd || c.vaOutOfRange a eretVA || c.e0pd) = true := by
    have lo : upperHalf eretVA = false := by decide +kernel
    simp [hc.epd, hc.e0pd, Cfg.vaOutOfRange, Cfg.addrTop, tb, hc.tbi, hc.ia, lo, field, n]
  rw [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts.translate_reads c _ a _ ok,
    startLevel0 hc.g4 hc.ia, hc.base]
  have a0 : c.descAddr 0 (baseAt 0) eretVA = atWord 0 := by rw [indexAt hc _ 0 0 (by decide), n]
  have a1 : c.descAddr 1 (baseAt 1) eretVA = atWord 512 := by rw [indexAt hc _ 1 1 (by decide), n]
  have a2 : c.descAddr 2 (baseAt 2) eretVA = atWord 1026 := by rw [indexAt hc _ 2 2 (by decide), n]
  have a3 : c.descAddr 3 (baseAt 6) eretVA = atWord 3344 := by rw [indexAt hc _ 6 3 (by decide), n]
  have s0 : (slot 0).toNat = root + 1*4096 + 3 := by decide +kernel
  have s1 : (slot 512).toNat = root + 2*4096 + 3 := by decide +kernel
  have s2 : (slot 1026).toNat = root + 6*4096 + 3 := by decide +kernel
  have one {d : Nat} (h : d ∈ (c.walkFrom (memOf (stateOf bt)) eretVA 3 1 (baseAt 1) {}).1) :=
    readNext hc 3 (by decide) (by decide) (by decide) a0 s0 h
  have two {d : Nat} (h : d ∈ (c.walkFrom (memOf (stateOf bt)) eretVA 2 2 (baseAt 2) {}).1) :=
    one (readNext hc 2 (by decide) (by decide) (by decide) a1 s1 h)
  have three {d : Nat} (h : d ∈ (c.walkFrom (memOf (stateOf bt)) eretVA 1 3 (baseAt 6) {}).1) :=
    two (readNext hc 1 (by decide) (by decide) (by decide) a2 s2 h)
  intro d hd
  simp only [four, List.mem_cons, List.not_mem_nil, or_false] at hd
  rw [show root = baseAt 0 from rfl]
  rcases hd with rfl | rfl | rfl | rfl
  · exact readHere hc 3 (by decide) a0
  · exact one (readHere hc 2 (by decide) a1)
  · exact two (readHere hc 1 (by decide) a2)
  · exact three (readHere hc 0 (by decide) a3)

variable (i : Fin 2) {t : State}

theorem memOf_some {s : State} {a : Nat} {b : BitVec 8} (h : s.mem.get? a = some b) : memOf s a = b := by
  simp only [Std.ExtHashMap.get?_eq_getElem?] at h
  simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, h, Option.getD_some]

theorem startWord : ∀ d ∈ four, readDesc (memOf (start i)) false d = wordR d := by
  intro d hd
  simp only [four, List.mem_cons, List.not_mem_nil, or_false] at hd
  apply assemble
  intro j hj
  have tab : isTab ((d + j) / 8 * 8) = true := by
    rw [show (d + j) / 8 * 8 = d by omega]
    rcases hd with rfl | rfl | rfl | rfl <;> rfl
  rw [memOf_some (CtSign.bytes i (d + j) (by simp only [ramR, tab, Bool.or_true]))]
  unfold byteR
  rw [ite_eq_right (by omega), show (d + j) / 8 * 8 = d by omega, show (d + j) % 8 * 8 = 8 * j by omega]

/-- The four table words after any steps of the program. -/
theorem tables (p : Walks (start i) t) :
    ∃ x y z, ∀ a, isTab (a / 8 * 8) = true → t.mem.get? a = some (byteF x y z a) := by
  obtain ⟨c, hcs, low, tb⟩ := lowConfig (bt := .ctKernel) (v := eretVA) (by decide +kernel)
  have hs : cfgAt (Shared.state i) eretVA = some c := (Shared.cfg i eretVA).trans hcs
  have hc : cfgAt (start i) eretVA = some c := ((same i).cfg eretVA).trans hs
  let a : Access := ⟨true,false,false,true⟩
  have tr : translate c (memOf (start i)) a eretVA = translate c (memOf cs) a eretVA :=
    ((same i).tr eretVA c a hs).trans (Shared.translation i hcs a)
  have sub : ∀ d ∈ four, d ∈ (translate c (memOf (start i)) a eretVA).reads := by
    rw [tr]; exact fourReads (bt := .ctKernel) low tb a
  have word := startWord i
  have no : ∀ d ∈ four, (readDesc (memOf (start i)) c.ee d).toNat.testBit 51 = false := by
    intro d hd
    rw [low.ee, word d hd]
    simp only [four, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide +kernel
  obtain ⟨_, _, up, there⟩ := walked p hc a four sub no
  have flag : ∀ d ∈ four, ∃ x : Bool,
      readDesc (memOf t) false d = if x then wordR d ||| 0x400#64 else wordR d := by
    intro d hd
    have u := up d hd
    rw [low.ee, word d hd] at u
    rcases u.cases with e | e
    · exact ⟨false, e⟩
    · exact ⟨true, e⟩
  obtain ⟨x, hx⟩ := flag 0x500000000 (by decide)
  obtain ⟨y, hy⟩ := flag 0x500001000 (by decide)
  obtain ⟨z, hz⟩ := flag 0x500002010 (by decide)
  obtain ⟨l, hl⟩ := flag 0x500006880 (by decide)
  refine ⟨x, y, z, ?_⟩
  intro q hq
  have some' : t.mem.get? q = some (memOf t q) := by
    have h0 := there q (by rw [CtSign.bytes i q (by simp only [ramR, hq, Bool.or_true])]; rfl)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h0
    rw [hb, memOf_some hb]
  rw [some']
  refine congrArg some ?_
  have split : q = q / 8 * 8 + q % 8 := by omega
  have small : q % 8 < 8 := by omega
  simp only [isTab, Bool.or_eq_true, beq_iff_eq] at hq
  revert split small
  generalize q % 8 = j
  intro split small
  have cj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rw [split]
  rcases hq with ((e | e) | e) | e <;> rw [e, byteOfWord (memOf t) _ _ small]
  · rw [hx]; rcases cj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases x <;> cases y <;> cases z <;> decide +kernel
  · rw [hy]; rcases cj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases x <;> cases y <;> cases z <;> decide +kernel
  · rw [hz]; rcases cj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases x <;> cases y <;> cases z <;> decide +kernel
  · rw [hl]; rcases cj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases l <;> cases x <;> cases y <;> cases z <;> decide +kernel

/-- A readable address keeps its place in memory. -/
theorem samePlace {s : State} (p : Walks s t) {v : VA} {a : Nat} (h : el0ReadPA? s v = some a) :
    el0ReadPA? t v = some a := by
  induction p with
  | refl => exact h
  | snoc _ e ih =>
    have h := ih
    rename_i b d _
    cases cfg : cfgAt b v with
    | none => simp [el0ReadPA?, cfg] at h
    | some c =>
      cases ok : okResult (translate c (memOf b) ⟨false,true,false,true⟩ v) with
      | none => simp [el0ReadPA?, cfg, ok] at h
      | some r =>
        have k := IsaWitness.Release.Export.SvebCycleTaken.data_ok_of_taken e.1 cfg (by rw [ok]; rfl)
        obtain ⟨⟨pa,u⟩,eq⟩ := Option.isSome_iff_exists.mp k
        have hit : el0ReadPA? d v = some pa := by
          simp only [el0ReadPA?, e.2 v, cfg, Option.bind_eq_bind, Option.bind_some, eq]
          rfl
        rw [hit]
        exact (readPA_before e.1 (e.2 v) hit).symm.trans h

theorem disjoint {s : State} (p : Walks s t) (h : ReadDescDisjoint s) : ReadDescDisjoint t := by
  induction p with
  | refl => exact h
  | snoc _ e ih => exact SvebViewKeep.readDesc_of_taken e.1 e.2 ih

/-- The bytes of the return instruction, as long as the program does not write them. -/
theorem eretBytes (p : Walks (start i) t)
    (frame : ∀ j < 4, el0ReadByte? t (eretVA + BitVec.ofNat 64 j) =
      el0ReadByte? (start i) (eretVA + BitVec.ofNat 64 j)) :
    ∀ j < 4, t.mem.get? (0x400510800 + j) = some (byteR (0x400510800 + j)) := by
  have rdd : ReadDescDisjoint (start i) := by
    have h := (systemStart i).rdd; rw [start_reset] at h; exact h
  have sep : ∀ {s : State}, ReadDescDisjoint s → Separated s :=
    fun h v a _ pa c cfg d hd i hi => h v v c a cfg pa d hd i hi
  intro j hj
  have cj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  have m : mapped (eretVA + BitVec.ofNat 64 j) := by
    rcases cj with rfl | rfl | rfl | rfl <;> (unfold mapped; decide +kernel)
  have nat : (eretVA + BitVec.ofNat 64 j).toNat = 0x510800 + j := by
    rcases cj with rfl | rfl | rfl | rfl <;> decide +kernel
  have io : isMMIO (0x400510800 + j) = false := by
    rcases cj with rfl | rfl | rfl | rfl <;> decide +kernel
  have pa : el0ReadPA? (start i) (eretVA + BitVec.ofNat 64 j) = some (0x400510800 + j) := by
    obtain ⟨⟨w,x⟩,q⟩ := Option.isSome_iff_exists.mp m
    have l := mapped_low m
    have eq : untag (eretVA + BitVec.ofNat 64 j) = (eretVA + BitVec.ofNat 64 j).toNat :=
      Nat.mod_eq_of_lt (by omega)
    have hv : untag (eretVA + BitVec.ofNat 64 j) < 2^31 := by omega
    have ep : vpn (eretVA + BitVec.ofNat 64 j) * 4096 = page (eretVA + BitVec.ofNat 64 j) := by
      rw [vpn,eq]; rfl
    have r := (views (bt := .ctKernel) hv (ep.symm ▸ q :
      pageClass (vpn (eretVA + BitVec.ofNat 64 j) * 4096) = some (w,x))).1
    rw [physAt,eq,nat] at r
    rw [(same i).readPA, Shared.readPA i, r]
    congr 1; omega
  have low : (eretVA + BitVec.ofNat 64 j).getLsbD 55 = false := by
    rcases cj with rfl | rfl | rfl | rfl <;> decide +kernel
  have f := frame j hj
  change userMem t _ = userMem (start i) _ at f
  rw [rawRead (sep (disjoint p rdd)) low, rawRead (sep rdd) low, samePlace p pa, pa] at f
  simp only [Option.bind_some, io, Bool.false_eq_true, ↓reduceIte] at f
  rw [f]
  exact CtSign.bytes i _ (by
    simp only [ramR, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; left; omega)

/-- The 36 bytes that the return reads, after any steps of the program that do not write it. -/
theorem bytes (p : Walks (start i) t)
    (frame : ∀ j < 4, el0ReadByte? t (eretVA + BitVec.ofNat 64 j) =
      el0ReadByte? (start i) (eretVA + BitVec.ofNat 64 j)) :
    ∃ x y z, Hyp t.mem ramR (byteF x y z) := by
  obtain ⟨x, y, z, h⟩ := tables i p
  refine ⟨x, y, z, ?_⟩
  intro a ha
  simp only [ramR, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ha
  rcases ha with ⟨l, u⟩ | ha
  · have e := eretBytes i p frame (a - 0x400510800) (by omega)
    rw [show 0x400510800 + (a - 0x400510800) = a by omega] at e
    rw [e]
    unfold byteF
    rw [ite_eq_right (by omega)]
  · exact h a ha
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Inside
end
