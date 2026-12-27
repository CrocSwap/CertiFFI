/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Caller.Frame
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Caller.Fetch
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.CtSign.Inside.UserMap

/-! The kernel's return instruction, the table words that map it and the program's memory map, after any
number of steps of the example's caller. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Caller
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Walk CertiFFI.Card.Interrupt
open CertiFFI.Programs.Signer.Runtime.Seal CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open IsaWitness.ModelIface.Arch.L3A.Chain (startLevel0)
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Inside.Fetch (byteF)
open ReturnPage
open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open CertiFFI.Programs.Signer.Function.Card.CTKernel OSWitness.Machine OSWitness.Contract
open IsaWitness.Cycle.Proof.User.Translation (ReadDescDisjoint readPA_before)
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Inside (four Up walked fourReads eretVA assemble byteOfWord memOf_some samePlace disjoint slots sameWalk noDirty)
open PageOne (patch patch_other)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
variable {t : State} {v : BitVec 64}

theorem bytesC : Hyp sC.mem ramR byteR := by
  intro a ha
  have h := holdsBoot .seal a ha
  have m : state.mem = memoryOf .seal := by
    have projection : ∀ m, (initial .seal m).mem = m := fun _ => rfl
    exact projection _
  have far : a < base ∨ base + 60 ≤ a := by
    simp only [ramR, isTab, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ha
    unfold base; omega
  rw [sC_mem, put_other _ _ far, s0_mem, m]
  exact h

theorem startWord : ∀ d ∈ four, readDesc (memOf sC) false d = wordR d := by
  intro d hd
  simp only [four, List.mem_cons, List.not_mem_nil, or_false] at hd
  apply assemble
  intro j hj
  have tab : isTab ((d + j) / 8 * 8) = true := by
    rw [show (d + j) / 8 * 8 = d by omega]
    rcases hd with rfl | rfl | rfl | rfl <;> rfl
  rw [memOf_some (bytesC (d + j) (by simp only [ramR, tab, Bool.or_true]))]
  unfold byteR
  rw [ite_eq_right (by omega), show (d + j) / 8 * 8 = d by omega, show (d + j) % 8 * 8 = 8 * j by omega]

/-- The four table words after any steps of the program. -/
theorem tables (p : Walks sC t) :
    ∃ x y z, ∀ a, isTab (a / 8 * 8) = true → t.mem.get? a = some (byteF x y z a) := by
  obtain ⟨c, hcs, low, tb⟩ := lowConfig (bt := .seal) (v := eretVA) (by decide +kernel)
  have hc : cfgAt sC eretVA = some c := (cfgC eretVA).trans hcs
  let a : Access := ⟨true,false,false,true⟩
  have tr : translate c (memOf sC) a eretVA = translate c (memOf state) a eretVA := walkC a hcs
  have sub : ∀ d ∈ four, d ∈ (translate c (memOf sC) a eretVA).reads := by
    rw [tr]; exact fourReads (bt := .seal) low tb a
  have word := startWord
  have no : ∀ d ∈ four, (readDesc (memOf sC) c.ee d).toNat.testBit 51 = false := by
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
    have h0 := there q (by rw [bytesC q (by simp only [ramR, hq, Bool.or_true])]; rfl)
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

/-- The bytes of the return instruction, as long as the program does not write them. -/
theorem eretBytes (p : Walks sC t)
    (frame : ∀ j < 4, el0ReadByte? t (eretVA + BitVec.ofNat 64 j) =
      el0ReadByte? sC (eretVA + BitVec.ofNat 64 j)) :
    ∀ j < 4, t.mem.get? (0x400510800 + j) = some (byteR (0x400510800 + j)) := by
  have rdd : ReadDescDisjoint sC := by
    have h := sC_sep; rw [sC_reset] at h; exact h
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
  have pa : el0ReadPA? sC (eretVA + BitVec.ofNat 64 j) = some (0x400510800 + j) := by
    obtain ⟨⟨w,x⟩,q⟩ := Option.isSome_iff_exists.mp m
    have l := mapped_low m
    have eq : untag (eretVA + BitVec.ofNat 64 j) = (eretVA + BitVec.ofNat 64 j).toNat :=
      Nat.mod_eq_of_lt (by omega)
    have hv : untag (eretVA + BitVec.ofNat 64 j) < 2^31 := by omega
    have ep : vpn (eretVA + BitVec.ofNat 64 j) * 4096 = page (eretVA + BitVec.ofNat 64 j) := by
      rw [vpn,eq]; rfl
    have r := (views (bt := .seal) hv (ep.symm ▸ q :
      pageClass (vpn (eretVA + BitVec.ofNat 64 j) * 4096) = some (w,x))).1
    rw [physAt,eq,nat] at r
    exact (readC _).trans (r.trans (by congr 1; omega))
  have low : (eretVA + BitVec.ofNat 64 j).getLsbD 55 = false := by
    rcases cj with rfl | rfl | rfl | rfl <;> decide +kernel
  have f := frame j hj
  change userMem t _ = userMem sC _ at f
  rw [rawRead (sep (disjoint p rdd)) low, rawRead (sep rdd) low, samePlace p pa, pa] at f
  simp only [Option.bind_some, io, Bool.false_eq_true, ↓reduceIte] at f
  rw [f]
  exact bytesC _ (by
    simp only [ramR, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; left; omega)

/-- The 36 bytes that the return reads, after any steps of the program that do not write it. -/
theorem bytes (p : Walks sC t)
    (frame : ∀ j < 4, el0ReadByte? t (eretVA + BitVec.ofNat 64 j) =
      el0ReadByte? sC (eretVA + BitVec.ofNat 64 j)) :
    ∃ x y z, Hyp t.mem ramR (byteF x y z) := by
  obtain ⟨x, y, z, h⟩ := tables p
  refine ⟨x, y, z, ?_⟩
  intro a ha
  simp only [ramR, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ha
  rcases ha with ⟨l, u⟩ | ha
  · have e := eretBytes p frame (a - 0x400510800) (by omega)
    rw [show 0x400510800 + (a - 0x400510800) = a by omega] at e
    rw [e]
    unfold byteF
    rw [ite_eq_right (by omega)]
  · exact h a ha
theorem startSlot {j : Nat} (hj : j < 1028*512) : readDesc (memOf sC) false (atWord j) = ArchWitness.slot j := by
  apply assemble
  intro k hk
  have ht : ArchWitness.tables (atWord j + k) := by unfold ArchWitness.tables atWord; omega
  have b : sC.mem.get? (atWord j + k) = some (byteOf .seal (atWord j + k)) := by
    rw [sC_mem, put_other _ _ (.inr (by unfold atWord root base; omega)),
      PageOne.patch_other _ _ (.inr (by unfold atWord root; omega)), s0_mem]
    exact lookup (bt := .seal) (.inl ht)
  rw [memOf_some b, byteOf, ite_eq_right (by unfold atWord; omega),
    show (atWord j + k - root)/8 = j by unfold atWord; omega,
    show (atWord j + k - root)%8 = k by unfold atWord; omega, Nat.mul_comm k 8]

/-- After any steps, every translation gives what it gave at the start. -/
theorem still (p : Walks sC t) {c : Cfg} (h : cfgAt state v = some c) (a : Access) :
    cfgAt t v = some c ∧ translate c (memOf t) a v = translate c (memOf state) a v := by
  have h0 : cfgAt sC v = some c := (cfgC v).trans h
  have tr : translate c (memOf sC) a v = translate c (memOf state) a v := walkC a h
  by_cases stop : (c.epd || c.vaOutOfRange a v || c.e0pd) = true
  · refine ⟨(walked p h0 a [] (fun _ h => by cases h) (fun _ h => by cases h)).1, ?_⟩
    unfold translate
    rw [ite_eq_left stop, ite_eq_left stop]
  obtain ⟨d, hd, low⟩ := half (bt := .seal) v
  have e := Option.some.inj (h.symm.trans hd)
  subst e
  have hc : Low c := by
    rcases low with ⟨_, l⟩ | ⟨_, bad⟩
    · exact l
    · simp [bad] at stop
  have root0 : c.walkFrom (memOf state) v 4 c.startLevel c.tableBase0 {} =
      c.walkFrom (memOf state) v 4 (level 0) (baseAt 0) {} := by
    rw [IsaWitness.ModelIface.Arch.L3A.Chain.startLevel0 hc.g4 hc.ia, hc.base]; rfl
  have reads : (translate c (memOf state) a v).reads = (c.walkFrom (memOf state) v 4 (level 0) (baseAt 0) {}).1 := by
    rw [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts.translate_reads c _ a _ stop, root0]
  have at' : ∀ d ∈ (c.walkFrom (memOf state) v 4 (level 0) (baseAt 0) {}).1, ∃ j, j < 1028*512 ∧ d = atWord j :=
    slots (bt := .seal) hc v 4 0 {} (by decide)
  obtain ⟨cfg, _, up, _⟩ := walked p h0 a (translate c (memOf sC) a v).reads (fun _ h => h) (by
    intro d hd
    rw [tr, reads] at hd
    obtain ⟨j, hj, rfl⟩ := at' d hd
    rw [hc.ee, startSlot hj]
    exact noDirty hj)
  refine ⟨cfg, ?_⟩
  have walk := sameWalk (bt := .seal) hc (memOf t) v 4 0 {} (by decide) (by
    intro d hd
    have hd' := hd
    obtain ⟨j, hj, rfl⟩ := at' d hd'
    have u := up (atWord j) (by rw [tr, reads]; exact hd)
    rw [hc.ee, startSlot hj] at u
    have word : readDesc (memOf (stateOf .seal)) false (atWord j) = ArchWitness.slot j := tableWord j (by omega)
    rw [word]
    exact u)
  have root1 : c.walkFrom (memOf t) v 4 c.startLevel c.tableBase0 {} =
      c.walkFrom (memOf state) v 4 c.startLevel c.tableBase0 {} := by
    rw [IsaWitness.ModelIface.Arch.L3A.Chain.startLevel0 hc.g4 hc.ia, hc.base]
    exact walk
  unfold translate
  rw [root1]

/-- The program's memory map after any of its steps. -/
theorem mapStill (p : Walks sC t) : userMap t = userMap sC := by
  have go : ∀ {s : State}, Walks sC s → ∀ v, userMap s v = userMap state v := by
    intro s q v
    obtain ⟨c, h, _⟩ := half (bt := .seal) v
    have h' : cfgAt state v = some c := h
    have f := (still q h' ⟨true,false,false,true⟩).2
    have r := (still q h' ⟨false,true,false,true⟩).2
    have w := (still q h' ⟨false,false,true,true⟩).2
    have hs := (still q h' ⟨false,true,false,true⟩).1
    simp only [userMap, readTranslation, fetchTranslation, UserTranslation.readTranslation,
      UserTranslation.fetchTranslation, el0ReadPA?, el0FetchPA?, el0Write?, hs, h', Option.map_some,
      Option.bind_eq_bind, Option.bind_some, f, r, w]
  exact funext fun v => (go p v).trans (go (.refl _) v).symm

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Caller
end
