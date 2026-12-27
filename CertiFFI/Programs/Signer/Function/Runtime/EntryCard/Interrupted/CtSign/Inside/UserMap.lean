/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.CtSign.Inside.Tables

/-! The memory map that the program sees is the same after any of its steps. The hardware may set the
"accessed" flag in upper table words, and the result of a translation does not depend on it. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Inside
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Walk
open CertiFFI.Programs.Signer.Runtime.Seal CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open CertiFFI.Programs.Signer.Function.Card.CTKernel OSWitness.Machine OSWitness.Contract
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem Up.bit {d w : BitVec 64} (h : Up d w) (k : Nat) (no : k ≠ 10) :
    w.toNat.testBit k = d.toNat.testBit k := h.1 k no

theorem Up.field {d w : BitVec 64} (h : Up d w) (hi lo : Nat) (no : 10 < lo ∨ hi < 10) :
    Translate.field w.toNat hi lo = Translate.field d.toNat hi lo := by
  unfold Translate.field
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases lt : k < hi + 1 - lo
  · rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, h.1 (lo + k) (by omega)]
  · simp [lt]

theorem Up.next {c : Cfg} (hc : Low c) {d w : BitVec 64} (h : Up d w) :
    c.nextTable w.toNat = c.nextTable d.toNat := by
  simp only [Cfg.nextTable, hc.g4, granuleBits, isG64, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    h.field 47 12 (.inl (by decide))]

theorem Up.add {d w : BitVec 64} (h : Up d w) (p : TablePerms) : p.add w.toNat = p.add d.toNat := by
  simp only [TablePerms.add, h.field 62 61 (.inl (by decide)), h.bit 60 (by decide), h.bit 59 (by decide)]

theorem Up.full {d w : BitVec 64} (h : Up d w) (a : d.toNat.testBit 10 = true) : w = d := by
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k = 10
  · subst hk; rw [a]; exact h.2 a
  · exact h.1 k hk

/-- A valid last-level word has the "accessed" flag. -/
theorem leafFlag {k : Nat} (_ : k < 0x80000)
    (valid : (BitVec.ofNat 64 (leaf (k*4096))).toNat.testBit 0 = true) :
    (BitVec.ofNat 64 (leaf (k*4096))).toNat.testBit 10 = true := by
  unfold leaf at *
  cases pc : pageClass (k*4096) with
  | none => rw [pc] at valid; simp [Nat.testBit_eq_decide_div_mod_eq] at valid
  | some pair =>
    obtain ⟨w,x⟩ := pair
    cases w <;> cases x <;> simp [Nat.testBit_eq_decide_div_mod_eq] <;> omega

/-- No table word of the example has the "dirty" modifier. -/
theorem noDirty {j : Nat} (hj : j < 1028*512) : (ArchWitness.slot j).toNat.testBit 51 = false := by
  unfold ArchWitness.slot
  split
  · decide +kernel
  split
  · simp [Nat.testBit_eq_decide_div_mod_eq, root]; omega
  split
  · simp [Nat.testBit_eq_decide_div_mod_eq, root]; omega
  split
  · unfold leaf
    cases pc : pageClass ((j-2048)*4096) with
    | none => simp
    | some pair =>
      obtain ⟨w,x⟩ := pair
      cases w <;> cases x <;> simp [Nat.testBit_eq_decide_div_mod_eq] <;> omega
  · simp

variable {bt : ProgramWitness.Boot} {c : Cfg} {v : BitVec 64}

theorem level_le (n : Nat) : level n ≤ 3 := by unfold level; split <;> (try split) <;> (try split) <;> omega

/-- Every word a walk reads is one of the example's table words. -/
theorem slots (hc : Low c) (v : BitVec 64) : ∀ (fuel n : Nat) (tp : TablePerms), n < 1028 →
    ∀ d ∈ (c.walkFrom (memOf (stateOf bt)) v fuel (level n) (baseAt n) tp).1,
      ∃ j, j < 1028*512 ∧ d = atWord j
  | 0, _, _, _, d, hd => by simp [Cfg.walkFrom] at hd
  | fuel+1, n, tp, hn, d, hd => by
    obtain ⟨j, lo, hi, addr⟩ : ∃ j, n*512 ≤ j ∧ j < n*512+512 ∧ c.descAddr (level n) (baseAt n) v = atWord j :=
      ⟨_, Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.mod_lt _ (by decide)) _, indexAt hc v n _ (level_le n)⟩
    have oa := within hc (a := atWord j) (by unfold atWord root; omega)
    have rd : readDesc (memOf (stateOf bt)) false (atWord j) = ArchWitness.slot j := tableWord j (by omega)
    rw [Cfg.walkFrom] at hd
    simp only [addr, oa, hc.ee, rd, Bool.false_eq_true, ↓reduceIte] at hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨j, by omega, rfl⟩
    cases b0 : (ArchWitness.slot j).toNat.testBit 0 with
    | false => simp [b0] at hd
    | true =>
      by_cases low : level n < 3
      · obtain ⟨b1, mem⟩ := internal hc lo hi low b0
        obtain ⟨n', hn', e⟩ := (mem_tabs _).mp mem
        have el : level n' = level n + 1 := congrArg Prod.fst e
        have eb : baseAt n' = c.nextTable (ArchWitness.slot j).toNat := congrArg Prod.snd e
        have ne : (level n != 3) = true := by simp; omega
        simp only [b0, b1, ne, Bool.not_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte] at hd
        rw [← el, ← eb] at hd
        exact slots hc v fuel n' _ hn' d hd
      · have ne : (level n != 3) = false := by simp; have := level_le n; omega
        simp only [b0, ne, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hd
        split at hd
        · split at hd
          · cases hd
          split at hd
          · cases hd
          split at hd
          · cases hd
          split at hd <;> cases hd
        · cases hd

/-- A walk gives the same result when only the "accessed" flag of its words has changed. -/
theorem sameWalk (hc : Low c) (m : Translate.PhysMem) (v : BitVec 64) : ∀ (fuel n : Nat) (tp : TablePerms), n < 1028 →
    (∀ d ∈ (c.walkFrom (memOf (stateOf bt)) v fuel (level n) (baseAt n) tp).1,
      Up (readDesc (memOf (stateOf bt)) false d) (readDesc m false d)) →
    c.walkFrom m v fuel (level n) (baseAt n) tp =
      c.walkFrom (memOf (stateOf bt)) v fuel (level n) (baseAt n) tp
  | 0, _, _, _, _ => by simp only [Cfg.walkFrom]
  | fuel+1, n, tp, hn, h => by
    obtain ⟨j, lo, hi, addr⟩ : ∃ j, n*512 ≤ j ∧ j < n*512+512 ∧ c.descAddr (level n) (baseAt n) v = atWord j :=
      ⟨_, Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.mod_lt _ (by decide)) _, indexAt hc v n _ (level_le n)⟩
    have oa := within hc (a := atWord j) (by unfold atWord root; omega)
    have rd : readDesc (memOf (stateOf bt)) false (atWord j) = ArchWitness.slot j := tableWord j (by omega)
    have head : Up (ArchWitness.slot j) (readDesc m false (atWord j)) := by
      rw [← rd]
      apply h
      rw [Cfg.walkFrom]
      simp only [addr, oa, Bool.false_eq_true, ↓reduceIte]
      exact List.mem_cons_self
    generalize hw : readDesc m false (atWord j) = w at head
    cases b0 : (ArchWitness.slot j).toNat.testBit 0 with
    | false =>
      have b0' : w.toNat.testBit 0 = false := (head.bit 0 (by decide)).trans b0
      rw [Cfg.walkFrom, Cfg.walkFrom]
      simp only [addr, oa, hc.ee, rd, hw, b0, b0', Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    | true =>
      have b0' : w.toNat.testBit 0 = true := (head.bit 0 (by decide)).trans b0
      by_cases low : level n < 3
      · obtain ⟨b1, mem⟩ := internal hc lo hi low b0
        have b1' : w.toNat.testBit 1 = true := (head.bit 1 (by decide)).trans b1
        obtain ⟨n', hn', e⟩ := (mem_tabs _).mp mem
        have el : level n' = level n + 1 := congrArg Prod.fst e
        have eb : baseAt n' = c.nextTable (ArchWitness.slot j).toNat := congrArg Prod.snd e
        have ne : (level n != 3) = true := by simp; omega
        have tail := sameWalk hc m v fuel n' (if c.hpd then tp else tp.add (ArchWitness.slot j).toNat) hn'
          (fun d hd => h d (by
            rw [Cfg.walkFrom]
            simp only [addr, oa, hc.ee, rd, b0, b1, ne, Bool.not_true, Bool.and_self,
              Bool.false_eq_true, ↓reduceIte]
            rw [← el, ← eb]
            exact List.mem_cons_of_mem _ hd))
        rw [Cfg.walkFrom, Cfg.walkFrom]
        simp only [addr, oa, hc.ee, rd, hw, b0, b0', b1, b1', ne, Bool.not_true, Bool.and_self,
          Bool.false_eq_true, ↓reduceIte, head.next hc, head.add]
        rw [← el, ← eb, tail]
      · have ne : (level n != 3) = false := by simp; have := level_le n; omega
        have four : 4 ≤ n := by
          unfold level at low
          split at low <;> first | omega | split at low <;> first | omega | split at low <;> omega
        have sl : ArchWitness.slot j = BitVec.ofNat 64 (leaf ((j-2048)*4096)) := by
          rw [ArchWitness.slot, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left (by omega)]
        have full : (ArchWitness.slot j).toNat.testBit 10 = true := by
          rw [sl] at b0 ⊢
          exact leafFlag (by omega) b0
        have e : w = ArchWitness.slot j := head.full full
        rw [Cfg.walkFrom, Cfg.walkFrom]
        simp only [addr, oa, hc.ee, rd, hw, e, ne, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

variable (i : Fin 2) {t : State}

theorem startSlot {j : Nat} (hj : j < 1028*512) : readDesc (memOf (start i)) false (atWord j) = ArchWitness.slot j := by
  apply assemble
  intro k hk
  have ht : ArchWitness.tables (atWord j + k) := by unfold ArchWitness.tables atWord; omega
  have b : (start i).mem.get? (atWord j + k) = some (byteOf .ctKernel (atWord j + k)) := by
    have key : ¬ Shared.descriptor.key.contains (atWord j + k) := by
      unfold Card.Entry.Buffer.contains
      change ¬ (0x420010000 ≤ atWord j + k ∧ atWord j + k < 0x420010020)
      unfold atWord root; omega
    have msg : ¬ Shared.msgBuffer.contains (atWord j + k) := by
      unfold Card.Entry.Buffer.contains
      change ¬ (0x420020000 ≤ atWord j + k ∧ atWord j + k < 0x420020020)
      unfold atWord root; omega
    rw [start_mem, patch_other _ _ (by unfold atWord root; omega), Shared.outside i key msg]
    exact lookup (bt := .ctKernel) (.inl ht)
  rw [memOf_some b, byteOf, ite_eq_right (by unfold atWord; omega),
    show (atWord j + k - root)/8 = j by unfold atWord; omega,
    show (atWord j + k - root)%8 = k by unfold atWord; omega, Nat.mul_comm k 8]

/-- After any steps, every translation gives what it gave at the start. -/
theorem still (p : Walks (start i) t) {c : Cfg} (h : cfgAt cs v = some c) (a : Access) :
    cfgAt t v = some c ∧ translate c (memOf t) a v = translate c (memOf cs) a v := by
  have hs : cfgAt (Shared.state i) v = some c := (Shared.cfg i v).trans h
  have h0 : cfgAt (start i) v = some c := ((same i).cfg v).trans hs
  have tr : translate c (memOf (start i)) a v = translate c (memOf cs) a v :=
    ((same i).tr v c a hs).trans (Shared.translation i h a)
  by_cases stop : (c.epd || c.vaOutOfRange a v || c.e0pd) = true
  · refine ⟨(walked p h0 a [] (fun _ h => by cases h) (fun _ h => by cases h)).1, ?_⟩
    unfold translate
    rw [ite_eq_left stop, ite_eq_left stop]
  obtain ⟨d, hd, low⟩ := half (bt := .ctKernel) v
  have e := Option.some.inj (h.symm.trans hd)
  subst e
  have hc : Low c := by
    rcases low with ⟨_, l⟩ | ⟨_, bad⟩
    · exact l
    · simp [bad] at stop
  have root0 : c.walkFrom (memOf cs) v 4 c.startLevel c.tableBase0 {} =
      c.walkFrom (memOf cs) v 4 (level 0) (baseAt 0) {} := by
    rw [IsaWitness.ModelIface.Arch.L3A.Chain.startLevel0 hc.g4 hc.ia, hc.base]; rfl
  have reads : (translate c (memOf cs) a v).reads = (c.walkFrom (memOf cs) v 4 (level 0) (baseAt 0) {}).1 := by
    rw [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts.translate_reads c _ a _ stop, root0]
  have at' : ∀ d ∈ (c.walkFrom (memOf cs) v 4 (level 0) (baseAt 0) {}).1, ∃ j, j < 1028*512 ∧ d = atWord j :=
    slots (bt := .ctKernel) hc v 4 0 {} (by decide)
  obtain ⟨cfg, _, up, _⟩ := walked p h0 a (translate c (memOf (start i)) a v).reads (fun _ h => h) (by
    intro d hd
    rw [tr, reads] at hd
    obtain ⟨j, hj, rfl⟩ := at' d hd
    rw [hc.ee, startSlot i hj]
    exact noDirty hj)
  refine ⟨cfg, ?_⟩
  have walk := sameWalk (bt := .ctKernel) hc (memOf t) v 4 0 {} (by decide) (by
    intro d hd
    have hd' := hd
    obtain ⟨j, hj, rfl⟩ := at' d hd'
    have u := up (atWord j) (by rw [tr, reads]; exact hd)
    rw [hc.ee, startSlot i hj] at u
    have word : readDesc (memOf (stateOf .ctKernel)) false (atWord j) = ArchWitness.slot j := tableWord j (by omega)
    rw [word]
    exact u)
  have root1 : c.walkFrom (memOf t) v 4 c.startLevel c.tableBase0 {} =
      c.walkFrom (memOf cs) v 4 c.startLevel c.tableBase0 {} := by
    rw [IsaWitness.ModelIface.Arch.L3A.Chain.startLevel0 hc.g4 hc.ia, hc.base]
    exact walk
  unfold translate
  rw [root1]

/-- The program's memory map after any of its steps. -/
theorem mapStill (p : Walks (start i) t) : userMap t = userMap (start i) := by
  have go : ∀ {s : State}, Walks (start i) s → ∀ v, userMap s v = userMap cs v := by
    intro s q v
    obtain ⟨c, h, _⟩ := half (bt := .ctKernel) v
    have h' : cfgAt cs v = some c := h
    have f := (still i q h' ⟨true,false,false,true⟩).2
    have r := (still i q h' ⟨false,true,false,true⟩).2
    have w := (still i q h' ⟨false,false,true,true⟩).2
    have hs := (still i q h' ⟨false,true,false,true⟩).1
    simp only [userMap, readTranslation, fetchTranslation, UserTranslation.readTranslation,
      UserTranslation.fetchTranslation, el0ReadPA?, el0FetchPA?, el0Write?, hs, h', Option.map_some,
      Option.bind_eq_bind, Option.bind_some, f, r, w]
  exact funext fun v => (go p v).trans (go (.refl _) v).symm

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Inside
end
