/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageFault.Kernel
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Caller.Tables
public import CertiFFI.Card.Entry.InterruptedTwinMapped

/-! A start of the function `pick` in which no declared page is in memory: Linux has taken away the page with the code
of `pick` and `scale` and the page with the 32 stack bytes. Every condition of `AbsentStart` holds there. The
certificate for `pick` is applied to this start in tools/regressions/CallerAbsent.lean. -/

open IsaWitness.Release.Export.KitMem (TagEq)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Caller.Absent
open CertiFFI.Card.Interrupt.Entry
open CertiFFI.Programs.Signer.Runtime.EntryCard CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageFault (Upper Cut descExt descZero memAt wordsW readsW goneW)
open CertiFFI.Programs.Signer.Runtime.Seal CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
open CertiFFI.Card.Entry.Interrupted CertiFFI.Card.Entry.Interrupted.TwinPlan
open CertiFFI.Card.Entry.Interrupted.TwinKeys
open CertiFFI.Card.Entry.CallSafety.Claim (AbsentStart)
open CertiFFI.Card.Walk CertiFFI.Card.Interrupt
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open IsaWitness.Release.Export.KitMem (TagEq)
open OSWitness.Machine OSWitness.Standard OSWitness.Linux OSWitness.Contract
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Release.Export.CodeFetchView (codeWord)
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2500000

/-! ## The two pages are taken away -/
def codePage : Nat := 0x7db
def stackPageNo : Nat := 0x7000e
/-- The address lies on one of the two pages. -/
def Gone (v : VA) : Prop := vpn v = codePage ∨ vpn v = stackPageNo
instance (v : VA) : Decidable (Gone v) := inferInstanceAs (Decidable (_ ∨ _))
/-- The physical address of the last-level table entry of page `n`. -/
def slotOf (n : Nat) : Nat := atWord (2048 + n)
def zero8 (a : Nat) (m : ArchWitness.Memory) : ArchWitness.Memory :=
  (List.range 8).foldl (fun m i => m.insert (a + i) 0#8) m
theorem zero8_get (a : Nat) (m : ArchWitness.Memory) (p : Nat) :
    (zero8 a m).get? p = if a ≤ p ∧ p < a + 8 then some 0#8 else m.get? p := by
  unfold zero8
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, Std.ExtHashMap.get?_eq_getElem?,
    Std.ExtHashMap.getElem?_insert, beq_iff_eq]
  repeat' split
  all_goals first | rfl | omega
/-- A byte of one of the two table entries. -/
def Slot (p : Nat) : Prop :=
  (slotOf codePage ≤ p ∧ p < slotOf codePage + 8) ∨ (slotOf stackPageNo ≤ p ∧ p < slotOf stackPageNo + 8)
/-- Both table entries set to zero. -/
def unmap (m : ArchWitness.Memory) : ArchWitness.Memory := zero8 (slotOf stackPageNo) (zero8 (slotOf codePage) m)
theorem unmap_in (m : ArchWitness.Memory) {p : Nat} (h : Slot p) : (unmap m).get? p = some 0#8 := by
  unfold unmap; rw [zero8_get, zero8_get]
  rcases h with h | h
  · rw [ite_eq_left h]; split <;> rfl
  · rw [ite_eq_left h]
theorem unmap_out (m : ArchWitness.Memory) {p : Nat} (h : ¬ Slot p) : (unmap m).get? p = m.get? p := by
  unfold unmap Slot at *; rw [zero8_get, zero8_get, ite_eq_right (fun q => h (.inr q)), ite_eq_right (fun q => h (.inl q))]

/-- The start of `pick` after Linux has taken the two pages away. -/
def sG : State := mk (unmap memC)
theorem mk_mem (m : ArchWitness.Memory) : (mk m).mem = m := (edit_mem _ _ _).trans rfl
theorem sG_mem : sG.mem = unmap sC.mem := by
  rw [show sC.mem = memC by rw [sC_mk]; exact mk_mem _]; exact mk_mem _
theorem regsMk (m : ArchWitness.Memory) : (mk m).regs = (mk ∅).regs := rfl
theorem sG_regs : sG.regs = sC.regs := by rw [sC_mk]; exact (regsMk _).trans (regsMk _).symm
theorem sG_reset : seeReset sG = sG := reset _

theorem upperC : Upper (memOf sC) := by
  intro j hj
  exact startSlot (by omega)
theorem upperG : Upper (memOf sG) := by
  intro j hj
  rw [← upperC j hj]
  apply descExt
  intro i hi
  apply memAt
  rw [sG_mem, unmap_out _ (by unfold Slot slotOf atWord codePage stackPageNo; omega)]
theorem zeroG {v : VA} (h : Gone v) : readDesc (memOf sG) false (atWord (2048 + vpn v)) = 0 := by
  apply descZero
  intro i hi
  have e : sG.mem.get? (atWord (2048 + vpn v) + i) = some 0#8 := by
    rw [sG_mem, unmap_in]
    unfold Slot slotOf
    rcases h with h | h
    · exact .inl (by rw [h]; omega)
    · exact .inr (by rw [h]; omega)
  simp only [Std.ExtHashMap.get?_eq_getElem?] at e
  simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, e, Option.getD_some]
theorem Gone.low {v : VA} (h : Gone v) : untag v < 2^31 := by
  unfold Gone vpn codePage stackPageNo at h; omega
theorem outside {v : VA} (h : ¬ Gone v) {i : Nat} (hi : i < 8) : ¬ Slot (atWord (2048 + vpn v) + i) := by
  unfold Gone at h; unfold Slot slotOf atWord; omega

/-- Outside the two pages everything is translated as before. -/
theorem sameOff {v : VA} {c : Cfg} (a : Access) (hc : cfgAt sC v = some c) (out : ¬ Gone v) :
    translate c (memOf sG) a v = translate c (memOf sC) a v := by
  apply IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts.readSetLocal (hMF := inferInstance)
  intro d read i hi
  symm
  apply memAt
  rw [sG_mem]
  apply unmap_out
  rw [cfgC] at hc
  obtain ⟨c', hc', h⟩ := half (bt := .seal) v
  have e := Option.some.inj (hc.symm.trans hc')
  subst e
  rcases h with ⟨lo, low⟩ | ⟨_, e⟩
  · rcases wordsW low upperC a lo d read with ⟨j, hj, rfl⟩ | ⟨_, rfl⟩
    · unfold Slot slotOf atWord codePage stackPageNo; omega
    · exact outside out hi
  · rw [IsaWitness.Std.Translate.translate_noleaf _ _ _ _ (by simp [e])] at read
    cases read

theorem tr0 {v : VA} {p : Nat} (h : EntryY.translated sC v p) : EntryY.translated (stateOf .seal) v p := by
  have h := same.translated.mp h
  simpa only [EntryY.translated, Leak.el0WritePA?, el0ReadPA?, el0FetchPA?, el0Write?, cfgEq, memEq] using h

theorem cut : Cut Gone sC sG := by
  refine ⟨sG_regs, fun v c a hc out => sameOff a hc out, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v c a hc g
    rw [cfgC] at hc
    obtain ⟨d, hd, low, tb⟩ := lowConfig (bt := .seal) g.low
    have e := Option.some.inj (hc.symm.trans hd)
    subst e
    rw [goneW low tb upperG g.low (zeroG g) a]
  · intro v c a hc
    by_cases g : Gone v
    · rw [cfgC] at hc
      obtain ⟨d, hd, low, tb⟩ := lowConfig (bt := .seal) g.low
      have e := Option.some.inj (hc.symm.trans hd)
      subst e
      rw [readsW low tb upperG g.low a, readsW low tb upperC g.low a]
    · rw [sameOff a hc g]
  · intro p h
    rw [sG_mem]
    by_cases q : Slot p
    · rw [unmap_in _ q]; rfl
    · rw [unmap_out _ q]; exact h
  · intro v p tr
    have lt := belowTables (bootRead (bt := .seal) (tr0 tr))
    rw [sG_mem, unmap_out _ (by unfold Slot slotOf atWord codePage stackPageNo; omega)]
  · intro v c p u a hc o
    rw [cfgC] at hc
    have hs := (cfgEq v).trans hc
    rw [same.tr v c a hs] at o
    exact s0_quiet a v c p u hs o
  · intro v p tr
    exact (same.readPA v).trans (s0_views (same.translated.mp tr))

/-- The kernel record while the pages are away: Linux keeps their bytes. -/
def kernelG : LinuxK :=
  { kernel with stored := fun v => if Gone v then space.content kernel (userSide sC) v else kernel.stored v }

theorem contentG (v : VA) :
    space.content kernelG (userSide sG) v = space.content kernel (userSide sC) v := by
  change (userMem sG v <|> kernelG.stored v) = _
  by_cases g : Gone v
  · rw [cut.byteGone g]
    exact ite_eq_left g
  · rw [cut.kept g]
    have e : kernelG.stored v = kernel.stored v := ite_eq_right g
    rw [e]; rfl

/-! ## What the caller and the system provide -/
theorem dataG : DataMemoryBacked sG := by
  have r := sC_run
  have c := sC_chip
  exact cut.data ⟨r.el0, r.aarch64, c.noAArch32Above, c.aa64el0⟩ sC_data

theorem entryG : CertiFFI.Card.Entry.Interrupted.Entry Declared kernelG sG where
  core := ⟨_, by rw [sG_regs]; exact startCore⟩
  chip := (chip _).chip
  os := by rw [sG_reset]; exact maintained _ dataG
  «run» := by rw [sG_reset]; exact entryRun _
  host := host _
  access := cut.access (k := kernel) (l := kernelG) rfl sC_access

theorem regs0 : sG.regs = (mk ∅).regs := regsMk _
theorem poisedG : Poised sG where
  quiet := by
    rw [regs0]; unfold IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend; decide +kernel
  next := by rw [sG_reset]; rfl
  scope := by
    have scope : IsaWitness.Std.Cycle.Proof.CfgScope (mk ∅) := by
      unfold IsaWitness.Std.Cycle.Proof.CfgScope; decide +kernel
    rw [sG_reset]
    unfold IsaWitness.Std.Cycle.Proof.CfgScope at scope ⊢
    rw [regs0]; exact scope
  emulator := by rw [sG_reset]; exact emulator _
  counts := by rw [sG_reset]; exact user _
  branch := .inl (by rw [regs0]; decide +kernel)

/-! ## The declared memory: the code of both functions and 32 stack bytes -/
/-- What is used of each declared address. All of it looks at the address without its top byte. -/
def Fine (code : Bool) (v : VA) : Prop :=
  untag v < 2^31 ∧ (untag v < 0x60000000 ∨ 0x60012000 ≤ untag v) ∧ vpn v = (if code then codePage else stackPageNo) ∧
    pageClass (vpn v * 4096) = some (!code, code) ∧ isMMIO (physAt v) = false
instance (b : Bool) (v : VA) : Decidable (Fine b v) := by unfold Fine; infer_instance

theorem fineCode : ∀ i : Fin 60, Fine true (pcC + BitVec.ofNat 64 i.val) ∧
    base ≤ physAt (pcC + BitVec.ofNat 64 i.val) ∧ physAt (pcC + BitVec.ofNat 64 i.val) = base + i.val := by decide +kernel
theorem fineStack : ∀ i : Fin 32, Fine false (low + BitVec.ofNat 64 i.val) := by decide +kernel
theorem mappedAll : (∀ i : Fin 60, (pageClass (page (pcC + BitVec.ofNat 64 i.val))).isSome = true) ∧
    ∀ i : Fin 32, (pageClass (page (low + BitVec.ofNat 64 i.val))).isSome = true := by decide +kernel

theorem Fine.congr {b : Bool} {v u : VA} (e : untag v = untag u) (h : Fine b u) : Fine b v := by
  unfold Fine vpn physAt at *; rw [e]; exact h
theorem Fine.gone {b : Bool} {v : VA} (h : Fine b v) : Gone v := by
  cases b
  · exact .inr h.2.2.1
  · exact .inl h.2.2.1
theorem untagEq {v u : VA} (h : TagEq v u) : untag v = untag u := by
  have h := congrArg BitVec.toNat h
  unfold IsaWitness.Release.Export.KitMem.untag at h
  rw [BitVec.toNat_and, BitVec.toNat_and] at h
  have m : (0x00ffffffffffffff#64).toNat = 2 ^ 56 - 1 := by decide
  rw [m, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod] at h
  exact h

/-- A declared address, with any top byte, and its plain address. -/
theorem plain {v : VA} (h : TagClosed Declared v) : ∃ b, Fine b v := by
  obtain ⟨u, m, e⟩ := h
  have e := untagEq e
  rcases m with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact ⟨true, (fineCode ⟨i, hi⟩).1.congr e⟩
  · exact ⟨false, (fineStack ⟨i, hi⟩).congr e⟩

/-- The byte of a declared address, before the pages were taken away. -/
theorem byteC {b : Bool} {v : VA} (h : Fine b v) : userMem sC v = sC.mem.get? (physAt v) := by
  have r := (views (bt := .seal) h.1 h.2.2.2.1).1
  have r0 : el0ReadPA? s0 v = some (physAt v) := by
    have e : el0ReadPA? s0 v = el0ReadPA? (stateOf .seal) v := by simp only [el0ReadPA?, cfgEq, memEq]
    rw [e]; exact r
  exact (same.byte r0 h.2.2.2.2).1
theorem present {v : VA} (declared : TagClosed Declared v) : (userMem sC v).isSome = true := by
  obtain ⟨u, m, tag⟩ := declared
  have e := untagEq tag
  have both : ∃ b, Fine b u ∧ (pageClass (page u)).isSome = true := by
    rcases m with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ⟨true, (fineCode ⟨i, hi⟩).1, mappedAll.1 ⟨i, hi⟩⟩
    · exact ⟨false, fineStack ⟨i, hi⟩, mappedAll.2 ⟨i, hi⟩⟩
  obtain ⟨b, h, pg⟩ := both
  rw [byteC (h.congr e), show physAt v = physAt u by unfold physAt; rw [e]]
  apply same.present
  rw [s0_mem]
  have old := (views (bt := .seal) h.1 h.2.2.2.1).2.2.2
  have here := (readbackOf (bt := .seal) u pg).1
  have w : (stateOf .seal).mem.get? (physAt u) = some (virtualByte u) := old.symm.trans here
  exact (congrArg Option.isSome w).trans rfl

/-- What the process owns at a declared address, in memory or kept by Linux. -/
theorem contentAt {b : Bool} {v : VA} (declared : TagClosed Declared v) (h : Fine b v) :
    CertiFFI.Card.Interrupt.content kernelG sG v = sC.mem.get? (physAt v) := by
  refine (contentG v).trans ?_
  change (userMem sC v <|> kernel.stored v) = _
  rw [← byteC h]
  obtain ⟨x, e⟩ := Option.isSome_iff_exists.mp (present declared)
  rw [e]; rfl

theorem regionOf {b : Bool} {v : VA} (h : Fine b v) : space.region kernelG v = some ⟨⟨true, !b, b⟩, .anon⟩ := by
  change region v = _
  have lt := h.1
  have off := h.2.1
  have e : untag v = v.toNat ∨ 2 ^ 56 ≤ v.toNat := by unfold untag; omega
  unfold region
  rw [ite_eq_right (by omega), ite_eq_right (by omega), h.2.2.2.1]; rfl

/-- No declared byte is in memory at the start, neither code nor stack. -/
theorem absent {v : VA} (h : TagClosed Declared v) : el0ReadByte? sG v = none :=
  cut.byteGone (plain h).choose_spec.gone

theorem numberOf {c : Cfg} (hc : Low c) {v : VA} (h : untag v < 2^48) : pageNo c v = vpn v := by
  unfold pageNo vpn untag at *
  rw [hc.ia, hc.g4]
  change _ / 4096 = _
  omega

theorem Fine.other {b d : Bool} {v u : VA} (f : Fine b v) (g : Fine d u) (e : vpn v = vpn u) : b = d := by
  have x := f.2.2.1
  have y := g.2.2.1
  rw [e, y] at x
  revert x
  cases b <;> cases d <;> decide

/-- Every condition of `AbsentStart` holds here. -/
theorem start : ∃ c, AbsentStart env Declared kernelG c [codePage, stackPageNo] sG := by
  obtain ⟨c, cfg, hc, _⟩ := lowConfig (bt := .seal) (v := 0#64) (by decide)
  have num : ∀ {b v}, Fine b v → pageNo c v = vpn v := fun h => numberOf hc (by have := h.1; omega)
  have at0 : sG.regs._PC = pcC := by rw [sG_regs]; exact sC_pc
  refine ⟨c, entryG, poisedG, ⟨_, ⟨0, by decide, by rw [at0]; exact (BitVec.add_zero _).symm, rfl⟩⟩,
    ((cut.cfg _).trans (cfgC _)).trans cfg, ⟨hc.epd, hc.e0pd, 0, by decide, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hc.mair
    change (BitVec.ofNat 8 (field c.mair.toNat 7 0)).toNat >>> 4 ≠ 0
    rw [this]; decide
  · rw [hc.base]
    exact Nat.lt_of_lt_of_le (by decide : _ < 2 ^ 36) (Nat.pow_le_pow_right (by decide) hc.oa.1)
  · intro v h _
    obtain ⟨b, f⟩ := plain h
    refine ⟨?_, ?_⟩
    · rw [num f, f.2.2.1]
      cases b <;> simp
    · rw [hc.ia]; have := f.1; unfold untag at this; omega
  · rw [hc.g4]
    refine Nat.le_trans (by decide : _ ≤ 2 ^ 36) (Nat.pow_le_pow_right (by decide) ?_)
    have := hc.oa.1; omega
  · intro v h _
    obtain ⟨b, f⟩ := plain h
    rw [contentAt h f, ← byteC f]; exact present h
  · intro v u hv hu t
    obtain ⟨b, f⟩ := plain hv
    obtain ⟨d, g⟩ := plain hu
    rw [contentAt hv f, contentAt hu g]
    unfold physAt; rw [show untag v = untag u from t]
  · intro v h
    obtain ⟨b, f⟩ := plain h
    exact ⟨_, regionOf f, rfl⟩
  · intro v u a hv hu _ _ e al
    obtain ⟨b, f⟩ := plain hv
    obtain ⟨d, g⟩ := plain hu
    rw [num f, num g] at e
    have same := f.other g e
    subst same
    have rg : space.region kernelG v = space.region kernelG u := (regionOf f).trans (regionOf g).symm
    cases a <;> (obtain ⟨q, hq, ok⟩ := al; exact ⟨q, rg.symm.trans hq, ok⟩)
  · rintro p w ⟨i, ne, rfl, rfl⟩
    have spot : ∀ j < 4, pcC + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j = pcC + BitVec.ofNat 64 (4 * i.val + j) := by
      intro j _; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine ⟨word_aligned i, word_static i.val i.isLt ne, ⟨fun j => codeB (4 * i.val + j), word_bytes i, ?_⟩, ?_⟩
    · intro j hj
      rw [spot j hj]
      obtain ⟨f, _, pa⟩ := fineCode ⟨4 * i.val + j, by omega⟩
      rw [contentAt ⟨_, .inl ⟨_, by omega, rfl⟩, rfl⟩ f, pa, sC_mem, put_get, ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · intro j hj
      rw [spot j hj]
      exact ⟨_, regionOf (fineCode ⟨4 * i.val + j, by omega⟩).1, rfl⟩

/-- What Linux keeps for a declared address does not depend on the top byte. -/
theorem storedTag (v u : VA) (hv : TagClosed Declared v) (hu : TagClosed Declared u) (tag : TagAlias v u) :
    kernelG.stored v = kernelG.stored u := by
  obtain ⟨b, f⟩ := plain hv
  obtain ⟨d, g⟩ := plain hu
  have at_ : ∀ {b : Bool} {w : VA}, TagClosed Declared w → Fine b w → kernelG.stored w = sC.mem.get? (physAt w) := by
    intro b w hw fw
    refine Eq.trans (ite_eq_left fw.gone) ?_
    refine Eq.trans ?_ (contentAt hw fw)
    exact (contentG w).symm
  rw [at_ hv f, at_ hu g]
  unfold physAt; rw [show untag v = untag u from tag]

/-- The same start, from the user's conditions (`Mapped`, `CodeImage`) and what is assumed about Linux: rights for whole
pages and contents that do not depend on the top byte (`PageWise`), and that the processor ignores that byte (`c.tbi`).
The third, that the contents of a missing page are fixed, is in `Mapped.known` and `CodeImage`. -/
theorem mappedStart :
    ∃ c : Cfg, CertiFFI.Card.Entry.CallSafety.Claim.PageWise Declared kernelG (granuleBits c.tgx) ∧ c.tbi = true ∧
      CertiFFI.Card.Entry.CallSafety.Claim.Mapped env Declared kernelG sG ∧
      CertiFFI.Card.Entry.CallSafety.Claim.CodeImage env kernelG sG ∧
      AbsentStart env Declared kernelG c [codePage, stackPageNo] sG := by
  obtain ⟨c, h⟩ := start
  have tbi : c.tbi = true := by
    obtain ⟨d, cfg, hc, _⟩ := lowConfig (bt := .seal) (v := 0#64) (by decide)
    have eq := h.cfg.symm.trans (((cut.cfg _).trans (cfgC _)).trans cfg)
    cases eq
    exact hc.tbi
  have low : ∀ v, TagClosed Declared v → v.getLsbD 55 = false := by
    intro v hv
    obtain ⟨b, f⟩ := plain hv
    have := f.1
    unfold untag at this
    simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]; omega
  obtain ⟨linux, maps, code⟩ := h.mappedExample low storedTag
  exact ⟨c, linux, tbi, maps, code, maps.absentTBI h.entry h.poised h.first h.cfg h.enabled h.base
    h.pages h.room linux tbi code⟩

/-- `pick` may write its stack bytes. -/
theorem stackMay : ∀ j < 32, space.Allows kernelG (low + BitVec.ofNat 64 j) .write ∧
    ¬ space.Allows kernelG (low + BitVec.ofNat 64 j) .exec := by
  intro j hj
  have r := regionOf (fineStack ⟨j, hj⟩)
  refine ⟨⟨_, r, rfl⟩, ?_⟩
  rintro ⟨q, hq, ok⟩
  cases Option.some.inj (r.symm.trans hq)
  cases ok

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Caller.Absent
end
