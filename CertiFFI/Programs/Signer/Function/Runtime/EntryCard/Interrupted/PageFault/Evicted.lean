/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageFault.Walk

/-! The comparator's start state with the page of its two inputs unmapped: one last-level table
entry is zero, nothing else is changed. Every translation is the old one or a translation fault. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageFault
open CertiFFI.Card.Interrupt.Entry
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Start
open CertiFFI.Programs.Signer.Runtime.Seal CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open OSWitness.Machine OSWitness.Standard OSWitness.Linux OSWitness.Contract
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Cycle.Proof.User.Translation (ReadDescDisjoint)
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000

/-- The address lies on the page of the comparator's two inputs, 0x20010000. -/
def Gone (v : VA) : Prop := vpn v = 0x20010
instance (v : VA) : Decidable (Gone v) := inferInstanceAs (Decidable (_ = _))

/-- The physical address of that page's last-level table entry. -/
def pteAt : Nat := atWord (2048 + 0x20010)

/-- The eight bytes of the entry set to zero. -/
def unmap (m : ArchWitness.Memory) : ArchWitness.Memory :=
  (List.range 8).foldl (fun a i => a.insert (pteAt + i) 0#8) m

theorem unmap_get (m : ArchWitness.Memory) (p : Nat) :
    (unmap m).get? p = if pteAt ≤ p ∧ p < pteAt + 8 then some 0#8 else m.get? p := by
  unfold unmap
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, Std.ExtHashMap.get?_eq_getElem?,
    Std.ExtHashMap.getElem?_insert, beq_iff_eq]
  repeat' split
  all_goals first | rfl | omega

/-- The start state after Linux has taken the page away. -/
def sE : State := initial .comparator (unmap memC)

theorem sE_mem : sE.mem = unmap sC.mem := by rw [show sC.mem = memC from memP _ _]; exact memP _ _
theorem sE_regs : sE.regs = sC.regs := regsP _ _
theorem sE_reset : seeReset sE = sE := reset _

theorem descExt {m n : IsaWitness.Std.Translate.PhysMem} {a : Nat} (h : ∀ i < 8, m (a + i) = n (a + i)) :
    readDesc m false a = readDesc n false a := by
  unfold readDesc
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, h 0 (by decide), h 1 (by decide),
    h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide),
    h 6 (by decide), h 7 (by decide)]

theorem descZero {m : IsaWitness.Std.Translate.PhysMem} {a : Nat} (h : ∀ i < 8, m (a + i) = 0#8) :
    readDesc m false a = 0 := by
  rw [descExt (n := fun _ => 0#8) h]
  unfold readDesc
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] from rfl]
  simp

theorem memAt {s t : State} {p : Nat} (h : t.mem.get? p = s.mem.get? p) : memOf t p = memOf s p := by
  simp only [Std.ExtHashMap.get?_eq_getElem?] at h
  simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, h]

theorem upperC : Upper (memOf sC) := by
  intro j hj
  rw [← tableWord (bt := .comparator) j (by omega)]
  apply descExt
  intro i hi
  apply memAt (s := stateOf .comparator)
  rw [sC_mem]
  exact patch_other _ _ (.inr (by unfold atWord root; omega))

theorem upperE : Upper (memOf sE) := by
  intro j hj
  rw [← upperC j hj]
  apply descExt
  intro i hi
  apply memAt
  rw [sE_mem, unmap_get, ite_eq_right (by unfold pteAt atWord; omega)]

theorem zeroE {v : VA} (h : Gone v) : readDesc (memOf sE) false (atWord (2048 + vpn v)) = 0 := by
  rw [show vpn v = 0x20010 from h]
  apply descZero
  intro i hi
  have e : sE.mem.get? (atWord (2048 + 0x20010) + i) = some 0#8 := by
    rw [sE_mem, unmap_get, ite_eq_left (by unfold pteAt; omega)]
  simp only [Std.ExtHashMap.get?_eq_getElem?] at e
  simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, e, Option.getD_some]

theorem Gone.low {v : VA} (h : Gone v) : untag v < 2^31 := by
  unfold Gone vpn at h; omega

/-- `t` is `s` with the pages in `G` unmapped: outside `G` it translates alike, inside `G` every
translation is a fault that asks for no table update. The table words read are the same. -/
structure Cut (G : VA → Prop) (s t : State) : Prop where
  regs : t.regs = s.regs
  same : ∀ v c a, cfgAt s v = some c → ¬ G v →
    translate c (memOf t) a v = translate c (memOf s) a v
  gone : ∀ v c a, cfgAt s v = some c → G v →
    (translate c (memOf t) a v).alts = [⟨.fault .translation 3, none⟩]
  reads : ∀ v c a, cfgAt s v = some c →
    (translate c (memOf t) a v).reads = (translate c (memOf s) a v).reads
  present : ∀ p, (s.mem.get? p).isSome → (t.mem.get? p).isSome
  byte : ∀ v p, EntryY.translated s v p → t.mem.get? p = s.mem.get? p
  quiet : ∀ v c p u a, cfgAt s v = some c →
    okResult (translate c (memOf s) a v) = some (p,u) → u = none
  readable : ∀ v p, EntryY.translated s v p → el0ReadPA? s v = some p

theorem cut : Cut Gone sC sE := by
  have cfgC : ∀ v, cfgAt sC v = cfgAt compState v := Comparator.Start.same.cfg
  refine ⟨sE_regs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v c a hc out
    apply IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts.readSetLocal
      (hMF := inferInstance)
    intro d read i hi
    symm
    apply memAt
    rw [sE_mem, unmap_get]
    apply ite_eq_right
    rw [cfgC] at hc
    obtain ⟨c', hc', h⟩ := half (bt := .comparator) v
    have e := Option.some.inj (hc.symm.trans hc')
    subst e
    rcases h with ⟨lo, low⟩ | ⟨_, e⟩
    · rcases wordsW low upperC a lo d read with ⟨j, hj, rfl⟩ | ⟨_, rfl⟩
      · unfold pteAt atWord; omega
      · have : vpn v ≠ 0x20010 := out
        unfold pteAt atWord; omega
    · rw [IsaWitness.Std.Translate.translate_noleaf _ _ _ _ (by simp [e])] at read
      cases read
  · intro v c a hc g
    rw [cfgC] at hc
    obtain ⟨d, hd, low, tb⟩ := lowConfig (bt := .comparator) g.low
    have e := Option.some.inj (hc.symm.trans hd)
    subst e
    rw [goneW low tb upperE g.low (zeroE g) a]
  · intro v c a hc
    rw [cfgC] at hc
    by_cases g : Gone v
    · obtain ⟨d, hd, low, tb⟩ := lowConfig (bt := .comparator) g.low
      have e := Option.some.inj (hc.symm.trans hd)
      subst e
      rw [readsW low tb upperE g.low a, readsW low tb upperC g.low a]
    · have : translate c (memOf sE) a v = translate c (memOf sC) a v := by
        apply IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts.readSetLocal
          (hMF := inferInstance)
        intro d read i hi
        symm
        apply memAt
        rw [sE_mem, unmap_get]
        apply ite_eq_right
        obtain ⟨c', hc', h⟩ := half (bt := .comparator) v
        have e := Option.some.inj (hc.symm.trans hc')
        subst e
        rcases h with ⟨lo, low⟩ | ⟨_, e⟩
        · rcases wordsW low upperC a lo d read with ⟨j, hj, rfl⟩ | ⟨_, rfl⟩
          · unfold pteAt atWord; omega
          · have : vpn v ≠ 0x20010 := g
            unfold pteAt atWord; omega
        · rw [IsaWitness.Std.Translate.translate_noleaf _ _ _ _ (by simp [e])] at read
          cases read
      rw [this]
  · intro p h
    rw [sE_mem, unmap_get]
    split
    · rfl
    · exact h
  · intro v p tr
    have old := bootRead (bt := .comparator) (Comparator.Start.same.translated.mp tr)
    have lt := belowTables old
    rw [sE_mem, unmap_get, ite_eq_right (by unfold pteAt atWord root at *; omega)]
  · intro v c p u a hc o
    rw [cfgC] at hc
    rw [Comparator.Start.same.tr v c a hc] at o
    exact quiet0 v c p u a hc o
  · intro v p tr
    exact (Comparator.Start.same.readPA v).trans (views0 (Comparator.Start.same.translated.mp tr))

/-- No translation of the evicted state asks for a table update, whether it succeeds or faults. -/
theorem noUpdate {v : VA} {c : Cfg} (hc : cfgAt sE v = some c) (a : Access) :
    ∀ alt ∈ (translate c (memOf sE) a v).alts, alt.update = none := by
  intro alt mem
  have hC : cfgAt sC v = some c := by
    rw [← hc]; exact (IsaWitness.Release.TwoRun.cfgAt_sameRegs sE_regs v).symm
  by_cases g : Gone v
  · rw [cut.gone v c a hC g, List.mem_singleton] at mem
    rw [mem]
  have h0 : cfgAt compState v = some c := (Comparator.Start.same.cfg v).symm.trans hC
  rw [cut.same v c a hC g, Comparator.Start.same.tr v c a h0] at mem
  by_cases stop : (c.epd || c.vaOutOfRange a v || c.e0pd) = true
  · rw [IsaWitness.Std.Translate.translate_noleaf _ _ _ _ stop, List.mem_singleton] at mem
    rw [mem]
  obtain ⟨d, hd, hd'⟩ := half (bt := .comparator) v
  have e := Option.some.inj (h0.symm.trans hd)
  subst e
  rcases hd' with ⟨lo, low⟩ | ⟨_, x⟩
  · by_cases here : Present v
    · obtain ⟨d, hd, _, tb⟩ := lowConfig (bt := .comparator) here.1
      have e := Option.some.inj (h0.symm.trans hd)
      subst e
      obtain ⟨⟨w, x⟩, pc⟩ := Option.isSome_iff_exists.mp here.2
      rw [(translations (bt := .comparator) low tb here.1 pc a).2.2] at mem
      split at mem <;> (rw [List.mem_singleton] at mem; rw [mem]; first | done | rfl)
    · have lt : untag v < 2^48 := by
        unfold untag
        cases t : c.tbid && a.fetch <;>
          simp [Cfg.vaOutOfRange,Cfg.addrTop,t,low.tbi,low.ia,low.epd,low.e0pd,lo,field,
            Nat.shiftRight_eq_div_pow] at stop <;> omega
      obtain ⟨l, hl⟩ := miss (bt := .comparator) low lt here
      unfold ArchWitness.walk at hl
      generalize he : c.walkFrom (memOf (stateOf .comparator)) v 4 c.startLevel c.tableBase0 {} = p
        at hl
      obtain ⟨rs, p⟩ := p
      change p = _ at hl; subst p
      unfold translate at mem
      rw [ite_eq_right stop, he] at mem
      rw [List.mem_singleton.mp mem]
  · simp [x] at stop

namespace Cut
variable {G : VA → Prop} {s t : State} (h : Cut G s t)
include h

theorem cfg (v : VA) : cfgAt t v = cfgAt s v := IsaWitness.Release.TwoRun.cfgAt_sameRegs h.regs v

theorem noOk {v : VA} {c : Cfg} (hc : cfgAt s v = some c) (g : G v) (a : Access) :
    okResult (translate c (memOf t) a v) = none := by
  unfold okResult; rw [h.gone v c a hc g]

theorem readOff {v : VA} (g : ¬ G v) : el0ReadPA? t v = el0ReadPA? s v := by
  unfold el0ReadPA?; rw [h.cfg]
  cases e : cfgAt s v with
  | none => simp only [Option.bind_eq_bind, Option.bind_none]
  | some c => simp only [Option.bind_eq_bind, Option.bind_some, h.same v c _ e g]
theorem fetchOff {v : VA} (g : ¬ G v) : el0FetchPA? t v = el0FetchPA? s v := by
  unfold el0FetchPA?; rw [h.cfg]
  cases e : cfgAt s v with
  | none => simp only [Option.bind_eq_bind, Option.bind_none]
  | some c => simp only [Option.bind_eq_bind, Option.bind_some, h.same v c _ e g]
theorem writeOff {v : VA} (g : ¬ G v) : el0Write? t v = el0Write? s v := by
  unfold el0Write?; rw [h.cfg]
  cases e : cfgAt s v with
  | none => simp only [Option.bind_eq_bind, Option.bind_none]
  | some c => simp only [Option.bind_eq_bind, Option.bind_some, h.same v c _ e g]
theorem readGone {v : VA} (g : G v) : el0ReadPA? t v = none := by
  unfold el0ReadPA?; rw [h.cfg]
  cases e : cfgAt s v with
  | none => simp only [Option.bind_eq_bind, Option.bind_none]
  | some c => simp only [Option.bind_eq_bind, Option.bind_some, h.noOk e g, Option.bind_none]
theorem fetchGone {v : VA} (g : G v) : el0FetchPA? t v = none := by
  unfold el0FetchPA?; rw [h.cfg]
  cases e : cfgAt s v with
  | none => simp only [Option.bind_eq_bind, Option.bind_none]
  | some c => simp only [Option.bind_eq_bind, Option.bind_some, h.noOk e g, Option.bind_none]
theorem writeGone {v : VA} (g : G v) : el0Write? t v = none := by
  unfold el0Write?; rw [h.cfg]
  cases e : cfgAt s v with
  | none => simp only [Option.bind_eq_bind, Option.bind_none]
  | some c => simp only [Option.bind_eq_bind, Option.bind_some, h.noOk e g]
theorem byteGone {v : VA} (g : G v) : userMem t v = none := by
  change el0ReadByte? t v = none
  unfold el0ReadByte?; rw [h.cfg]
  cases e : cfgAt s v with
  | none => simp only [Option.bind_eq_bind, Option.bind_none]
  | some c => simp only [Option.bind_eq_bind, Option.bind_some, h.noOk e g, Option.bind_none]

/-- What still translates did so before, to the same place, and is not on a removed page. -/
theorem translated {v : VA} {p : Nat} (tr : EntryY.translated t v p) :
    ¬ G v ∧ EntryY.translated s v p := by
  have g : ¬ G v := by
    intro g
    unfold EntryY.translated Leak.el0WritePA? at tr
    rw [h.readGone g, h.fetchGone g, h.writeGone g] at tr
    rcases tr with x | x | x <;> cases x
  refine ⟨g, ?_⟩
  unfold EntryY.translated Leak.el0WritePA? at tr ⊢
  rwa [h.readOff g, h.fetchOff g, h.writeOff g] at tr

theorem back {v : VA} {p : Nat} (g : ¬ G v) (tr : EntryY.translated s v p) :
    EntryY.translated t v p := by
  unfold EntryY.translated Leak.el0WritePA? at tr ⊢
  rwa [h.readOff g, h.fetchOff g, h.writeOff g]

theorem readTr {v : VA} (g : ¬ G v) : readTranslation t v = readTranslation s v := by
  unfold readTranslation UserTranslation.readTranslation
  rw [h.cfg]
  cases e : cfgAt s v with
  | none => simp only [Option.map_none]
  | some c => simp only [Option.map_some, h.same v c _ e g]
theorem fetchTr {v : VA} (g : ¬ G v) : fetchTranslation t v = fetchTranslation s v := by
  unfold fetchTranslation UserTranslation.fetchTranslation
  rw [h.cfg]
  cases e : cfgAt s v with
  | none => simp only [Option.map_none]
  | some c => simp only [Option.map_some, h.same v c _ e g]
theorem mapOff {v : VA} (g : ¬ G v) : userMap t v = userMap s v := by
  unfold userMap
  rw [h.readTr g, h.fetchTr g, h.readOff g, h.fetchOff g, h.writeOff g]
theorem mapGone {v : VA} (g : G v) : userMap t v = none := by
  have bad : ∀ c a, cfgAt s v = some c → okAttrs (translate c (memOf t) a v) = none := by
    intro c a hc
    unfold okAttrs UserTranslation.okAttrs; rw [h.gone v c a hc g]
  unfold userMap readTranslation fetchTranslation UserTranslation.readTranslation
    UserTranslation.fetchTranslation
  rw [h.cfg]
  cases e : cfgAt s v with
  | none => simp [Option.filter]
  | some c => simp [Option.filter, bad c _ e]

theorem backed {p : Nat} (b : BackedRam s p) : BackedRam t p := ⟨h.present p b.1, b.2⟩

theorem byteOff {v : VA} {p : Nat} (g : ¬ G v) (r : el0ReadPA? s v = some p)
    (io : isMMIO p = false) : userMem t v = t.mem.get? p ∧ userMem s v = s.mem.get? p := by
  change el0ReadByte? t v = _ ∧ el0ReadByte? s v = _
  unfold el0ReadPA? at r
  unfold el0ReadByte?
  rw [h.cfg]
  cases e : cfgAt s v with
  | none => rw [e] at r; cases r
  | some c =>
    rw [e] at r
    simp only [Option.bind_eq_bind, Option.bind_some] at r ⊢
    rw [h.same v c _ e g]
    cases o : okResult (translate c (memOf s) ⟨false,true,false,true⟩ v) with
    | none => rw [o] at r; cases r
    | some q =>
      obtain ⟨q, u⟩ := q
      have n := h.quiet v c q u _ e o
      subst n
      rw [o] at r
      have eq : q = p := by simpa using r
      subst eq
      simp only [Option.bind_some, io]
      exact ⟨rfl, rfl⟩

theorem data (el : IsaWitness.Std.LdstKit.BigEnd.bigEndPre s.regs) (d : DataMemoryBacked s) :
    DataMemoryBacked t := by
  haveI := SveV1.stepSupplier
  refine ⟨fun v => ?_, ?_, ?_, ?_, ?_⟩
  · rw [h.cfg]; exact d.cfg v
  · intro v c hc a ha
    rw [h.cfg] at hc
    rw [h.reads v c a hc]
    exact fun x hx i hi => h.backed (d.walkBacked v c hc a ha x hx i hi)
  · intro v c hc a ha alt halt pa attrs ng gp out
    rw [h.cfg] at hc
    by_cases g : G v
    · rw [h.gone v c a hc g, List.mem_singleton] at halt
      subst halt; cases out
    rw [h.same v c a hc g] at halt
    obtain ⟨x, y⟩ := d.pageBacked v c hc a ha alt halt pa attrs ng gp out
    exact ⟨x, fun i hi => h.backed (y i hi)⟩
  · intro v c hc a ha wr alt halt pa attrs ng gp out v' c' hc' a'
    rw [h.cfg] at hc hc'
    by_cases g : G v
    · rw [h.gone v c a hc g, List.mem_singleton] at halt
      subst halt; cases out
    rw [h.same v c a hc g] at halt
    rw [h.reads v' c' a' hc']
    exact d.tablesProtected v c hc a ha wr alt halt pa attrs ng gp out v' c' hc' a'
  · intro k
    exact IsaWitness.Release.Export.S3RebuildMem.littleEndian_of_agree
      (by rw [h.regs]; exact fun l _ => LocAlg.copy_self l _) el (by rw [h.regs]; exact el)
      d.littleEndian k

theorem sep (d : ReadDescDisjoint s) : ReadDescDisjoint t := by
  intro x y c pa hc hx
  rw [h.cfg] at hc
  by_cases g : G x
  · rw [h.readGone g] at hx; cases hx
  rw [h.readOff g] at hx
  rw [h.reads y c _ hc]
  exact d x y c pa hc hx

theorem fetchBacked {v : VA} (d : IsaWitness.Release.Export.CodeFetchView.FetchBacked s v) : IsaWitness.Release.Export.CodeFetchView.FetchBacked t v := by
  intro c hc
  rw [h.cfg] at hc
  rw [h.reads v c _ hc]
  exact fun a ha i hi => ⟨h.present _ (d c hc a ha i hi).1, (d c hc a ha i hi).2⟩

/-- The access conditions hold for any kernel record with the same regions. -/
theorem access {F : VA → Prop} {k l : LinuxK} (r : l.regions = k.regions)
    (a : EntryY.AccessOK F k s) : EntryY.AccessOK F l t := by
  have al : ∀ {v x}, space.Allows k v x → space.Allows l v x := by
    intro v x y
    have e : space.region l v = space.region k v := congrFun r v
    cases x <;> (simp only [AddrSpaceSpec.Allows, e] at y ⊢; exact y)
  have mem : ∀ {v p}, F v → EntryY.translated t v p → userMem t v = t.mem.get? p := by
    intro v p hv tr
    obtain ⟨g, old⟩ := h.translated tr
    exact (h.byteOff g (h.readable v p old) (a.ram v p hv old).1.2).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v p hv x
    obtain ⟨g, _⟩ := h.translated (.inl x)
    exact ⟨al (a.read v p hv ((h.readOff g).symm.trans x)).1, mem hv (.inl x)⟩
  · intro v p hv x
    obtain ⟨g, _⟩ := h.translated (.inr (.inr x))
    exact al (a.fetch v p hv ((h.fetchOff g).symm.trans x))
  · intro v p hv x
    obtain ⟨g, _⟩ := h.translated (.inr (.inl x))
    unfold Leak.el0WritePA? at x
    rw [h.writeOff g] at x
    exact al (a.write v p hv x)
  · intro v p hv tr
    obtain ⟨g, old⟩ := h.translated tr
    obtain ⟨b, _, m, mm, rest⟩ := a.ram v p hv old
    have b' := h.backed b
    refine ⟨b', ?_, m, (h.mapOff g).trans mm, rest⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp b'.1
    change (userMem t v <|> OSWitness.Linux.space.stored l v) = t.mem.get? p
    rw [mem hv tr, hx]; rfl
  · intro v w p hv wr low tr
    obtain ⟨g, _⟩ := h.translated (.inr (.inl wr))
    unfold Leak.el0WritePA? at wr
    rw [h.writeOff g] at wr
    exact a.aliases v w p hv wr low (h.translated tr).2
  · intro v w p q hv tag x y
    exact a.tags v w p q hv tag (h.translated x).2 (h.translated y).2
  · intro v p low tr y c hc acc
    rw [h.cfg] at hc
    rw [h.reads y c acc hc]
    exact a.tables v p low (h.translated tr).2 y c hc acc

/-- Every address outside the removed pages reads as before. -/
theorem kept {v : VA} (g : ¬ G v) : userMem t v = userMem s v := by
  cases r : el0ReadPA? s v with
  | some p =>
    have by_ := h.byte v p (.inl r)
    cases io : isMMIO p with
    | false =>
      obtain ⟨x, y⟩ := h.byteOff g r io
      rw [x, y, by_]
    | true =>
      change el0ReadByte? t v = el0ReadByte? s v
      unfold el0ReadPA? at r
      unfold el0ReadByte?
      rw [h.cfg]
      cases e : cfgAt s v with
      | none => simp only [Option.bind_eq_bind, Option.bind_none]
      | some c =>
        rw [e] at r
        simp only [Option.bind_eq_bind, Option.bind_some] at r ⊢
        rw [h.same v c _ e g]
        cases o : okResult (translate c (memOf s) ⟨false,true,false,true⟩ v) with
        | none => simp only [Option.bind_none]
        | some q =>
          rw [o] at r
          have eq : q.1 = p := by simpa using r
          simp [eq, io, need]
  | none =>
    change el0ReadByte? t v = el0ReadByte? s v
    unfold el0ReadPA? at r
    unfold el0ReadByte?
    rw [h.cfg]
    cases e : cfgAt s v with
    | none => simp only [Option.bind_eq_bind, Option.bind_none]
    | some c =>
      rw [e] at r
      simp only [Option.bind_eq_bind, Option.bind_some] at r ⊢
      rw [h.same v c _ e g]
      cases o : okResult (translate c (memOf s) ⟨false,true,false,true⟩ v) with
      | none => simp only [Option.bind_none]
      | some q => rw [o] at r; simp at r
end Cut

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageFault
end
