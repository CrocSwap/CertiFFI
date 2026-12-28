/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.InterruptedClaim
public import CertiFFI.Card.Interrupt.Entry.Interrupted.OthersWrite

/-! What the memory built for the twin provides. One proof builds such a memory, another one derives the conditions on
the memory from it. Nothing here shows that it exists. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.Interrupted
open Sail ArmFull ArmFull.Functions
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Rules.Release.Export
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers SveV1.stepSupplier
set_option autoImplicit false
set_option maxRecDepth 40000

/-- `t` has the registers of `s` and a memory of its own. `Page` are the addresses on the mapped pages, `place` their
physical addresses, `w` and `x` the pages that may be written and executed, `Table` the bytes of the page tables. -/
structure Built (F : VA → Prop) (k : LinuxK) (s t : State) (Page : VA → Prop) (place : VA → Nat) (w x : VA → Bool)
    (Table : Nat → Prop) : Prop where
  same : t = { s with mem := t.mem }
  covers : ∀ v, F v → v.getLsbD 55 = false → Page v
  /-- Every translation of the lower half that can succeed ends at the place of a mapped page, with its rights. It has
  no other result and changes no descriptor. -/
  only : ∀ v c a, v.getLsbD 55 = false → cfgAt t v = some c →
    ∀ alt ∈ (translate c (memOf t) a v).alts, ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp →
      Page v ∧ pa = place v ∧ attrs.device = false ∧ alt.update = none ∧ (translate c (memOf t) a v).alts = [alt] ∧
        (a.fetch = true → x v = true) ∧ (a.fetch = false → a.write = true → w v = true)
  /-- An address that some access reaches can also be read. -/
  readable : ∀ v c a, v.getLsbD 55 = false → cfgAt t v = some c →
    (∃ alt ∈ (translate c (memOf t) a v).alts, ∃ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp) →
    ∀ b : IsaWitness.Std.Translate.Access, b.fetch = false → b.write = false →
      ∃ attrs nG gp, (translate c (memOf t) b v).alts = [⟨.ok (place v) attrs nG gp, none⟩] ∧ attrs.device = false
  /-- Every access that the rights allow succeeds, if the address is in range. -/
  hit : ∀ v c a, v.getLsbD 55 = false → cfgAt t v = some c → Page v → c.vaOutOfRange a v = false →
    (a.fetch = true → x v = true) → (a.fetch = false → a.write = true → w v = true) →
      ∃ attrs nG gp, (translate c (memOf t) a v).alts = [⟨.ok (place v) attrs nG gp, none⟩] ∧ attrs.device = false
  reads : ∀ v c a, cfgAt t v = some c → ∀ d ∈ (translate c (memOf t) a v).reads, ∀ i < 8, Table (d + i)
  apart : ∀ v, Page v → ¬ Table (place v)
  alias : ∀ v u, Page v → Page u → (place v = place u ↔ TagAlias v u)
  ram : ∀ v, Page v → BackedRam t (place v)
  /-- The whole 4 KiB around a mapped address is memory, and holds no byte of a table. -/
  whole : ∀ v, Page v → pageBase (place v) + 4096 ≤ 2 ^ 56 ∧ ∀ i < 4096, BackedRam t (pageBase (place v) + i)
  separate : ∀ v, Page v → ∀ a, Table a → pageBase a ≠ pageBase (place v)
  tableRam : ∀ a, Table a → BackedRam t a
  /-- The pages carry the mark for branch targets that the real start gives. -/
  guard : GuardTemplate s t
  /-- The declared bytes have the content of the real start. -/
  bytes : ∀ v, F v → v.getLsbD 55 = false → ∃ b, t.mem.get? (place v) = some b ∧ Interrupt.content k s v = some b
  /-- Linux allows what the pages allow, at every declared byte. -/
  mayRead : ∀ v, F v → space.Allows k v .read
  mayWrite : ∀ v, F v → w v = true → space.Allows k v .write
  mayFetch : ∀ v, F v → x v = true → space.Allows k v .exec

/-- To prove: a built memory meets the conditions on the memory. -/
def BuiltAccess : Prop :=
  ∀ (F : VA → Prop) (k : LinuxK) (s t : State) (Page : VA → Prop) (place : VA → Nat) (w x : VA → Bool)
    (Table : Nat → Prop), EntryY.Closed F → UpperBlocked t → Built F k s t Page place w x Table → EntryY.AccessOK F k t

/-! ## The conditions on the machine -/

variable {F : VA → Prop} {k : LinuxK} {entry s t : State} {Page : VA → Prop} {place : VA → Nat} {w x : VA → Bool}
  {Table : Nat → Prop}

/-- `s` with another memory. -/
def remade (s : State) (m : Std.ExtHashMap Nat (BitVec 8)) : State := { s with mem := m }

theorem remade_cfg (s : State) (m : Std.ExtHashMap Nat (BitVec 8)) (v : VA) : cfgAt (remade s m) v = cfgAt s v :=
  IsaWitness.Release.TwoRun.cfgAt_with_mem s _ v

theorem remade_early {m : Std.ExtHashMap Nat (BitVec 8)} (h : EarlyControls s) : EarlyControls (remade s m) := by
  obtain ⟨⟨el, a64, a64el0, no32, impl, sec, census, see, tx, ⟨soft, off, quiet, cyc⟩⟩, noReset, noStep, legal, config, sync, ns, tge, irq,
    dit, ssbs, bti, gcs⟩ := h
  exact ⟨⟨el, a64, a64el0, no32, impl, sec, census, see, tx,
    ⟨soft, IsaWitness.ModelIface.Step.DebugOffRegs.debugOff_of_regs (s := s) rfl off, quiet, cyc⟩⟩, noReset, noStep, legal, config, sync, ns, tge, irq,
    dit, ssbs, bti, gcs⟩

/-- In the upper half no translation succeeds. -/
theorem upper_fault (up : UpperBlocked t) {v : VA} {c : Cfg} (hi : v.getLsbD 55 = true) (h : cfgAt t v = some c)
    (a : IsaWitness.Std.Translate.Access) : ∀ alt ∈ (translate c (memOf t) a v).alts, ∀ pa attrs nG gp,
      alt.outcome ≠ .ok pa attrs nG gp := by
  have e := up v c h hi
  intro alt ha pa attrs nG gp ok
  simp only [translate, e, Bool.or_true, ite_true, List.mem_singleton] at ha
  subst ha
  cases ok

theorem Built.profile (b : Built F k s t Page place w x Table) (old : MachineProfile s s) : MachineProfile s t := by
  obtain ⟨m, e⟩ : ∃ m, t = remade s m := ⟨t.mem, b.same⟩
  have f := WalkFrame.reset t
  have cfg (v : VA) : cfgAt t v = cfgAt s v := by rw [e]; exact remade_cfg s m v
  obtain ⟨⟨tpl, _, upper, host, tbi, next⟩, early, back, mem⟩ := old
  have up : UpperBlocked t := fun v c h => upper v c ((cfg v).symm.trans h)
  have same : resetSeeV42 t = remade (resetSeeV42 s) m := by rw [e]; rfl
  have regs : (resetSeeV42 t).regs = (resetSeeV42 s).regs := by rw [same]; rfl
  have mt : memOf (resetSeeV42 t) = memOf t := rfl
  have low {v : VA} {c : Cfg} (h : cfgAt t v = some c) {a : IsaWitness.Std.Translate.Access} {alt : Alt}
      (ha : alt ∈ (translate c (memOf t) a v).alts) {pa attrs nG gp} (ok : alt.outcome = .ok pa attrs nG gp) :
      v.getLsbD 55 = false := by
    cases hi : v.getLsbD 55 with
    | false => rfl
    | true => exact absurd ok (upper_fault up hi h a alt ha pa attrs nG gp)
  refine ⟨⟨⟨?_, ?_⟩, b.guard, up, fun v c h => host v c ((cfg v).symm.trans h),
    fun v c lo h => tbi v c lo ((cfg v).symm.trans h), ?_⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [regs]; exact tpl.fields
  · rw [regs]; exact tpl.debug
  · rw [regs]; exact next
  · rw [same]; exact remade_early early
  · intro va; rw [f.cfg, cfg, ← (WalkFrame.reset s).cfg]; exact back.cfg va
  · intro va c h a _ d hd i hi
    exact b.tableRam _ (b.reads va c a ((f.cfg va).symm.trans h) d hd i hi)
  · intro va c h a _ alt ha pa attrs nG gp ok
    have h := (f.cfg va).symm.trans h
    obtain ⟨on, rfl, _⟩ := b.only va c a (low h ha ok) h alt ha pa attrs nG gp ok
    exact b.whole va on
  · intro va c h a _ _ alt ha pa attrs nG gp ok va' c' h' a' d hd
    have h := (f.cfg va).symm.trans h
    have rd := b.reads va' c' a' ((f.cfg va').symm.trans h') d hd
    obtain ⟨on, rfl, _⟩ := b.only va c a (low h ha ok) h alt ha pa attrs nG gp ok
    exact ⟨b.separate va on _ (rd 7 (by omega)), b.separate va on _ (rd 0 (by omega))⟩
  · have u := early.ready
    rw [same]
    exact IsaWitness.Release.Export.S3RebuildMem.littleEndian_of_agree (a := resetSeeV42 s) (b := remade (resetSeeV42 s) m)
      (fun l _ => IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_refl
        (l := l) (r := (resetSeeV42 s).regs) l (List.mem_singleton_self l))
      ⟨u.el0, u.aarch64, u.noAArch32Above, u.aa64el0⟩ ⟨u.el0, u.aarch64, u.noAArch32Above, u.aa64el0⟩ back.littleEndian
  · rw [same]
    exact ⟨mem.1, mem.2, IsaWitness.Release.Export.S3RebuildCfg.noAlignCheck_of_agree (a := resetSeeV42 s)
      (fun l _ => IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_refl
        (l := l) (r := (resetSeeV42 s).regs) l (List.mem_singleton_self l))
      early.ready.el0 early.ready.noAArch32Above ⟨0, back.cfg 0⟩ mem.3⟩

end CertiFFI.Card.Entry.Interrupted
end
