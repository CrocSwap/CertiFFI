/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.ReadAlias
public import CertiFFI.Card.Interrupt.Stored
public import OSWitness.Standard.V1EntryY

/-! Transfer the entry access profile through one committed cycle.
Attribute updates need only preserve the PA and device classification. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open IsaWitness.Std (State)
open IsaWitness.Std.Translate
set_option autoImplicit false

variable {P : VA → Prop} {l : LinuxK} {s t : State}

theorem accessOfY (h : EntryY.AccessOK (TagClosed P) l s) : Access P l s :=
  ⟨fun v a hv tr => (h.ram v a hv tr).2.1,
    fun v w a hv => h.aliases v w a (.inl hv)⟩

structure Mapping (P : VA → Prop) (s t : State) : Prop where
  read : ∀ v, el0ReadPA? t v = el0ReadPA? s v
  fetch : ∀ v, el0FetchPA? t v = el0FetchPA? s v
  write : ∀ v, IsaWitness.Std.Leak.el0WritePA? t v = IsaWitness.Std.Leak.el0WritePA? s v
  low : ∀ v a, TagClosed P v → translated s v a → v.getLsbD 55 = false
  mapped : ∀ v m, TagClosed P v → userMap s v = some m → m.attrs.device = false →
    ∃ n, userMap t v = some n ∧ n.pa = m.pa ∧ n.attrs.device = false
  present : ∀ v a, TagClosed P v → translated s v a →
    (s.mem.get? a).isSome → (t.mem.get? a).isSome
  readable : ∀ v a, TagClosed P v → translated s v a → s.mem.get? a ≠ t.mem.get? a →
    el0ReadPA? s v = some a
  tables : Tables t

theorem Mapping.before (m : Mapping P s t) {v : VA} {a : Nat}
    (h : EntryY.translated t v a) : EntryY.translated s v a := by
  unfold EntryY.translated at *
  rwa [m.read,m.write,m.fetch] at h

theorem Mapping.preserve (m : Mapping P s t) (h : EntryY.AccessOK (TagClosed P) l s) :
    EntryY.AccessOK (TagClosed P) l t := by
  have frame := readFrameOfPA (Tables.sep h.tables) m.tables.sep (fun v _ => m.read v)
  constructor
  · intro v a hv read
    have pre := (m.read v).symm.trans read
    refine ⟨(h.read v a hv pre).1, ?_⟩
    rw [rawRead m.tables.sep (m.low v a hv (.inl pre)),read]
    simp only [Option.bind_some,(h.ram v a hv (.inl pre)).1.2,Bool.false_eq_true,↓reduceIte]
  · intro v a hv f
    exact h.fetch v a hv ((m.fetch v).symm.trans f)
  · intro v a hv w
    exact h.write v a hv ((m.write v).symm.trans w)
  · intro v a hv tr
    have pre := m.before tr
    obtain ⟨ram,byte,a0,mp,pa,dev⟩ := h.ram v a hv pre
    obtain ⟨a1,mp',pa',dev'⟩ := m.mapped v a0 hv mp dev
    have present := m.present v a hv pre ram.1
    refine ⟨⟨present,ram.2⟩,?_,a1,mp',pa'.trans pa,dev'⟩
    have lo := m.low v a hv pre
    by_cases eq : userMem s v = userMem t v
    · by_cases same : s.mem.get? a = t.mem.get? a
      · exact (content_of_raw eq.symm).trans (byte.trans same)
      · exact visibleOfRead m.tables.sep lo ((m.read v).trans (m.readable v a hv pre same)) ram.2 present
    · obtain ⟨b,read,_⟩ := frame v lo eq
      have ba := h.tags v v b a hv rfl (.inl read) pre
      exact visibleOfRead m.tables.sep lo ((m.read v).trans (read.trans (congrArg some ba))) ram.2 present
  · intro v w a hv write lo tr
    exact h.aliases v w a hv ((m.write v).symm.trans write) lo (m.before tr)
  · intro v w a b hv alias x y
    exact h.tags v w a b hv alias (m.before x) (m.before y)
  · exact m.tables

theorem mappingOfWrites {bytes : Nat → Option (BitVec 8)} {desc : Nat → Prop}
    (pre : EntryY.AccessOK (TagClosed P) l s) (block : UpperBlocked s)
    (walk : WalkFrame s t) (wrote : Wrote s t bytes desc)
    (dis : ∀ v a, translated s v a → ¬ desc a)
    (targets : ∀ a b, bytes a = some b →
      ∃ v, TagClosed P v ∧ IsaWitness.Std.Leak.el0WritePA? s v = some a) :
    Mapping P s t := by
  refine ⟨walk.read,walk.fetch,walk.write,fun _ _ _ h => block.low h,
    fun _ _ _ mp dev => walk.mapped mp dev,?_,?_,walk.tables pre.tables⟩
  · intro v a _ tr back
    cases e : bytes a with
    | none => rw [wrote.outside a e (dis v a tr)]; exact back
    | some b => rw [wrote.inside a b e]; rfl
  · intro w a _ tr diff
    cases e : bytes a with
    | none => exact (diff (wrote.outside a e (dis w a tr)).symm).elim
    | some b =>
      obtain ⟨v,hv,write⟩ := targets a b e
      exact readAlias block (pre.aliases v w a (.inl hv) write (block.low tr) tr) write tr

theorem configOfCommit {tid : Nat} {controls : State → Prop}
    (pre : EntryY.Config (TagClosed P) tid controls l s)
    (el : s.regs.PSTATE.EL = 0#2) (post : t.regs.PSTATE.EL = 0#2)
    (m : Mapping P s t) (ctrl : controls t) :
    EntryY.Config (TagClosed P) tid controls l t := by
  unfold EntryY.Config at pre ⊢
  rw [ite_eq_left el] at pre
  rw [ite_eq_left post]
  exact ⟨ctrl,m.preserve pre.2⟩

end CertiFFI.Card.Interrupt
end
