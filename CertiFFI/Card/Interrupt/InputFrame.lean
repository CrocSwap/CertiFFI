/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Early
public import CertiFFI.Card.Interrupt.WalkFrame
public import IsaWitness.Release.Export.TwoRunReachExec

/-! Recover the decoder input view from an actual fetch on each side. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Contract OSWitness.Machine OSWitness.Linux
open IsaWitness.Std (State)
open IsaWitness.Std.Translate hiding userRegs
open IsaWitness.Std.UserView (fetchAccess)
open IsaWitness.Release.Export.TwoRunReachExec
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false

def Tables (s : State) : Prop :=
  ∀ (v : VA) p, v.getLsbD 55 = false → translated s v p →
    ∀ y c, cfgAt s y = some c → ∀ a : IsaWitness.Std.Translate.Access,
      ∀ d ∈ (translate c (memOf s) a y).reads, ∀ i < 8, p ≠ d + i

variable {P : VA → Prop} {l : LinuxK} {s t : State}

theorem Tables.sep (h : Tables s) : Separated s :=
  fun x a lo read c cfg => h x a lo (.inl read) x c cfg _

theorem Tables.fetch (h : Tables s) : FetchSeparated s :=
  fun x a lo pa c cfg => h x a lo (.inr (.inr pa)) x c cfg _

theorem WalkFrame.translated_iff (f : WalkFrame s t) (x : VA) (a : Nat) :
    translated t x a ↔ translated s x a := by
  unfold translated
  rw [f.read,f.fetch,f.write]

theorem WalkFrame.tables (f : WalkFrame s t) (h : Tables s) : Tables t := by
  intro v p lo tr y c cfg a d rd i hi
  have hc := (f.cfg y).symm.trans cfg
  rw [f.reads y c hc] at rd
  exact h v p lo ((f.translated_iff v p).mp tr) y c hc a d rd i hi

theorem WalkFrame.reset (s : State) : WalkFrame s (resetSeeV42 s) := by
  refine ⟨IsaWitness.Std.Leak.AtEL.Irq.cfgAt_seeReset s,?_,?_,?_,fun _ h => h,fun _ _ _ _ h => h⟩ <;> intros <;> rfl

structure InputFrame (s m : State) : Prop where
  regs : userRegs s = userRegs m
  el : m.regs.PSTATE.EL = s.regs.PSTATE.EL
  walks : WalkFrame s m
  dataByte : ∀ (v : VA) a, v.getLsbD 55 = false → translated s v a → m.mem.get? a = s.mem.get? a

theorem inputOfFetch {c : Cfg} (h : ReachFrame (resetSeeV42 s) t c)
    (cfg : cfgAt (resetSeeV42 s) (resetSeeV42 s).regs._PC = some c)
    (el : s.regs.PSTATE.EL = 0#2) (tables : Tables s) : InputFrame s t := by
  obtain ⟨alt,upd⟩ := h.memory
  have reset := WalkFrame.reset s
  refine ⟨?_,congrArg (fun p : ArmFull.ProcState => p.EL) h.pstate,
    reset.trans (WalkFrame.ofUpdates h.control ?_ ?_),?_⟩
  · rw [← regsOfReset s]
    unfold userRegs
    have zero : (resetSeeV42 s).regs.PSTATE.EL = 0#2 := el
    simp only [h.pstate,h.projected,zero,beq_self_eq_true,↓reduceIte]
  · intro q hq
    rw [upd.bytes]
    exact IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts.applyUpdate_isSome
      (hMF := IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch) _ _ _ _ hq
  · intro v c' hc
    obtain ⟨valid,memory⟩ := upd.valid hc
    exact ⟨_,valid,fun _ d _ i _ => congrFun memory (d + i)⟩
  · intro v a lo tr
    apply upd.outside
    intro u hu
    by_cases e : a < u.addr
    · exact .inl e
    right
    have dis := reset.tables tables v a lo ((reset.translated_iff v a).mpr tr)
      _ c cfg fetchAccess u.addr (upd.reads u hu)
    by_cases hi : a - u.addr < 8
    · have bad := dis (a - u.addr) hi
      omega
    · omega

variable {k : LinuxK} {p : RunStep} {r a : State}

theorem InputFrame.clean (left : InputFrame p.pre r) (right : InputFrame s a)
    (start : OpenStart P k p l s) (reference : Access P k p.pre) (actual : Access P l s)
    {v : VA} {x y : Nat} (hv : TagClosed P v) (lo : v.getLsbD 55 = false)
    (clean : userMem p.pre v = userMem p.post v)
    (rx : el0ReadPA? r v = some x) (ay : el0ReadPA? a v = some y) :
    r.mem.get? x = a.mem.get? y := by
  rw [left.walks.read] at rx
  rw [right.walks.read] at ay
  rw [left.dataByte v x lo (.inl rx),right.dataByte v y lo (.inl ay),
      actual.readback start hv clean (.inl ay)]
  exact (reference.backed v x hv (.inl rx)).symm

end CertiFFI.Card.Interrupt
end
