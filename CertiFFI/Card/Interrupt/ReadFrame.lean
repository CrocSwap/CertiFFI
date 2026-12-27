/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Bytes
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed
public import IsaWitness.ModelIface.Arch.Export.UserReadPlanView

/-! Relate the raw user view to the actual read PA. A successful walk
may update its leaf, but the update is disjoint from its own data byte. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false
set_option maxRecDepth 20000

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch

def Separated (s : State) : Prop :=
  ∀ (x : VA) a, x.getLsbD 55 = false → el0ReadPA? s x = some a →
    ∀ c, cfgAt s x = some c →
    ∀ d ∈ (translate c (memOf s) ⟨false,true,false,true⟩ x).reads, ∀ i < 8, a ≠ d + i

variable {s t : State} {v : VA}

theorem rawRead (dis : Separated s) (lo : v.getLsbD 55 = false) :
    userMem s v = (el0ReadPA? s v).bind (fun a => if isMMIO a then none else s.mem.get? a) := by
  unfold userMem el0ReadByte? el0ReadPA?
  cases cfg : cfgAt s v with
  | none => rfl
  | some c =>
    simp only [bind, Option.bind]
    generalize walk : okResult (translate c (memOf s)
      { fetch := false, read := true, write := false, aligned := true } v) = res
    cases res with
    | none => rfl
    | some r =>
      obtain ⟨a,u⟩ := r
      simp only [pure, need]
      by_cases io : isMMIO a = true
      · simp [io]
      · simp only [io, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
        have pa : el0ReadPA? s v = some a := by
          unfold el0ReadPA?
          rw [cfg]; simp only [bind, Option.bind, walk, pure]
        have outside : UserView.OutsideLeafWrite u a := by
          cases u with
          | none => intro _ h; cases h
          | some U =>
            intro U' eq i hi
            cases eq
            exact (dis v a lo pa c cfg U.addr
              (Mem.Store.readUpdate_in_reads c (memOf s) _ v walk) i hi).symm
        have unchanged := Mem.Store.applyUpdate_get?_keep c.ee s.mem u a outside
        simpa only [Std.ExtHashMap.get?_eq_getElem?] using unchanged

theorem readFrameOfPA (pre : Separated s) (post : Separated t)
    (same : ∀ v : VA, v.getLsbD 55 = false → el0ReadPA? t v = el0ReadPA? s v) :
    ReadFrame s t := by
  intro v lo changed
  rw [rawRead pre lo,rawRead post lo,same v lo] at changed
  cases pa : el0ReadPA? s v with
  | none => rw [pa] at changed; exact (changed rfl).elim
  | some a =>
    refine ⟨a,rfl,fun eq => changed ?_⟩
    rw [pa]
    simp only [Option.bind_some,eq]

/-- A successful data write supplies a byte. On a non-device read mapping
its value masks any parked backing, even when the kernel has a stored copy. -/
theorem visibleOfRead {l : LinuxK} {a : Nat} (post : Separated t)
    (lo : v.getLsbD 55 = false) (read : el0ReadPA? t v = some a)
    (ram : isMMIO a = false) (written : (t.mem.get? a).isSome) :
    content l t v = t.mem.get? a := by
  change (userMem t v <|> OSWitness.Linux.space.stored l v) = _
  rw [rawRead post lo,read]
  cases b : t.mem.get? a with
  | none => rw [b] at written; cases written
  | some x =>
    simp only [Option.bind_some,ram,Bool.false_eq_true,↓reduceIte,b]
    rfl

end CertiFFI.Card.Interrupt
end
