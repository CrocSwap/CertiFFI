/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Reference
public import CertiFFI.Card.Interrupt.ReadFrame
public import CertiFFI.Card.Rules.Release.Export.SeeResetView

/-! A successful instruction fetch sees the reference instruction even if
a retry uses different PAs or a different set of descriptor updates. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Contract OSWitness.Machine OSWitness.Linux
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Release.Export.CodeFetchView
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
set_option autoImplicit false
set_option maxRecDepth 20000

def FetchSeparated (s : State) : Prop :=
  ∀ (x : VA) a, x.getLsbD 55 = false → el0FetchPA? s x = some a →
    ∀ c, cfgAt s x = some c →
    ∀ d ∈ (translate c (memOf s) fetchAccess x).reads, ∀ i < 8, a ≠ d + i

variable {P : VA → Prop} {k l : LinuxK} {s : State} {v : VA} {p : RunStep}
  {w : BitVec 32} {b : BitVec 8}

theorem fetchPAByte (dis : FetchSeparated s) (lo : v.getLsbD 55 = false)
    (read : el0FetchByte? s v = some b) :
    ∃ a, el0FetchPA? s v = some a ∧ s.mem.get? a = some b := by
  unfold el0FetchByte? at read
  cases cfg : cfgAt s v with
  | none => simp [cfg] at read
  | some c =>
    simp only [cfg,Option.bind_eq_bind,Option.bind_some] at read
    cases walk : okResult (translate c (memOf s) fetchAccess v) with
    | none => simp [walk] at read
    | some pair =>
      obtain ⟨a,u⟩ := pair
      have pa : el0FetchPA? s v = some a := by
        unfold el0FetchPA?
        unfold fetchAccess at walk
        simp only [cfg,Option.bind_eq_bind,Option.bind_some,walk,pure]
      have outside : OutsideLeafWrite u a := by
        cases u with
        | none => intro _ h; cases h
        | some U =>
          intro U' eq i hi
          cases eq
          exact (dis v a lo pa c cfg U.addr
            (Mem.Store.readUpdate_in_reads c (memOf s) _ v walk) i hi).symm
      refine ⟨a,pa,?_⟩
      have unchanged := Mem.Store.applyUpdate_get?_keep c.ee s.mem u a outside
      by_cases io : isMMIO a = true
      · simp [walk,need,io] at read
      · simp only [walk,Option.bind_some,need,io,Bool.not_false,↓reduceIte] at read
        exact unchanged.symm.trans read

theorem Access.fetchSame (a : Access P l s) (start : OpenStart P k p l s)
    (sep : FetchSeparated s) (hv : TagClosed P v) (lo : v.getLsbD 55 = false)
    (clean : userMem p.pre v = userMem p.post v)
    (ref : el0ReadByte? (Cycle.seeReset p.pre) v = some b)
    {x : BitVec 8} (got : el0FetchByte? s v = some x) : x = b := by
  obtain ⟨pa,tr,byte⟩ := fetchPAByte sep lo got
  rw [IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset] at ref
  have eq := a.readback start hv clean (.inr (.inr tr))
  change s.mem.get? pa = (el0ReadByte? p.pre v <|> OSWitness.Linux.space.stored k v) at eq
  rw [ref] at eq
  exact Option.some.inj (byte.symm.trans eq)

def CodeClean (p : RunStep) : Prop :=
  ∀ i < 4, userMem p.pre (p.pre.regs._PC + BitVec.ofNat 64 i) =
    userMem p.post (p.pre.regs._PC + BitVec.ofNat 64 i)

theorem Reference.fetchWord (h : Reference P p w) (a : Access P l s)
    (start : OpenStart P k p l s) (sep : FetchSeparated s) (clean : CodeClean p)
    {word : BitVec 32} (fetch : fetchWord? s p.pre.regs._PC = some word) : word = w := by
  obtain ⟨b0,b1,b2,b3,eq,r0,r1,r2,r3,_⟩ := h.code
  unfold fetchWord? at fetch
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at fetch
  obtain ⟨x0,f0,x1,f1,x2,f2,x3,f3,got⟩ := fetch
  have first := h.tagged (i := 0) (by decide)
  have low := h.byteLow (i := 0) (by decide)
  have same := clean 0 (by decide)
  simp only [BitVec.add_zero] at first low same
  have z0 := a.fetchSame start sep first low same r0 f0
  have z1 := a.fetchSame start sep (h.tagged (i := 1) (by decide))
    (h.byteLow (by decide)) (clean 1 (by decide)) r1 f1
  have z2 := a.fetchSame start sep (h.tagged (i := 2) (by decide))
    (h.byteLow (by decide)) (clean 2 (by decide)) r2 f2
  have z3 := a.fetchSame start sep (h.tagged (i := 3) (by decide))
    (h.byteLow (by decide)) (clean 3 (by decide)) r3 f3
  subst x0 x1 x2 x3
  exact (Option.some.inj got).symm.trans eq

end CertiFFI.Card.Interrupt
end
