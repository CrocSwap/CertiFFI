/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.UserView.Interface.AbiImageFacts
public import CertiFFI.Card.OS.Standard.V1AbiDefs
open IsaWitness.Std.UserView.Abi (CodeAt Laws Preserved)
open IsaWitness.Std.UserView.Abi (Image)
@[expose] public section
namespace CertiFFI.Card.OS.Standard
open IsaWitness.Std.UserView.Abi
open OSWitness.Contract IsaWitness.Std.UserView.Abi
set_option autoImplicit false

/-- The view's byte is the EL0 data read of the state (`el0ReadByte?`; none iff that read
faults). -/
theorem abiView_mem (s : IsaWitness.Std.State) :
    (abiView (userSide s)).mem = OSWitness.Machine.userMem s := rfl

/-- A mapping's EL0 read/execute permissions are those of the EL0 read/fetch translations. -/
theorem userMap_perms (s : IsaWitness.Std.State) (va : VA) (e : OSWitness.Machine.MapEntry)
    (he : OSWitness.Machine.userMap s va = some e) :
    e.perms.read = (IsaWitness.Std.Translate.el0ReadPA? s va).isSome ∧
      e.perms.exec = (IsaWitness.Std.Translate.el0FetchPA? s va).isSome := by
  unfold OSWitness.Machine.userMap at he
  simp only [bind, Option.bind] at he
  generalize (Option.filter _ _ <|> _) = o at he
  cases o with
  | none => cases he
  | some r =>
    simp only at he
    cases hx : OSWitness.Machine.okAttrs r with
    | none => simp only [hx] at he; cases he
    | some x =>
      simp only [hx, pure, Option.some.injEq] at he
      subst he
      exact ⟨rfl, rfl⟩

/-- A readable address has an EL0 read translation. -/
theorem abiView_readable (s : IsaWitness.Std.State) (va : VA)
    (h : (abiView (userSide s)).readable va = true) :
    (IsaWitness.Std.Translate.el0ReadPA? s va).isSome = true := by
  simp only [abiView, userSide, Option.any_eq_true] at h
  obtain ⟨e, he, hr⟩ := h
  rw [← (userMap_perms s va e he).1]; exact hr

/-- An executable address has an EL0 fetch translation. -/
theorem abiView_exec (s : IsaWitness.Std.State) (va : VA)
    (h : (abiView (userSide s)).exec va = true) :
    (IsaWitness.Std.Translate.el0FetchPA? s va).isSome = true := by
  simp only [abiView, userSide, Option.any_eq_true] at h
  obtain ⟨e, he, hr⟩ := h
  rw [← (userMap_perms s va e he).2]; exact hr

/-- A byte the EL0 data read returns is at a readable address: the read's translation is the
mapping's (reviewer-2). The converse fails for unbacked or MMIO physical addresses (readable,
`mem` none). Readability is translation-only: with hardware AF updates off, a page whose leaf has
AF = 0 is not readable here (Linux maps it and sets AF on the first fault). -/
theorem abiView_readable_of_mem (s : IsaWitness.Std.State) (va : VA)
    (h : ((abiView (userSide s)).mem va).isSome = true) :
    (abiView (userSide s)).readable va = true := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h
  simp only [abiView, userSide, OSWitness.Machine.userMem,
    IsaWitness.Std.Translate.el0ReadByte?] at hb
  cases hc : IsaWitness.Std.Translate.cfgAt s va with
  | none => simp [hc, bind, Option.bind] at hb
  | some c =>
    cases ho : IsaWitness.Std.Translate.okResult (IsaWitness.Std.Translate.translate c
        (IsaWitness.Std.Translate.memOf s)
        { fetch := false, read := true, write := false, aligned := true } va) with
    | none => simp [hc, ho, bind, Option.bind] at hb
    | some x =>
      have hA : ∃ y, OSWitness.Machine.okAttrs (IsaWitness.Std.Translate.translate c
          (IsaWitness.Std.Translate.memOf s)
          { fetch := false, read := true, write := false, aligned := true } va) = some y := by
        unfold IsaWitness.Std.Translate.okResult at ho
        unfold OSWitness.Machine.okAttrs IsaWitness.Std.UserTranslation.okAttrs
        split at ho
        · rename_i pa a w1 w2 u heq; rw [heq]; exact ⟨_, rfl⟩
        · cases ho
      obtain ⟨y, hy⟩ := hA
      have hP : (IsaWitness.Std.Translate.el0ReadPA? s va).isSome = true := by
        simp [IsaWitness.Std.Translate.el0ReadPA?, hc, ho, bind, Option.bind]
      simp [abiView, userSide, OSWitness.Machine.userMap, OSWitness.Machine.readTranslation,
        IsaWitness.Std.UserTranslation.readTranslation, hc,
        hy, hP,
        Option.filter, bind, Option.bind, HOrElse.hOrElse, OrElse.orElse, Option.orElse]

theorem abiView_memAgree {u u' : UserSide} (h : u'.mem = u.mem) (p : VA) (n : Nat) :
    MemAgree (abiView u) (abiView u') p n := fun _ _ => by simp only [abiView, h]

theorem abiView_readable_eq {u u' : UserSide} (h : u'.map = u.map) (va : VA) :
    (abiView u').readable va = (abiView u).readable va := by simp only [abiView, h]

theorem abiView_exec_eq {u u' : UserSide} (h : u'.map = u.map) (va : VA) :
    (abiView u').exec va = (abiView u).exec va := by simp only [abiView, h]

/-- With memory and mappings unchanged, the code stays in place and executable. -/
theorem abiView_codeAt [Laws] {u u' : UserSide} (hm : u'.mem = u.mem) (hp : u'.map = u.map)
    {base : VA} {img : Image} (h : CodeAt (abiView u) base img) : CodeAt (abiView u') base img :=
  IsaWitness.Std.UserView.Abi.Laws.codeAt_congr (abiView_memAgree hm _ _) (fun _ _ => abiView_exec_eq hp _) h

/-- `Preserved` reads only the registers. -/
theorem abiView_preserved {u u' : UserSide} (h : u'.regs = u.regs) :
    Preserved (abiView u) (abiView u') := by
  simp only [abiView, h]
  exact ⟨fun _ _ _ => rfl, rfl, fun _ _ _ => rfl, rfl, rfl, rfl⟩

/-! ## Agreement with IsaWitness's A0 view (D1743 part C)

At EL0 the ABI view of the user side is the card's `SvebAbiView.abiView` of the state: the
registers are `projRegs` (and PSTATE.DIT/SSBS at EL0), `mem` is `el0ReadByte?` in both, and a
mapping exists exactly when an EL0 read or fetch translates, with the read/exec permissions of
those translations. So the card facts stated at `SvebAbiView.abiView s` are facts at
`abiView (userSide s)`, and conversely. -/

private theorem okAttrs_isSome (r : IsaWitness.Std.Translate.Result) :
    (OSWitness.Machine.okAttrs r).isSome = (IsaWitness.Std.Translate.okResult r).isSome := by
  unfold OSWitness.Machine.okAttrs IsaWitness.Std.UserTranslation.okAttrs IsaWitness.Std.Translate.okResult
  rcases r.alts with _ | ⟨⟨o, u⟩, _ | ⟨y, l⟩⟩
  · rfl
  · cases o <;> rfl
  · cases o <;> rfl

/-- A mapping exists exactly when an EL0 data read or an EL0 fetch of `va` translates. -/
theorem userMap_isSome (s : IsaWitness.Std.State) (va : VA) :
    (OSWitness.Machine.userMap s va).isSome =
      ((IsaWitness.Std.Translate.el0ReadPA? s va).isSome ||
        (IsaWitness.Std.Translate.el0FetchPA? s va).isSome) := by
  unfold OSWitness.Machine.userMap OSWitness.Machine.readTranslation
    OSWitness.Machine.fetchTranslation IsaWitness.Std.UserTranslation.readTranslation
    IsaWitness.Std.UserTranslation.fetchTranslation IsaWitness.Std.Translate.el0ReadPA?
    IsaWitness.Std.Translate.el0FetchPA?
  cases hc : IsaWitness.Std.Translate.cfgAt s va with
  | none => simp [bind, Option.bind, HOrElse.hOrElse, OrElse.orElse, Option.orElse]
  | some c =>
    have hR := okAttrs_isSome (IsaWitness.Std.Translate.translate c
      (IsaWitness.Std.Translate.memOf s) ⟨false, true, false, true⟩ va)
    have hF := okAttrs_isSome (IsaWitness.Std.Translate.translate c
      (IsaWitness.Std.Translate.memOf s) ⟨true, false, false, true⟩ va)
    cases hr : OSWitness.Machine.okAttrs (IsaWitness.Std.Translate.translate c
        (IsaWitness.Std.Translate.memOf s) ⟨false, true, false, true⟩ va) <;>
      cases hf : OSWitness.Machine.okAttrs (IsaWitness.Std.Translate.translate c
        (IsaWitness.Std.Translate.memOf s) ⟨true, false, false, true⟩ va) <;>
      cases hr' : IsaWitness.Std.Translate.okResult (IsaWitness.Std.Translate.translate c
        (IsaWitness.Std.Translate.memOf s) ⟨false, true, false, true⟩ va) <;>
      cases hf' : IsaWitness.Std.Translate.okResult (IsaWitness.Std.Translate.translate c
        (IsaWitness.Std.Translate.memOf s) ⟨true, false, false, true⟩ va) <;>
      simp_all [bind, Option.bind, HOrElse.hOrElse, OrElse.orElse, Option.orElse, Option.filter]

/-- **Agreement.** At EL0 the ABI view of the user side is IsaWitness's A0 view of the state. -/
theorem abiView_userSide (s : IsaWitness.Std.State) (h0 : s.regs.PSTATE.EL = 0#2) :
    abiView (userSide s) = CertiFFI.Card.Rules.Release.Export.SvebAbiView.abiView s := by
  have hmap : ∀ va, OSWitness.Machine.userMap s va = none →
      (IsaWitness.Std.Translate.el0ReadPA? s va).isSome = false ∧
        (IsaWitness.Std.Translate.el0FetchPA? s va).isSome = false := by
    intro va hm
    have := userMap_isSome s va
    rw [hm] at this
    cases h1 : (IsaWitness.Std.Translate.el0ReadPA? s va).isSome <;>
      cases h2 : (IsaWitness.Std.Translate.el0FetchPA? s va).isSome <;>
      simp only [h1, h2, Option.isSome_none, Bool.or_self, Bool.or_true, Bool.true_or,
        Bool.false_eq_true] at this ⊢ <;> simp
  have hrd : ∀ va, ((OSWitness.Machine.userMap s va).any (·.perms.read)) =
      (IsaWitness.Std.Translate.el0ReadPA? s va).isSome := by
    intro va
    cases hm : OSWitness.Machine.userMap s va with
    | none => simp [(hmap va hm).1]
    | some e => simp [(userMap_perms s va e hm).1]
  have hex : ∀ va, ((OSWitness.Machine.userMap s va).any (·.perms.exec)) =
      (IsaWitness.Std.Translate.el0FetchPA? s va).isSome := by
    intro va
    cases hm : OSWitness.Machine.userMap s va with
    | none => simp [(hmap va hm).2]
    | some e => simp [(userMap_perms s va e hm).2]
  simp only [abiView, CertiFFI.Card.Rules.Release.Export.SvebAbiView.abiView, userSide,
    OSWitness.Machine.userRegs, h0,
    beq_self_eq_true, ↓reduceIte]
  congr 1 <;> funext va
  · exact hrd va
  · exact hex va

/-- The A0 view's facts at EL0 are facts about the user side's view (rewrite direction). -/
theorem svebAbiView_eq (s : IsaWitness.Std.State) (h0 : s.regs.PSTATE.EL = 0#2) :
    CertiFFI.Card.Rules.Release.Export.SvebAbiView.abiView s = abiView (userSide s) :=
  (abiView_userSide s h0).symm


end CertiFFI.Card.OS.Standard
end
