/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.CtSign.Mask.Step
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryImage

/-! A run in a text whose every word keeps the mask keeps the mask. Any layout, any image. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Mask
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Entry
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Programs.Signer.Runtime.EntryCard
open OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false

/-- Every fetched word of the region keeps the mask. -/
def TextKeeps (E : Env) : Prop :=
  ∀ ⦃s : State⦄ ⦃pc : BitVec 64⦄ ⦃w : BitVec 32⦄, E.region pc → Cursor E.code s pc w → WordKeeps w

theorem path_keeps {E : Env} (text : TextKeeps E) {main : Nat} {k l : LinuxK} {s t : State}
    {xs : List RunStep} {ks : List LinuxK} {os : List V1ProcessFrame.Source}
    (p : SealStep.PathOf (cycleEdge main) k s xs ks os l t) :
    (∀ st ∈ xs, Within E st) → Features s → Keeps s t := by
  induction p with
  | nil => exact fun _ _ => Keeps.refl _
  | cons eq step _ ih =>
    intro each f
    obtain ⟨_, region, _, w, cur, _⟩ := each _ (.head _)
    subst eq
    have kept := text region cur cur f step.2.2.2.2.2.1 step.2.2.2.2.2.2.2
    exact kept.trans (ih (fun st h => each st (.tail _ h)) (f.keep kept))

theorem sysRun_keeps {E : Env} (text : TextKeeps E) (k : LinuxK) {n : Nat} {s t : State}
    (f : Features s) (run : SysRun E n s t) : Keeps s t := by
  obtain ⟨xs, ks, os, p, _, each⟩ := run.path 0 k
  exact path_keeps text p each f

/-- Each aligned offset of the text holds a certified word that keeps the mask. -/
def Covered (L : CtKernelLayout) (img : CtKernelImage) : Prop :=
  ∀ i < L.textLen, i % 4 = 0 →
    i + 4 ≤ L.textLen ∧ LineCert.WordStatic (imageWord img i) ∧ WordKeeps (imageWord img i)

theorem Covered.text {L : CtKernelLayout} {img : CtKernelImage} (h : Covered L img) (a : CtSignArgs) :
    TextKeeps (imageEnv L a img) := by
  intro s pc w region cur
  obtain ⟨i, lt, eq⟩ := region 0 (by decide)
  have eq' : pc = L.textBase + BitVec.ofNat 64 i := by simpa using eq
  have al : i % 4 = 0 := by
    have x := cur.ready.aligned
    have y := L.text_align
    rw [eq', BitVec.toNat_add, BitVec.toNat_ofNat] at x
    omega
  obtain ⟨fit, static, kept⟩ := h i lt al
  have at_ := cur.image pc _ ⟨static, i, fit, al, eq', rfl⟩
  obtain ⟨bytes, hi, word⟩ := at_.image
  have code := hi.codeAt (k := 0) (by decide)
  rw [show pc + BitVec.ofNat 64 0 = pc by simp] at code
  obtain ⟨b0, b1, b2, b3, word', code'⟩ := cur.ready.code
  have one := (IsaWitness.Release.Export.CodeFetchView.fetchWord_of_code code).symm.trans (IsaWitness.Release.Export.CodeFetchView.fetchWord_of_code code')
  rw [word'] at one
  have same : imageWord img i = w := word.symm.trans (Option.some.inj one)
  exact same ▸ kept

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Mask
