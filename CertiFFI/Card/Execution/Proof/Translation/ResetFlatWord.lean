/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Assumptions.Premises
public import IsaWitness.Release.Export.Proof.WordFromFlat
public import IsaWitness.Release.Export.Proof.Entry.ResetRunFacts
public import IsaWitness.ModelIface.Step.Interface.S3Undef

open IsaWitness.Release.Export.Assumptions (WordPremises)
open IsaWitness.Release.Export.Proof (wordPremises_of_flat)
open IsaWitness.Release.Export.Proof.Entry (runPremises_of_state_reset)
open IsaWitness.Release.Export.Proof.Entry (RunStatePremises)
@[expose] public noncomputable section

open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Translate IsaWitness.Std.Release

open CertiFFI.Card.Execution.Assumptions
open IsaWitness.Release.Export.Proof.Entry
open IsaWitness.Cycle.Proof.User
namespace CertiFFI.Card.Execution.Proof.Translation
set_option autoImplicit false

open IsaWitness.Cycle.Proof.User.Entry
variable [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]

variable [u : IsaWitness.ModelIface.Step.S3Undef.Facts]

theorem wordPremises_of_flat_reset {t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {canon inv : InventoryWitnesses}
    (st : RunStatePremises t) (ha : ifetchAcc t = some acc)
    (haccReset : ifetchAcc (resetSeeState t) = ifetchAcc t)
    (ht : FetchTranslationOutcome (resetSeeState t) t.regs._PC c acc)
    (hres : (Translate.translate c (Translate.memOf t) (Translate.accessOf acc true)
        t.regs._PC).residuals = [])
    (f : BitVec 64 → BitVec 8)
    (hal : t.regs._PC.toNat % 4 = 0)
    (hr : ∀ i : Fin 4, ReadableLeaf t (t.regs._PC + BitVec.ofNat 64 i.val))
    (hm : ∀ i : Fin 4, ∀ b, el0ReadByte? t (t.regs._PC + BitVec.ofNat 64 i.val) = some b →
      f (t.regs._PC + BitVec.ofNat 64 i.val) = b)
    (hc : ∃ k, classifyForm (flatWordAt f t.regs._PC) = some k ∧ (inv k).isSome)
    (hd : LdxpOverlap128Word (flatWordAt f t.regs._PC) = false)
    (hi : ImpDefSysWord (flatWordAt f t.regs._PC) = false)
    (hesb : EsbWord (flatWordAt f t.regs._PC) = true →
      (resetSeeState t).regs.PSTATE.A = 0#1 ∧ VEsbActive (resetSeeState t).regs = false ∧
      _get_EDSCR_Type_INTdis (Register._EDSCR.get (resetSeeState t).regs) = 0b00#2)
    (hls : featureAt (resetSeeState t).regs .FEAT_LS64 = true → ∀ k ∈ ls64Forms, inv k = none)
    (hcanon : ∀ k w, inv k = some w → canon k = some w)
    {P : BitVec 32 → Prop} (hp : P (flatWordAt f t.regs._PC)) :
    WordPremises canon inv (resetSeeState t) c acc ∧
    ∀ alt ∈ (translate c (memOf (resetSeeState t)) (accessOf acc true) (resetSeeState
        t).regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        P (readWordLE (applyUpdate c.ee (resetSeeState t).mem alt.update) pa) := by
  have hrun := runPremises_of_state_reset t c acc st ha haccReset ht hres
  have hpc := resetSeeState_pc t
  have cfg (x) : cfgAt (resetSeeState t) x = cfgAt t x := u.see_cfgAt t seeResetValue x
  have readEq (x) : el0ReadByte? (resetSeeState t) x = el0ReadByte? t x := by
    unfold el0ReadByte?
    rw [cfg]
    rfl
  refine wordPremises_of_flat hrun f (by rw [hpc]; exact hal)
    (fun i c hc => hr i c ((cfg _).symm.trans hc))
    (fun i b h => by rw [hpc] at h ⊢; rw [readEq] at h; exact hm i b h)
    (by rw [hpc]; exact hc) (by rw [hpc]; exact hd) (by rw [hpc]; exact hi) (by rw [hpc]; exact
        hesb) hls hcanon
    (by rw [hpc]; exact hp)

end CertiFFI.Card.Execution.Proof.Translation
