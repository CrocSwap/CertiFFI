/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryRun
public import CertiFFI.Card.Rules.Release.Export.KitMem
public import CertiFFI.Card.Walk.FormReplay
public import CertiFFI.Card.Interrupt.Entry.LiveForm
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.Launch

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Card.Interrupt.Entry
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open CertiFFI.Card.Interrupt
open CertiFFI.Card.Walk hiding Bytes
open CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open KitMem
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 20000

variable {L : CtKernelLayout} {a : CtSignArgs}
  {r : LaunchRecord} {k : LinuxK} {s : State} {E : Env}

open OSWitness.Standard.SealStep
open CertiFFI.Card.Interrupt.Replay

theorem CtSignDisjoint.codeClear (d : CtSignDisjoint L a)
    {v : VA} (code : ctCodeScope L v) : ¬ TagClosed (ctWriteScope a) v := by
  rintro ⟨q,h,tag⟩
  have data : ctDataScope L a q := h.elim (fun h => .inr (.inl h))
    (fun h => .inr (.inr (.inr h)))
  have l := d.low_half v (.inl code)
  have m := d.low_half q (.inr data)
  obtain rfl := (tagEq_iff_of_lt (x := v) (y := q) (by omega) (by omega)).mp tag
  exact h.elim (fun hs => d.stack_code _ hs code) (fun ho => d.out_code _ ho code)

/-- Convert region confinement to the instruction-side replay conditions.
Only the decoder and data accesses remain specific to each visited site. -/
theorem entryForms_of_sites (facts : CoreFacts s.regs) (dis : CtSignDisjoint L a)
    (clears : E.clears) (start : s.regs.PSTATE.BTYPE = 0#2)
    (w : E.writes = ctWriteScope a)
    (rx : ∀ pc, E.region pc → ∀ i < 4, ctCodeScope L (pc + BitVec.ofNat 64 i))
    (sites : ∀ xs ks os t, PathOf (cycleEdge r.main) k s xs ks os k t →
      (∀ p ∈ xs, Within E p) → ∀ p ∈ xs, cycleEdge r.main k p .user k →
      ∀ word, Cursor E.code p.pre p.pre.regs._PC word →
      CertiFFI.Card.Entry.NoRetryWord word ∧ word.extractLsb' 12 20 ≠ 0xD69F0#20 ∧
        FullResidue s (ctFullScope L a) p word) :
    EntryForms r L a E k s := by
  intro xs ks os t path each p hp edge
  obtain ⟨_,region,own,word,cur,_⟩ := each p hp
  have code := rx _ region
  have lo := dis.low_half _ (.inl (code 0 (by decide)))
  simp at lo
  have ref : Reference (ctFullScope L a) p word :=
    Reference.ofReady cur.ready edge (by omega) fun i hi => ⟨_,.inl (code i hi),rfl⟩
  have clean : CleanSpan p p.pre.regs._PC 4 := by
    intro i hi
    exact (own _ (ref.byteLow hi) (by rw [w]; exact dis.codeClear (code i hi))).symm
  obtain ⟨nr,plain,row⟩ := sites xs ks os t path each p hp edge word cur
  exact liveForm (RowEvidence.ofReady ref cur.ready clean
    (clearBefore path clears start each p hp) nr plain) row facts

end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
