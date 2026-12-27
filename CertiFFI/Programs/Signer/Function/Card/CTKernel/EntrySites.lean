/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.FormReplay
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryImage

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

variable {img : CtKernelImage} {system : RunStep → BitVec 32 → Prop}

/-- A visited instruction has either an ordinary decoder residue or a
system-instruction witness supplied by its leaf. Both use the same cursor. -/
def EntrySite (s : State) (L : CtKernelLayout) (a : CtSignArgs)
    (system : RunStep → BitVec 32 → Prop) (p : RunStep) (w : BitVec 32) : Prop :=
  w.extractLsb' 12 20 ≠ 0xD69F0#20 ∧
    ((CertiFFI.Card.Entry.NoRetryWord w ∧ FullResidue s (ctFullScope L a) p w) ∨ system p w)

/-- Site certificates have the same endpoints and length as the returning run. -/
def ReturnSites (r : LaunchRecord) (L : CtKernelLayout) (a : CtSignArgs)
    (E : Env) (k : LinuxK) (s : State) (system : RunStep → BitVec 32 → Prop) : Prop :=
  ∀ n t, Run E n s t → t.regs._PC = E.ret →
    Sites E r.main k (EntrySite s L a system) n s t

theorem ReturnSites.forms (sites : ReturnSites r L a (imageEnv L a img) k s system)
    (facts : CoreFacts s.regs) (dis : CtSignDisjoint L a)
    (start : s.regs.PSTATE.BTYPE = 0#2)
    (special : ∀ p w, Reference (ctFullScope L a) p w → CleanSpan p p.pre.regs._PC 4 →
      Cursor (imageEnv L a img).code p.pre p.pre.regs._PC w → p.pre.regs.PSTATE.BTYPE = 0#2 →
      w.extractLsb' 12 20 ≠ 0xD69F0#20 → system p w →
      Form (ctFullScope L a) (entryConfig r (ctFullScope L a) (MachineProfile s)) k p) :
    ReturnForms r L a (imageEnv L a img) k s := by
  intro n t run ret xs ks os path len each
  refine (sites n t run ret).forms ?_ ?_ trivial start path len each
  · intro pc region
    have low := dis.low_half _ (.inl (region 0 (by decide)))
    simp at low
    exact ⟨by omega,fun i hi => ⟨⟨_,.inl (region i hi),rfl⟩,dis.codeClear (region i hi)⟩⟩
  · rintro p w ref clean cur bt ⟨plain,ev⟩
    rcases ev with ⟨nr,residue⟩ | sys
    · exact liveForm (RowEvidence.ofReady ref cur.ready clean bt nr plain) residue facts
    · exact special p w ref clean cur bt plain sys

end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
