/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.XA
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.BindWarmText

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl
open OSWitness.Contract OSWitness.Linux OSWitness.Machine
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step (el0ReadByte_seeReset)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local instance] SveV1Closed.modelFacts_ForArch SveV1Closed.step_StepFacts
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_PropsWalk

open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open CertiFFI.Programs.Signer.Function.Card.IsCanonical
open KitMem
variable {r : LaunchRecord} {a : IscRt} {e : IscE Scalar} {s t : State}

variable {C : Context} {m : Main.Ent} {v : BitVec 32}

theorem codeAt {off : VA} {n : Nat} {f : Nat → BitVec 8}
    (w : Warm a r e s) (image : ImageAt r s) (walk : KeepsWalk s t)
    (fr : OwnWritesView s t (TagClosed (reserve a e)))
    (lo : Facts.load1Vaddr ≤ off.toNat) (hi : off.toNat + n ≤ Facts.load1Vaddr + Facts.load1Filesz)
    (code : Step.CodeImg (seeReset s) (r.base + off) n f) :
    Step.CodeImg (seeReset t) (r.base + off) n f := by
  apply codeKeep walk _ code
  intro i hi'
  have endSeg : Facts.load1Vaddr + Facts.load1Filesz ≤ Facts.load2Vaddr + Facts.load2Memsz := by decide
  have := image.bound
  exact fr _ (lowBit (lowAdd (n := n) (by rw [BitVec.toNat_add]; omega) i hi'))
    (textKeep w lo hi i hi')

theorem allocPre (xi : XI r e C.k s) (w : Warm a r e s) (base : C.base = r.base + isCanonicalOff)
    (load : m.b = r.base) (sp : m.sp = e.sp0) (run : C.Run m.foot 24 s t)
    (call : AtAlloc C m v t) :
    Callees.XA r (SignerFootprint r) (allocArgs r a t) C.k t := by
  apply xa xi w base load sp run call
  apply codeAt w xi.image run.walk _ (by decide) (by decide) (warmImage xi.image)
  intro q hq out
  apply run.frame q hq
  rintro ⟨y,hy,eq⟩
  exact out ⟨y,stackHit w sp y hy,eq⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
