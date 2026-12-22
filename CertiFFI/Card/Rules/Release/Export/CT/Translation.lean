/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Translate.Internal.L2.TopAddr
public import CertiFFI.Card.Rules.Release.Interface.CT.Translation
public import CertiFFI.Card.Rules.Release.Export.CT.Placement
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S3Straddle

public noncomputable section
open CertiFFI.Card.Rules.Release.CT.Placed
open CertiFFI.Card.Rules.Release.CT.PublicWalk
open CertiFFI.Card.Rules.Release.CT.Translation
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.CT IsaWitness.Std.Leak
namespace CertiFFI.Card.Rules.Release.CT
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000

variable {l : Layout} {s t : State} {c d : Cfg} {va : BitVec 64} {acc : AccessDescriptor}

theorem translatePlaced (scope : InScope s va acc c) (ctrl : V3Scope.TScope s)
    (placement : Placed l s va c) (aligned : Bool) (n : Int) :
    ∃ ad u, Translation l s u va acc aligned n c ad (eventDelta s u) := by
  haveI := SveV1.stepSupplier
  haveI := @IsaWitness.Export.ArchFacts.openIgpFacts_export instForArch
  have spec := IsaWitness.Std.Translate.Proof.translateEquiv (hMF := instForArch) s va acc aligned n c scope
  cases run : AArch64_TranslateAddress va acc aligned n s with
  | error e u => rw [run] at spec; exact spec.elim
  | ok ad u =>
    rw [run] at spec
    obtain ⟨alt, member, agrees, _, mem, log, _⟩ := spec
    have pre := walkPrefix ctrl scope.el0 run
    rw [show u.events.toList = s.events.toList ++ eventDelta s u from pre,
      show s.events.size = s.events.toList.length from Array.length_toList.symm,
      List.drop_left] at log
    exact ⟨ad, u, run, pre, placement.log member log, alt, member, agrees, mem, log⟩

/-- No assumption of successful calls or agreement on their descriptor reads.
Scope and placement are required for each initial state. -/
theorem pairedTranslation (left : InScope s va acc c) (right : InScope t va acc d)
    (cs : V3Scope.TScope s) (ct : V3Scope.TScope t)
    (ps : Placed l s va c) (pt : Placed l t va d) (pair : WalkPair s t)
    (mem : ∀ p, PublicByte l p → memOf s p = memOf t p) (aligned : Bool) (n : Int) :
    ∃ ad u v, Translation l s u va acc aligned n c ad (eventDelta s u) ∧
      Translation l t v va acc aligned n d ad (eventDelta t v) ∧
      (eventDelta s u).map slot = (eventDelta t v).map slot ∧ WalkPairAfter s t u v := by
  haveI := SveV1.stepSupplier
  obtain ⟨a, u, hu⟩ := translatePlaced left cs ps aligned n
  obtain ⟨b, v, hv⟩ := translatePlaced right ct pt aligned n
  obtain ⟨rfl, _, _, eq, after⟩ := walkSlots cs ct left.el0 pair hu.call hv.call (hu.ram.agree mem)
  exact ⟨a, u, v, hu, hv, eq, after⟩

end CertiFFI.Card.Rules.Release.CT
