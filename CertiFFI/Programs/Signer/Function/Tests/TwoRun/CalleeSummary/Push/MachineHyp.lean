/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Tests.TwoRun.CalleeSummary.Push.MachineAlias
public import CertiFFI.Programs.Signer.Function.Tests.TwoRun.CalleeSummary.Push.MachineHeap
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Holds
public import CertiFFI.Card.Rules.Release.Export.TwoRunRegAgree
import CertiFFI.Card.Bridge.Release.Export.SveV1.Step
import CertiFFI.Card.Bridge.ModelIface.Arch.Export.S4
import CertiFFI.Card.Bridge.ModelIface.Step.Export.C2
/-! D2477. The generated Push state satisfies the complete fast-path precondition. -/
public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Machine
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export.SveV1Closed CertiFFI.Card.Rules.Release.Export.CalleeSummary
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary.Push (summary)
set_option autoImplicit false
set_option maxRecDepth 20000
attribute [local instance] missingSysValid step_StepFacts arch_S3Fetch s3V2Top_Facts s3V2Top_Leaves

theorem initialInv : Inv {HeapWit.eW with V := el0ReadByte? tagged} tagged 0 tagged := by
  refine { gpr := gpr, sp := sp, vlow := fun _ => rfl,
           extra := CertiFFI.Card.Rules.Release.Export.SvebM1b.extraKept_refl _,
           sys := CertiFFI.Card.Rules.Release.Export.TwoRunRegAgree.agree_refl _ _,
           view := ?_, code := code, rdd := ?_, wna := wnaTagged,
           wr := ?_, nl := ?_, cfg := fun _ => rfl, ls := by decide, eq := by decide,
           fr := fun _ _ _ => rfl }
  · rw [reset]
    exact fun _ _ => rfl
  · rw [reset]
    exact readDescDisjoint
  · rw [reset]
    exact fun r hr i hi => (data (tg := true) r (List.mem_append_right _ hr) i hi).2.2.1
  · rw [reset]
    exact fun r hr i hi => (data (tg := true) r (List.mem_append_left _ hr) i hi).2.2.2

theorem pre : (summary base).Pre tagged :=
  ⟨heapPre, el, entryFetch, _, rfl, entryOk, returnOk, initialInv⟩

theorem outside : ¬ (summary base).Region tagged.regs.gpr[30] := by
  rintro ⟨k,hk,he⟩
  have h : ∀ j < fastLen, 0#64 ≠ base + entry + BitVec.ofNat 64 (4 * idx j) := by
    decide +kernel
  exact h k hk he

theorem hyp {real : Type} [SailReal real] [SailReal.Laws real] :
    Hyp I0 rfl real invF (summary base) tagged := by
  refine EntryW11.hyp (tg := true) (base + entry) HeapWit.SP 0#64 HeapWit.gpr
    (CertiFFI.Card.Rules.Release.Export.Waypoint.mkMem ram b) ?_ rfl pre dataBacked outside
  exact entryFacts IsaWitness.Export.C2.cfgAtControlLocal IsaWitness.Export.S4.s4_fetchInstr base

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Machine
