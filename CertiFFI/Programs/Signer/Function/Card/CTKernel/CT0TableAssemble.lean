/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0TableBranch
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0TableEnter
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0TableLeave
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0TablePrologue
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0TableEpilogue

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.TableRecorded
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Entry CertiFFI.Card.Interrupt
open CertiFFI.Card.Rules.Release.Export KitMem SvebM1b
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 700000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

theorem groupWP (f : FieldProof) : GroupProof := by
  intro i s Q hi h d x lr k
  refine enterGroup h d x lr ?_
  intro t a d' x' pc
  refine invoke f hi a 0 (by decide) (by decide) ?_ ?_ 731 (gp base 8) ?_ ?_
  · simpa using d'
  · simpa using x'
  · rw [pc]; decide +kernel
  intro u b
  exact middle f hi b (fun _ c => leaveGroup hi c k)

theorem entryWP (f : FieldProof) (i : Fin 2) : entryPre env scope base leaf (start i) :=
  prologue i (Q := scans env scope base leaf 14
    (CtTableSelectRecorded.pre3 env scope base (fun s => s.regs.gpr[30] = env.ret)))
    (fun _ h => scansFrom (groupWP f) 14 h rfl (fun _ last => epilogue last))

end CertiFFI.Programs.Signer.Function.Card.CTKernel.TableRecorded
end
