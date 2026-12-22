/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0TableAssemble
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0TableField

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.TableRecorded
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Entry
open CertiFFI.Card.Rules.Release.TwoRun.StoreFrame
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtTableSelectBlocks
open EntryCT0 CertiFFI.Card.Rules.Release.Export.KitMem OSWitness.Machine
open CT0Recorded CT0Route CT0ScIsZero
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
/-- A standalone invocation from each of two shared states. This does not
assert that either state is reached at this PC by a signing execution. -/
theorem complete (i : Fin 2) :
    ∃ z, Run env 1320 (start i) z ∧ z.regs._PC = env.ret ∧
      Recorded (tablePlan (context i)) env scope 1320 (start i) z ∧
      (∀ main k, ReturningRows env scope (start i) main k) ∧
      Views env scope (tablePlan (context i)) (start i) (context i) :=
  atEntry i (entryWP fieldWP i)

theorem branches (i : Nat) (hi : i < 15) :
    ∀ s, CT0KernelEnv.reached entries (CT0Table.resume i+3) s →
      CT0Decode.Fixed (CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtTableSelectRoute.labels.point
        (CT0KernelEnv.reached entries) (CT0Table.resume i+3) 25) s :=
  fun _ a => fixedAtTest (groupWP fieldWP) hi a

end CertiFFI.Programs.Signer.Function.Card.CTKernel.TableRecorded
end
