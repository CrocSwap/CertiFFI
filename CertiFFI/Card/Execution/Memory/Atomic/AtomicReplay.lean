/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Memory.Atomic.AtomicReplay
public import CertiFFI.Card.Execution.Memory.Atomic.CasOperandAgree

open IsaWitness.Std.Leak (CallReplays atomicHandler atomicImage atomicOperand replayWrites_fold)
@[expose] public noncomputable section
open IsaWitness.Std
open IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace CertiFFI.Card.Execution.Std.Leak
set_option autoImplicit false

theorem atomic_replays : CallReplays atomicHandler atomicWritesR [.atomic] := by
  intro α c hc s v t hr q
  cases c with
  | mem m =>
    cases m <;> simp [Call.kind, Mem.Call.kind] at hc
    case atomic k va cmp op a =>
      change EStateM.Result.ok (atomicOperand s va k)
        (atomicImage s (atomicWritesR s.regs (.mem (.atomic va cmp op a))
          (atomicOperand s va k))) = _ at hr
      cases hr
      exact replayWrites_fold s.mem
        (atomicWritesR s.regs (.mem (.atomic va cmp op a)) (atomicOperand s va k)) q
  | exc e => cases e <;> simp [Call.kind, Exc.kind] at hc
  | sys op => cases op <;> simp [Call.kind] at hc
  | userSys op => cases op <;> simp [Call.kind] at hc
  | _ => simp [Call.kind] at hc

end CertiFFI.Card.Execution.Std.Leak
