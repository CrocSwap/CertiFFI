/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Memory.Atomic.CasOperandAgree

@[expose] public noncomputable section
open IsaWitness.Std
open IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace CertiFFI.Card.Execution.Std.Leak
set_option autoImplicit false


def atomicImage (s : State) (ws : List (BitVec 64 × BitVec 8)) : State :=
  { s with mem := ws.foldl (fun m w => m.insert w.1.toNat w.2) s.mem }

def atomicOperand (s : State) (va : BitVec 64) (k : Nat) : BitVec k :=
  BitVec.ofNat k (FlatLE.leVal (fun x => s.mem.getD x 0) va.toNat (k / 8))

noncomputable def atomicHandler : Handler
  | _, .mem (@Mem.Call.atomic k va cmp op a), s =>
    let old := atomicOperand s va k
    .ok old (atomicImage s (atomicWritesR s.regs (.mem (.atomic va cmp op a)) old))
  | _, c, s => c.run s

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
