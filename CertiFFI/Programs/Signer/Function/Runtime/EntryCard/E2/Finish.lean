/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.E2.Wrapper

/-! Functional boundary of the terminal helper. The observable write stream
is indexed by object, and a failing write may follow positive short writes.
Neither termination nor successful output is assumed. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.E2
open CertiFFI.Card.Interrupt.Entry
open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard OSWitness.Standard.V1ProcessFrame
open CertiFFI.Card.Contract.Boundary
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std (State)
set_option autoImplicit false

def finishDepth : Nat := 16

def StdoutReady (k : LinuxK) : Prop :=
  ∃ d : FileDesc, k.fds 1 = some d ∧ d.obj = k.stdoutObj ∧ d.writable = true ∧
    k.discards d.obj = false

abbrev Payload := Fin 64 → BitVec 8

structure FinishInput (r : LaunchRecord) (k : LinuxK) (s : State)
    (status : BitVec 32) (ptr : VA) (data : Payload) : Prop where
  entry : Entry finishSite finishDepth r k s
  sealed : T3.sealedK r k
  privs : k.noNewPrivs = true
  out : StdoutReady k
  result : s.regs.gpr[0].extractLsb' 0 32 = status
  buffer : s.regs.gpr[1] = ptr
  low : ptr.toNat + 64 ≤ 2^55
  separate : ptr.toNat + 64 + finishDepth ≤ s.regs.SP_EL0.toNat ∨ s.regs.SP_EL0.toNat ≤ ptr.toNat
  content : ∀ i : Fin 64, userMem s (ptr + BitVec.ofNat 64 i.val) = some (data i)

-- AArch64 Linux write is syscall 64. The final exit_group is syscall 94.
def FinishOutput (k : LinuxK) (status : BitVec 32) (data : Payload) (tr : Trace)
    (l : LinuxK) (code : UInt8) : Prop :=
  (∀ obj, obj ≠ k.stdoutObj → l.written obj = k.written obj) ∧
  if status = 1 then
    syscalls tr ≠ [] ∧ (∀ n ∈ syscalls tr, n = 64) ∧
    ((code = 0 ∧ l.written k.stdoutObj = k.written k.stdoutObj ++ List.ofFn data) ∨
      (code = 1 ∧ ∃ n < 64, l.written k.stdoutObj =
        k.written k.stdoutObj ++ (List.ofFn data).take n))
  else code = 1 ∧ syscalls tr = [] ∧ l.written = k.written

def Finish (r : LaunchRecord) : Prop :=
  ∀ k s status ptr data, FinishInput r k s status ptr data →
    ∀ (D : DeploymentConstraints r.os) tr l,
      (∀ t, ¬ FirstReturn D r.tidOf r.main k s tr l t) ∧
      ∀ p t code, Exits D r.tidOf r.main k s tr l p t code →
        callNr (userSide t) = 94 ∧ ScratchOnly finishDepth s tr ∧
        FinishOutput k status data tr l code

end CertiFFI.Programs.Signer.Runtime.EntryCard.E2
end
