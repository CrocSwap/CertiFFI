/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Generic.Runtime.Defs.Premise
public import OSWitness.Standard.V1CallStep
public import OSWitness.Linux.OS
/-!
# `leanHeapPremiseM2`: the closed heap premise of the M2 card (runtime-premise plan §5, R-F, S3.2)

The CLOSED proposition the premises.tsv row (kind `runtime-premise`) names. Every argument of the
generic `CertiFFI.Generic.Runtime.LeanHeapPremise` is a concrete definition; nothing is opaque and
nothing is a parameter except what is universally quantified: the launch record, the Sail
instance and the deployment constraints. NO antecedent (reviewer-3 R5-b; spine A landed at
OSWitness a9ef059, so `stepV1` keeps content).

* `LaunchRecord`: what the Join reads off the launch: vvar/vdso bases, the seccomp filter, the image
  load base and length, the stack reservation `[stackLo, stackHi)` (rlimit plus guard gap, L2), the
  registered rseq area, the main thread.
* `KWof r`: the rseq kernel fields of the registered area and the [vvar] pages (design §2, R3).
* `Resvof r v n`: `[v.sp - n, v.sp)` lies in the stack reservation.
* `Lof r`: the stack reservation, the image, [vvar] and [vdso] (8192 bytes, row D-VDSO).
* `LaunchMatches r k s`: the record is THIS run's: at the entry's kernel state the registered rseq
  area is `r.rseqArea`, the [vvar] bytes are `[r.vvar, r.vvar + vvarLen)`, and SP is inside the
  stack reservation.
* `EntriesIsCanonical r real D`: the isCanonical entry states of real executions (an EL0 view state
  of some v1 sequential view of an execution, PC at `r.base + 0x1b8e38`, the record matching), each
  with its `Scalar` argument's block `(x0, 72)` (header plus eight limbs).
* `leanHeapPremiseM2`: for every launch record and deployment, `LeanHeapPremise` at
  `stepV1 := OSWitness.Standard.Call.CallStep` (own = step), `callProj`, `callContent`,
  `Call.Terminal`, the allocator entry `base + 0x310cc8`, free entry `base + 0x2bfd34`, size 40 and
  stack bound K = 8192 (row D-ALLOCSTACK).

OPEN (for review): `LaunchMatches` ties the rseq area, [vvar] and SP to the run, but not that
`[stackLo, stackHi)` IS the stack reservation and `[base, base + imageLen)` IS the loaded image. A
record that lies about those can make the premise false (never vacuous: a false premise is a
visible trust row). The Join must instantiate them from the launch record (D-ALLOCSTACK's
RLIMIT_STACK and the ELF's PT_LOAD extent).
-/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime
open IsaWitness.Std.UserView.Abi IsaWitness.Std.Cycle.Call CertiFFI.Generic.Runtime
open OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Standard OSWitness.Linux
open OSWitness.Standard.Call
open IsaWitness.Std (State)
open Sail (SailReal)
set_option autoImplicit false

local notation "VA" => IsaWitness.Std.UserView.Abi.VA

/-- The launch facts the heap premise is stated at. -/
structure LaunchRecord where
  vvar : VA
  vdso : VA
  fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction
  /-- The image load base (static PIE, randomized). -/
  base : VA
  /-- The image extent from `base` (the last PT_LOAD's end). -/
  imageLen : Nat
  /-- The stack reservation `[stackLo, stackHi)`: rlimit plus guard gap below the stack top. -/
  stackLo : VA
  stackHi : VA
  /-- The `struct rseq` glibc registered for the main thread. -/
  rseqArea : VA
  main : Nat
  tidOf : Nat → Nat

/-- The OS contract of the record's process. -/
abbrev LaunchRecord.os (r : LaunchRecord) : OSContract := linuxOS r.vvar r.vdso r.fa

/-- `va ∈ [lo, lo + n)`. -/
def InRange (lo : VA) (n : Nat) (va : VA) : Prop := ∃ j, j < n ∧ va = lo + BitVec.ofNat 64 j

/-- The [vdso] mapping's length on GB10 (row D-VDSO: 8192 bytes). -/
def vdsoLen : Nat := 8192

/-- Bytes the kernel or the environment may write whatever a callee does (design §2, R3). -/
def KWof (r : LaunchRecord) (va : VA) : Prop :=
  InBuffers (linuxRseq r.rseqArea).kernelFields va ∨ InRange r.vvar vvarLen va

/-- The stack reservation covers `[v.sp - n, v.sp)`. -/
def Resvof (r : LaunchRecord) (v : CallView) (n : Nat) : Prop :=
  r.stackLo.toNat + n ≤ v.sp.toNat ∧ v.sp.toNat ≤ r.stackHi.toNat

/-- The ranges the heap must avoid. -/
def Lof (r : LaunchRecord) : Layout where
  stackResv va := r.stackLo.toNat ≤ va.toNat ∧ va.toNat < r.stackHi.toNat
  image := InRange r.base r.imageLen
  envPages va := InRange r.vvar vvarLen va ∨ InRange r.vdso vdsoLen va

/-- The record describes the run at kernel state `k`, model state `s`. -/
def LaunchMatches (r : LaunchRecord) (k : LinuxK) (s : State) : Prop :=
  linuxRseqOf k (r.tidOf r.main) = some (linuxRseq r.rseqArea) ∧
  (∀ va, VvarByte k va ↔ InRange r.vvar vvarLen va) ∧
  r.stackLo.toNat ≤ (IsaWitness.Release.Export.CallView.callView s).sp.toNat ∧
  (IsaWitness.Release.Export.CallView.callView s).sp.toNat ≤ r.stackHi.toNat

/-- `lp_secp256k1_Secp256k1_Scalar_isCanonical` in signer-1657-p2 (07fea54d). -/
def isCanonicalOff : VA := 0x1b8e38#64
/-- `lean_alloc_small_object_core`. -/
def allocOff : VA := 0x310cc8#64
/-- `lean_free_object`. -/
def freeOff : VA := 0x2bfd34#64

/-- The isCanonical entry states of real executions, with the `Scalar` argument's block. -/
def EntriesIsCanonical (r : LaunchRecord) (real : Type) [SailReal real]
    (D : DeploymentConstraints r.os) (st : CallSt LinuxK) (blocks : List (VA × Nat)) : Prop :=
  ∃ x, D.Executes x ∧ ∃ k0 ys ks, SeqViewV1Data r.os real D r.tidOf r.main x k0 ys ks ∧
    ∃ i s k, prevState x r.main ys i = some s ∧ ks[i]? = some k ∧ st = .running k s ∧
      s.regs.PSTATE.EL = 0#2 ∧ (callProj r.os st).pc = r.base + isCanonicalOff ∧
      LaunchMatches r k s ∧ blocks = [((callProj r.os st).gpr 0, 72)]

/-- **The closed heap premise of the M2 card** (design §5, R-F). -/
def leanHeapPremiseM2 : Prop :=
  ∀ (r : LaunchRecord) (real : Type) [SailReal real] (D : DeploymentConstraints r.os),
    LeanHeapPremise (CallStep r.os real D (r.tidOf r.main)) (CallStep r.os real D (r.tidOf r.main))
      (callProj r.os) (callContent r.os) (KWof r) (Resvof r) Terminal (Lof r)
      (r.base + allocOff) (r.base + freeOff) 40 8192 (EntriesIsCanonical r real D)

end CertiFFI.Programs.Signer.Runtime
end
