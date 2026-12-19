/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Runtime.Defs.Premise
public import CertiFFI.Card.OS.Standard.V1CallStep
public import OSWitness.Linux.OS
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.SignerImage
public import CertiFFI.Programs.Signer.Interface.Facts
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.SignerFacts
/-!
# `leanHeapPremiseM2`: the closed heap premise of the M2 card (runtime-premise plan §5, R-F, S3.2)

The proposition the premises.tsv row (kind `runtime-premise`) names, PARAMETERIZED like TrustV
(burn-3 D-LEANHEAP FAIL 20:27Z): `leanHeapPremiseM2 r real D` is cited at the REAL launch record,
Sail instance and deployment, not quantified over all of them (a constructed `D` may set
`Executes := fun _ => True`). Every other argument of the generic
`CertiFFI.Card.Runtime.CalledHeapPremise` is a concrete definition; nothing is opaque. NO
antecedent (reviewer-3 R5-b; spine A landed at OSWitness a9ef059, so `stepV1` keeps content).

WHOLE-IMAGE PIN (burn-3): an entry counts only in an execution whose LAUNCH state holds the whole
pinned image d69f2a75 (`SignerImage.segments`: the four PT_LOADs' file bytes, and zero in their
`[filesz, memsz)` tails, .bss included: reviewer-3 R7) at `r.base` and starts at `r.base + e_entry`
(`ImageAtLaunch`). So the entries are those of runs of the real program from its
own start, not of arbitrary code containing isCanonical's bytes, and not a launch state placed at a
call site with a chosen `x0` (`Proofs.M2AllocCall.launch_not_entry`).

* `LaunchRecord`: what the Join reads off the launch: vvar/vdso bases, the seccomp filter, the image
  load base, the stack reservation `[stackLo, stackHi)` (at most RLIMIT_STACK, L2), the
  registered rseq area, the main thread.
* `KWof r`: the rseq kernel fields of the registered area and the [vvar] pages (design §2, R3).
* `Resvof r v n`: `[v.sp - n, v.sp)` lies in the stack reservation.
* `Lof r`: the stack reservation, the PROTECTED image `protectedImage` from `r.base`, [vvar] and
  [vdso] (8192 bytes, row D-VDSO). The protected image is the read-only part of the pinned image d69f2a75 (the R and
  R+X PT_LOADs and the GNU_RELRO segment: text, `.rodata`, `.eh_frame`, `.data.rel.ro`, GOT) plus
  the one `.data` slot the card reads, `Facts.dataSlot` (row D-DATASLOT). The rest of `.data`/`.bss` is NOT
  in it: mimalloc's `mi_theap_main`, `_mi_stats_main` and
  `mi_process_heap_main` (`.bss`) are written by the allocator's slow path and belong in
  the model's `private_` (reviewer-3 R4).
* `LaunchMatches r k s`: the record is THIS run's (reviewer-3 R6: every field the premise reads is
  tied to the run, so a record the Join never produces meets no entry): at the entry's kernel state
  the registered rseq area is `r.rseqArea`; the [vvar] bytes are `[r.vvar, r.vvar + vvarLen)`;
  every [vdso] byte of the record is a `.vdso` region; and `StackWindow`: SP is in
  `[stackLo, stackHi]`, every byte of the window is a recorded stack-growth page or an anonymous
  region, `stackHi` is neither (so the window ends at the first such byte above SP), and the window
  is at most the soft RLIMIT_STACK. ROW CONDITION C2 (reviewer-3, option (b)): `StackByte` admits
  any anonymous region, and `LinuxK.regions` is per byte (no VMA identity), so "the region holding
  SP" is not expressible. A window that is not the real stack would have to reach an anonymous
  mapping within RLIMIT_STACK of the stack top with no non-stack byte between; the premise row
  cites why no real run has one: arm64 uses the generic `mmap_base` (mm/util.c), whose gap below
  the stack is clamp(RLIMIT_STACK, 128 MiB, ...) + stack_guard_gap + random pad, and the signer
  makes no MAP_FIXED or hinted mapping there. Given that, a lying record can only SHRINK the
  reservation, which weakens what the premise gives and never falsifies it.
* The image base is tied by CONTENT (`EntriesIsCanonical`): the content at `r.base + Facts.isCanonicalOff` is
  isCanonical's exact code (`isCanonicalCode`, its 228 bytes per `.symtab`, the BL to the allocator
  among them). LaunchK records no image regions, so a tie to region backing could not be discharged
  by the Join; the code bytes it needs anyway. ROW CONDITION C1 (reviewer-3): an evidence fact
  that the byte string is at an executed PC only at the real base (once in the image's executable
  load, not in [vdso], and no other executable mapping: post-seal the filter allows mprotect only
  with prot 3 and mmap only anonymous; pre-seal the D-IMAGEUNMOD mapping list).
* `EntriesIsCanonical r real D`: the isCanonical entry states of real executions (an EL0 view state
  of some v1 sequential view of an execution, PC at `r.base + Facts.isCanonicalOff`, the record matching), each
  with its `Scalar` argument's block `(x0, 72)` (header plus eight limbs).
* `leanHeapPremiseM2`: at the actual launch record and deployment, `CalledHeapPremise` at
  `stepV1 := OSWitness.Standard.Call.CallStep`, `callProj`, `callContent`,
  `Call.Terminal`, the allocator entry `base + Facts.allocSmall`, free entry `base + Facts.freeObject`, size 40 and
  stack bound K = 8192 (row D-ALLOCSTACK).

The `Scalar` argument's block is `(x0, 72)`: header 8 plus 8 limbs of 8 bytes; isCanonical reads
exactly `[x0 + 8, x0 + 72)` (ldp at offsets 8..56, objdump of the pinned image d69f2a75; reviewer-3 D2).
-/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime
open IsaWitness.Std.UserView.Abi CertiFFI.Card.Rules.Std.Cycle.Call CertiFFI.Card.Runtime
open OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Standard OSWitness.Linux
open CertiFFI.Card.OS.Standard.Call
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
  /-- The stack reservation `[stackLo, stackHi)`: at most RLIMIT_STACK below the stack top. -/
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
def Resvof (r : LaunchRecord) (v : CallViewW) (n : Nat) : Prop :=
  r.stackLo.toNat + n ≤ v.sp.toNat ∧ v.sp.toNat ≤ r.stackHi.toNat

/-- The protected image of the signer, as `(offset, length)` from the load base: the R PT_LOAD, the
R+X PT_LOAD, GNU_RELRO (= PT_LOAD 2), and the `.data` slot `Words.scalarModulus` (8 bytes). Every
offset and length is a generated `Facts` name (Doug D2177). -/
def protectedImage : List (Nat × Nat) :=
  [(Facts.load0Vaddr, Facts.load0Memsz), (Facts.load1Vaddr, Facts.load1Memsz),
   (Facts.load2Vaddr, Facts.load2Memsz), (Facts.dataSlot, 8)]

/-- The ranges the heap must avoid. -/
def Lof (r : LaunchRecord) : Layout where
  stackResv va := r.stackLo.toNat ≤ va.toNat ∧ va.toNat < r.stackHi.toNat
  image va := ∃ o ∈ protectedImage, InRange (r.base + BitVec.ofNat 64 o.1) o.2 va
  envPages va := InRange r.vvar vvarLen va ∨ InRange r.vdso vdsoLen va

/-- `RLIMIT_STACK` (include/uapi/asm-generic/resource.h). -/
def rlimitStack : Nat := 3

/-- `va` is a recorded stack-growth page or an anonymous region at `k`. -/
def StackByte (k : LinuxK) (va : VA) : Prop :=
  k.stackReserve va ∨ ∃ p, k.regions va = some ⟨p, .anon⟩

/-- The record's stack window is the run's: it holds SP, consists of stack bytes, ends at the first
non-stack byte, and is at most the soft RLIMIT_STACK. -/
def StackWindow (r : LaunchRecord) (k : LinuxK) (sp : VA) : Prop :=
  r.stackLo.toNat ≤ sp.toNat ∧ sp.toNat ≤ r.stackHi.toNat ∧
  (∀ va : VA, r.stackLo.toNat ≤ va.toNat → va.toNat < r.stackHi.toNat → StackByte k va) ∧
  ¬ StackByte k r.stackHi ∧ r.stackHi.toNat - r.stackLo.toNat ≤ (k.rlimits rlimitStack).1

/-- The record describes the run at kernel state `k`, model state `s`. -/
def LaunchMatches (r : LaunchRecord) (k : LinuxK) (s : State) : Prop :=
  linuxRseqOf k (r.tidOf r.main) = some (linuxRseq r.rseqArea) ∧
  (∀ va, VvarByte k va ↔ InRange r.vvar vvarLen va) ∧
  (∀ va, InRange r.vdso vdsoLen va → ∃ p, k.regions va = some ⟨p, .vdso⟩) ∧
  StackWindow r k (CertiFFI.Card.Rules.Release.Export.CallView.callView s).sp

/-- `lp_secp256k1_Secp256k1_Scalar_isCanonical` (generated `Facts` name, Doug D2177). -/
def isCanonicalOff : VA := BitVec.ofNat 64 Facts.isCanonicalOff
/-- `lean_alloc_small_object_core`. -/
def allocOff : VA := BitVec.ofNat 64 Facts.allocSmall
/-- `lean_free_object`. -/
def freeOff : VA := BitVec.ofNat 64 Facts.freeObject

/-- isCanonical's code words **with their tie to the image** (reviewer-2 STEP B (a)): the
generated `SignerFacts.isCanonicalWords`, carried with `isCanonical_ok` (the card's bytes are the
pinned image's bytes at `Facts.isCanonicalOff`, in an executable load) and
`isCanonicalWords_bytes` (the words encode exactly those bytes). Every premise that cites `isCanonicalCode` reaches both proofs, so a wrong
generated word breaks the premise's own closure, not only the facts module. -/
def isCanonicalCodeTied : {ws : List Nat // SignerFacts.isCanonical.Ok ∧
    SignerFacts.isCanonical.card.code =
      ws.flatMap fun w => CertiFFI.Programs.Signer.Function.Card.LessThanBit.wordBytes (BitVec.ofNat 32 w)} :=
  ⟨SignerFacts.isCanonicalWords, SignerFacts.isCanonical_ok, SignerFacts.isCanonicalWords_bytes⟩

/-- isCanonical's code, `[isCanonicalOff, + Facts.isCanonicalSize)` (`.symtab`), as 32-bit words:
the generated words of the pinned image (`isCanonicalCodeTied`; no hand list, so a re-pin follows
the image). -/
def isCanonicalCode : List Nat := isCanonicalCodeTied.1

/-- The content at `a` is the word list `ws`. -/
def CodeAt (v : CallViewW) (a : VA) (ws : List Nat) : Prop :=
  ∀ j w, ws[j]? = some w → readLE v.toView (a + BitVec.ofNat 64 (4 * j)) 4 = some w

/-- The byte at index `j` of a lowercase hex string (none past its end). -/
def hexByteAt (h : String) (j : Nat) : Option (BitVec 8) :=
  let nib (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87
  if 2 * j + 1 < h.length then
    some (BitVec.ofNat 8
      (16 * nib (h.toList.getD (2 * j) '0') + nib (h.toList.getD (2 * j + 1) '0')))
  else none

/-- The launch state `(k0, s0)` holds the whole signer image at `r.base` (every PT_LOAD file byte,
in content), zero in each PT_LOAD's tail `[filesz, memsz)` (.bss, with mimalloc's
`mi_process_heap_main`, and the RELRO tail: `execve` zero-fills them; reviewer-3 R7), and starts
at the ELF entry point. -/
def ImageAtLaunch (r : LaunchRecord) (k0 : LinuxK) (s0 : State) : Prop :=
  (∀ seg ∈ SignerImage.segments, ∀ j, j < seg.2.1 →
    callContent r.os (.running k0 s0) (r.base + BitVec.ofNat 64 (seg.1 + j)) =
      hexByteAt seg.2.2.2 j) ∧
  (∀ seg ∈ SignerImage.segments, ∀ j, seg.2.1 ≤ j → j < seg.2.2.1 →
    callContent r.os (.running k0 s0) (r.base + BitVec.ofNat 64 (seg.1 + j)) = some 0) ∧
  (callProj r.os (.running k0 s0)).pc = r.base + BitVec.ofNat 64 SignerImage.entryOff

/-- The isCanonical entry states of real executions, with the `Scalar` argument's block. -/
def EntriesIsCanonical (r : LaunchRecord) (real : Type) [SailReal real]
    (D : DeploymentConstraints r.os) (st : CallSt LinuxK) (blocks : List (VA × Nat)) : Prop :=
  ∃ x, D.Executes x ∧ ∃ k0 ys ks, SeqViewV1Data r.os real D r.tidOf r.main x k0 ys ks ∧
    (∃ s0, prevState x r.main ys 0 = some s0 ∧ ImageAtLaunch r k0 s0) ∧
    ∃ i s k, prevState x r.main ys i = some s ∧ ks[i]? = some k ∧ st = .running k s ∧
      s.regs.PSTATE.EL = 0#2 ∧ (callProj r.os st).pc = r.base + isCanonicalOff ∧
      CodeAt (callProj r.os st) (r.base + isCanonicalOff) isCanonicalCode ∧
      LaunchMatches r k s ∧ blocks = [((callProj r.os st).gpr 0, 72)]

/-- A BL source in a real execution of the pinned launch, tied to the record at
that state. This ranges across the program, independently of the M2 card entry. -/
def ReachedM2 (r : LaunchRecord) (real : Type) [SailReal real]
    (D : DeploymentConstraints r.os) (st : CallSt LinuxK) : Prop :=
  ∃ x, D.Executes x ∧ ∃ k0 ys ks, SeqViewV1Data r.os real D r.tidOf r.main x k0 ys ks ∧
    (∃ s0, prevState x r.main ys 0 = some s0 ∧ ImageAtLaunch r k0 s0) ∧
    ∃ i s k, prevState x r.main ys i = some s ∧ ks[i]? = some k ∧ st = .running k s ∧
      s.regs.PSTATE.EL = 0#2 ∧ LaunchMatches r k s

/-- Prior unrestricted statement retained for the immediate-return negative control. -/
def leanHeapPremiseM2_legacy (r : LaunchRecord) (real : Type) [SailReal real]
    (D : DeploymentConstraints r.os) : Prop :=
  LeanHeapPremise (CallStep r.os real D (r.tidOf r.main)) (callProj r.os) (callContent r.os)
    (KWof r) (Resvof r) Terminal (Lof r)
    (r.base + allocOff) (r.base + freeOff) 40 8192 (EntriesIsCanonical r real D)

/-- **The heap premise of the M2 card** (design §5, R-F), at launch record `r`, Sail instance
`real` and deployment `D` (cited at the real ones). -/
def leanHeapPremiseM2 (r : LaunchRecord) (real : Type) [SailReal real]
    (D : DeploymentConstraints r.os) : Prop :=
  CalledHeapPremise (CallStep r.os real D (r.tidOf r.main)) (callProj r.os) (callContent r.os)
    (KWof r) (Resvof r) Terminal (ReachedM2 r real D) (Lof r)
    (r.base + allocOff) (r.base + freeOff) 40 8192 (EntriesIsCanonical r real D)

end CertiFFI.Programs.Signer.Runtime
end
