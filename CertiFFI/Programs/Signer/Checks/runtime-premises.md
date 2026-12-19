# Runtime premises: callee contracts for Lean runtime calls (D1772(4))

Status: DESIGN NOTE, docs only. Author runtime-arch-790c, 2026-12-16. Reviewers: sve-v (integrator),
burn-3. Nothing here is a premise yet. Doug decided D1-D4 YES (boss 13:32Z), and option A settles D5
(§8). The build plan is §9.

Revision r2 answers burn-3's REVISE on f02f73b:
- R1: `Satisfies` is universal, with a specific terminal predicate and a separate liveness clause (§2).
- R2: entry integrity is inside the one premise bundle, so it cannot be proved trivially (§5).
- R3: the frame excludes kernel-written user fields (rseq) and environment-written pages (§2).
- R4: `ret` lies outside the callee's call-tree text (§2).
Also: the `.data` row covers relocation passes; deleting a proved premise's row is enforced (§5).

Revision r3 answers reviewer-3's REVISE on 76d65ba (R-A to R-F, N1-N5):
- R-A: a `decompose` theorem: every real run of the caller splits into macro steps (§3).
- R-B: the allocator's footprint is `private_ v`. It is view-dependent and covers unmapped addresses;
  the fresh block comes out of it (§4).
- R-C: Rep is stable under any change that keeps `tpidr` and writes no `private_` byte, so live-block
  contents may change (§4).
- R-D: the liveness clause requires environment steps not to raise the rank, an OWN successor to
  exist, and `own ⊆ step` (§2).
- R-E: callRule carries the whole safety conclusion (§3).
- R-F: the row names one closed proposition, `leanHeapPremiseM2` (§5).
- Notes: first return is `pc = ret ∧ sp = entry sp` (N1); the OOM path corrected (N2); a lift lemma
  for UserCycle cards (N3); soundness vs KW/vDSO and the stack reservation (N4); the argument block in
  `h.live` (N5); `Terminal` narrowed (MED).
- r3.1, reviewer-3 PASS LOW notes L1-L4: two launch-record conditions (no `LEAN_ABORT_ON_PANIC`,
  finite `RLIMIT_STACK`); stability also keeps `private_` permissions; the macro step is defined by
  run shape only (§§2-4).
- r4, burn-3 R5 (J4 model finding): the frame and `Rep` are on CONTENT (`space.content`), not on
  `.mem` (§2).
- r5, reviewer-3 R5-b: the refinement is NOT an antecedent of the closed premise. In the current
  model it is refutable (reviewer-3's plant `rev3_not_silentRefined`, std axioms only), so an
  antecedent would make the premise a vacuous theorem. Option (A): the premise row waits for the
  Faults.lean re-freeze (D5), and `leanHeapPremiseM2` has no antecedent (§5).
- r6, Doug: D1-D4 YES. D5 is option (A): the spine re-freeze keeps content (ContentKept,
  RseqCsOnlyZero, no new lazyFree; burn-3 PASS, reviewer-3 PASS; LANDED on OSWitness main a9ef059,
  spine.lock c73e22d3), so `ResidencyRefined` is a theorem there. Option (B) and its D-LINUXOSR row are withdrawn. §9 is now a
  staged build plan.

Scope: M2's card, `lp_secp256k1_Secp256k1_Scalar_isCanonical` (`@facts:Signer.isCanonicalOff`, 57 instructions,
`CertiFFI/Programs/Signer/Spec/Interface.lean` segments 0-4). It calls three Lean runtime routines:
`lean_alloc_small_object_core` (segment 1), `lean_free_object` and `lean_dec_ref_cold` (segment 3).
The design is general: any later card that calls the runtime, or calls another card, uses the same
contract, call rule and swap.

historical: every image fact below is from `objdump`/`nm` of the v1 ELF 07fea54d
(`~/fleet/sprint/rta-repin/relink-1.elf`, sha256 `07fea54d…badf`), the pinned image when this was written. The
live pinned image is d69f2a75; its facts are the generated `@facts:Signer.*` table (`tools/facts/signer.tsv`). The header facts are from the
toolchain the recipe pins, `leanprover/lean4:v4.35.0` (`include/lean/lean.h`, `config.h`,
`mimalloc.h`).

## 1. What the callees are (measured)

| callee | address, size | direct callees in the image | writes (fast path) |
|---|---|---|---|
| `lean_alloc_small_object_core` | `@facts:Signer.allocSmall`, 0x84 (33 insns) | `_mi_malloc_generic` (slow path), `lean_internal_panic_out_of_memory` | TLS heap counter `[tpidr_el0 + 0x20]`; the page's free list and `used` count (`[x9 + 8]`, `[x9 + 16]`); the block's word 0 (`str xzr, [x0]`); `m_cs_sz` (`strh w19, [x0, #4]`) |
| `lean_free_object` | `@facts:Signer.freeObject`, 0xa4 | tail calls `mi_free` / `mi_free_size`; `mpz` destructor for big numbers | allocator metadata (via `mi_free`) |
| `lean_dec_ref_cold` | `@facts:Signer.decref.cold`, 0x140 | `__aarch64_ldadd4_acq_rel`, `mi_free`, `lean_del_core_other` (which reaches the task manager, m13 §1) | the object's rc, then the free path |

Consequences for the framework:
- **Not leaves.** A contract covers the whole call tree of its entry symbol. The premise boundary is
  the `bl` target, including everything it reaches.
- **Syscalls.** mimalloc's slow path (`_mi_malloc_generic`) can map memory: mmap, munmap and mprotect
  are on the seccomp allow list in restricted forms. A callee run is therefore NOT a `RunG UserCycle`
  run. It is a run of OSWitness's own-step relation (user cycles plus OS-mediated syscall returns).
  The contract is stated generic in the step relation, like `EntryToReturnG`, and instantiated at
  the Join (§3).
- **Termination.** The allocation can fail. `lean_internal_panic_out_of_memory` does `fprintf(stderr)`
  (lean_internal_panic+0x20), then `abort_on_panic` (`abort` only if `LEAN_ABORT_ON_PANIC` is set), then `exit(1)`
  (lean_internal_panic+0x2c) (reviewer-3 N2).
  - After the seal the stderr `write` is already seccomp KILL_PROCESS: the filter allows `write`
    only on fd 1.
  - Before the seal, `exit` runs the atexit handlers and stdio flushing, then `exit_group(1)`.
  - Either way the run ends in a terminal outcome. Either a contract allows "or the run ends", or it
    carries an "allocation never fails" premise. This is decision D1 (§8).
  - The call tree (for `text` and liveness) includes `exit` and its handlers.
- **Thread pointer.** The fast path finds the heap through `tpidr_el0`. `Abi.View` has no
  `tpidr_el0` field, so the contracts need one (an additive View field; §2).

## 2. A callee contract has the shape of a proved card

A proved function card (M1b: `EntryToReturnG` instantiated by the card) gives, from `AtEntry v base
img ret` and the card's pre, a run to `ret` whose final view satisfies the post, `Preserved`, and a
memory frame. A callee contract is that conclusion with a ghost state added, stated as a predicate
of the step relation:

```lean
-- IsaWitness (generic; D1743 placement: Cycle program machinery). Statements only.
structure CallContract (σ : Type) where
  pre    : View → σ → Prop                 -- arguments, ghost state at entry
  post   : View → σ → View → σ → Prop      -- results, ghost state at return
  writes : View → σ → VA → Prop            -- the write footprint (bytes it may change)
  stack  : Nat                             -- bytes below the entry SP it may use

/-- Bytes a kernel event or the environment may change while the callee runs, whatever the callee
does: the rseq kernel fields (`linuxRseq area`'s `kernelFields`, area .. area + 32; rseq is registered,
m16) and the environment-written pages ([vvar]). The Join supplies `KW` from the launch record
(the same idea as J2 v2's footprint `F`). -/
abbrev Footprint (C : CallContract σ) (KW : VA → Prop) (v : View) (g : σ) (va : VA) : Prop :=
  C.writes v g va ∨ InStackBelow v C.stack va ∨ KW va
-- KW also contains the bytes that are lazy-free at entry (`k.lazyFree`): under the re-frozen
-- Faults.lean (ContentPreserving ∨ LazyZero) such a byte may read 0 after a silent event. They are free memory inside `private_`; no caller
-- keeps data there. The refinement adds no lazy-free page, so the set does not grow.

/-- The FIRST return: `pc = ret` with SP back at its entry value (reviewer-3 N1). A re-entrant hit of
`ret` inside the callee (a deeper frame) has a lower SP, so it is not a return. That needs no
condition on the call tree's text. -/
def Returned (proj) (s t : State) (ret : VA) : Prop := (proj t).pc = ret ∧ (proj t).sp = (proj s).sp

/-- SAFETY (universal; burn-3 R1). From any entry state meeting `pre` (with SP 16-byte aligned and
`C.stack` bytes of stack reservation below it), EVERY run of `step` that has not returned yet is
either still running, or at its first return it satisfies the post, the preserved set, `tpidr` and
the frame, or it has reached a terminal outcome. -/
def SatisfiesSafe (step : State → State → Prop) (proj : State → View) (KW : VA → Prop)
    (Resv : View → Nat → Prop) (entry : VA) (C : CallContract σ) : Prop :=
  ∀ s ret g, (proj s).pc = entry → (proj s).x 30 = ret → (proj s).sp % 16 = 0 →
    Resv (proj s) C.stack → C.pre (proj s) g →
    ∀ n t, RunG step n s t → NoEarlierReturn step proj s ret n t →
      Terminal t ∨ ¬ Returned proj s t ret ∨
      ∃ g', C.post (proj s) g (proj t) g' ∧ Preserved (proj s) (proj t) ∧
        (proj t).tpidr = (proj s).tpidr ∧
        (∀ va, ¬ Footprint C KW (proj s) g va → contentOf t va = contentOf s va) ∧
        PermsConfined (proj s) (proj t) (Footprint C KW (proj s) g)

/-- LIVENESS (separate clause; reviewer-3 R-D). `own ⊆ step`. From a state reached before the first
return and not terminal:
- an OWN successor exists;
- every own step returns or lowers the rank;
- every environment step leaves the rank unchanged or lower.
So every run returns or ends within finitely many own steps, and callRule's progress half has an own
step to take. -/
def SatisfiesLive (step own : State → State → Prop) (proj : State → View) (Resv : View → Nat → Prop)
    (entry : VA) (C : CallContract σ) : Prop :=
  (∀ u u', own u u' → step u u') ∧
  ∃ rank : State → Nat, ∀ s ret g u, (proj s).pc = entry → (proj s).x 30 = ret →
    (proj s).sp % 16 = 0 → Resv (proj s) C.stack → C.pre (proj s) g →
    ReachedBeforeReturn step proj s ret u → ¬ Terminal u →
      (∃ u', own u u') ∧
      (∀ u', own u u' → Returned proj s u' ret ∨ rank u' < rank u) ∧
      (∀ u', step u u' → ¬ own u u' → rank u' ≤ rank u)

def Satisfies step own proj KW Resv entry C : Prop :=
  SatisfiesSafe step proj KW Resv entry C ∧ SatisfiesLive step own proj Resv entry C
```

- `Preserved` is the existing AAPCS64 set (X19-X29, SP, D8-D15, FPCR, DIT, SSBS). This is
  reviewer-2's (d): each callee's contract carries it, so the caller's `x19..x23, x29` survive the
  call.
- `tpidr` is the new View field. The program never writes TPIDR_EL0, so it is part of the preserved
  set.
- `InStackBelow v k va`: `va ∈ [v.sp - k, v.sp)`. This is the callee's own frame. The caller's frame
  lies at or above the entry SP, so the frame clause preserves it, including the caller's saved
  `x29`/`x30`.
- `Terminal t` is a SPECIFIC outcome, not a parameter: `exit_group`, seccomp `KILL_PROCESS`, or a kill
  from outside (SIGKILL, A-F9). A free `Ends` would make the contract vacuous, because a SIGKILLed run
  always exists (burn-3 R1).
  - Narrowed (reviewer-3 MED): a fatal signal caused by the callee's OWN instruction (SEGV, BUS,
    ILL) is NOT terminal here. So a contract also says the callee does not fault, which makes the
    premise stronger but still true.
  - That is why the pre carries SP alignment (Linux sets SCTLR_EL1.SA0) and the stack reservation
    `Resv v k` (the stack VMA's rlimit reservation plus guard gap covers `[sp - k, sp)`).
  - `C.stack` bounds the WHOLE call tree, including the slow path and the OOM path, not only the
    fast path's 32 bytes.
  - Launch-record conditions (L1, L2), stated as Deploy conditions next to `Resvof r`:
    - `LEAN_ABORT_ON_PANIC` is unset in the launch environment. Otherwise a pre-seal OOM calls
      `abort` (SIGABRT via `tgkill`), which is not a narrowed `Terminal` outcome and has no own
      successor. After the seal `rt_sigprocmask` is already a seccomp kill.
    - `RLIMIT_STACK` is finite. With an unlimited limit Linux uses the legacy bottom-up mmap layout,
      the reservation is undefined, and an arena may be placed where the stack would grow.
- `Returned` (N1) replaces the R4 text condition. A sound call tree includes address-taken roots and
  the OOM path's `exit` handlers, so it can include the caller's own text, and `¬ text (pc + 4)`
  would then fail. The SP check needs no call-tree text.
- `NoEarlierReturn` / `ReachedBeforeReturn`: no earlier state of the run is `Returned`. The clause
  constrains the FIRST return.
- **Frame on content (burn-3 R5).** `contentOf s = space.content k u` of the OSWitness state, the
  J2 v2 notion: the bytes a page holds whether or not it is resident. In the current Linux model,
  `silentWith`/`resolve` may change residency (`u.mem va` becomes `none`) and set `stored` freely
  (Faults.lean:88/94). A frame on `.mem` is therefore false over `stepV1` even for a correct
  mimalloc. The content frame holds once the silent event is refined (see `leanHeapPremiseM2`).
  `Rep` and the AllocSmall/FreeSmallCtor posts likewise read content.
- `KW` (R3): every return to user may rewrite the rseq kernel fields (glibc registers rseq, m16), and
  the environment rewrites [vvar] at any time. The frame therefore holds outside them. Callers keep no
  data there; for `isCanonical`, nothing.
- `PermsConfined` (renamed, N5): `readable`/`exec` may change, both granted and revoked (mimalloc
  purge), only at addresses in the footprint. The caller's stack, `.data` and `.rodata` permissions are
  kept.
- A proved card is a `CallContract` (with σ = `Unit`) plus a proof of `Satisfies`. Its
  `EntryToReturnG` gives liveness, and its invariant over every step gives safety. That is the shape
  the swap needs (§5).

## 3. The call rule: a callee as one macro step

The caller's card proves `StepFactsG` over its own text. At a `bl target` the next instruction
leaves the caller's region, so the plain `StepFactsG` cannot step over the call. The generic fix,
proved once in IsaWitness:

```lean
/-- The caller's step: an ordinary step that is not a `bl` to a contracted target, or a whole call:
the `bl` cycle followed by a run of `step` to the first `Returned` (pc + 4) or a `Terminal` state. -/
def StepWithCalls (step) (proj) (calls : List (VA × Σ σ, CallContract σ)) : State → State → Prop

-- `StepWithCalls` is defined by RUN SHAPE only (reviewer-3 L4): an ordinary step, or a `bl` to a
-- contracted target followed by a run of `step` to the first `Returned` (pc + 4, SP at the `bl`) or
-- to a `Terminal` state. The contract's post is NOT in the definition, so `decompose` can hold;
-- callRule supplies the post.
theorem flatten : RunG (StepWithCalls step proj calls) n s t → ∃ m, RunG step m s t

/-- The converse (reviewer-3 R-A). Every REAL run of the caller from its entry, up to its first
return, splits into macro steps, possibly ending inside an unfinished callee run. Safety is
universal, so the caller must cover every real run. Different runs differ (the kernel picks mmap
addresses, environment steps interleave), so `flatten`'s existence alone is not enough. -/
-- The invariant `decompose` carries across macro steps uses the same CONTENT frame (R5).
theorem decompose :
  RunG step n s t → NoEarlierReturn step proj s retCaller n t →
  ∃ k u, RunG (StepWithCalls step proj calls) k s u ∧
    (u = t ∨ (AtContractedBl (proj u) calls ∧
              ∃ m, RunG step m u t ∧ NoEarlierReturn step proj (bl-successor u) (pcOf u + 4) m t))

theorem callRule :   -- what the caller may assume after a call (universal, from SatisfiesSafe)
  Satisfies step own proj KW Resv target C → AtBl (proj s) target → (proj s).sp % 16 = 0 →
    Resv (proj s) C.stack → C.pre (callee entry view) g →
  (∃ t, StepWithCalls … s t) ∧                       -- progress (SatisfiesLive)
  ∀ t, StepWithCalls … s t →                          -- every completed call: the WHOLE conclusion
    Terminal t ∨ ((proj t).pc = pc + 4 ∧ C.post … ∧ Preserved … ∧ (proj t).tpidr = (proj s).tpidr ∧
      content frame outside Footprint … ∧ PermsConfined …)  -- R-E; R5: frame on space.content
```

At a `bl`, the caller's obligations are:
1. **Arguments.** `C.pre` at the callee's entry view (X0…, ghost state).
2. **Return address.** `bl` sets `X30 = pc + 4`. The caller has already saved its own X30 in its
   frame (segment 1's `stp x29, x30`), and the frame clause keeps that slot.
3. **Clobbers.** After the call the caller may use only `Preserved` registers, `tpidr` and memory
   outside `Footprint` (which includes KW). Unknown, except what `C.post` says (X0 = the result):
   - X0-X18 (X18 is a temporary on Linux), X30, NZCV, FPSR;
   - V0-V7, V16-V31 and the high halves of V8-V15;
   - the SVE Z/P/FFR state.
4. **Rank.** The macro step counts as one step of the caller's rank, so the caller's termination
   argument is unchanged. The callee's termination is in its contract.

The caller's conclusion is universal. Over `StepWithCalls` the card proves its invariant for every
macro step (callRule's ∀-half), and `decompose` carries it to every real run. Its liveness uses
`EntryToReturnG` with `step := StepWithCalls …`, and `flatten` turns the result into a real run. So a
proved caller is again a `Satisfies` contract (the swap story and card-to-card calls). Nothing card-specific is in `flatten` or
`callRule`. A call to a PROVED card (`lessThanBit` from `isCanonical`) uses the same rule with that
card's contract, so card-to-card calls and runtime calls compose the same way.

**Step relation.** It is generic in `step`. Leaf cards may use `UserCycle`. The Join instantiates
`step` with OSWitness's own-step relation, user cycles plus syscall returns, which the allocator's
slow path needs (D4).

**Lift (reviewer-3 N3).** A card proved over `UserCycle` (lessThanBit) must keep its contract when
environment steps interleave. Lemma: a svc-free card whose reads avoid `KW` satisfies the same
contract under the own-step relation with environment steps. Listed in §9.

## 4. The Lean heap as an abstract predicate

The allocator contracts need a ghost heap σ that is tied to real memory without fixing mimalloc's
representation now. That way a later proof can supply the real invariant. Use an abstract
representation predicate (the separation-logic "abstract predicate" pattern):

```lean
-- phasec CertiFFI/Runtime (Lean-runtime-specific, program-agnostic; D1743). Defs only.
structure Heap where
  live : List (VA × Nat)                       -- allocated blocks (address, byte size)

structure HeapModel where
  Rep      : View → Heap → Prop    -- "memory holds a valid mimalloc heap with these live blocks"
  region   : View → VA → Prop      -- where heap blocks may lie
  private_ : View → VA → Prop      -- allocator-owned: metadata, TLS heap fields at tpidr+0x20,
                                   -- free blocks, and the UNMAPPED addresses the allocator may map
```

`region` and `private_` depend on the view and may include unmapped addresses (reviewer-3 R-B). A
slow path that maps new arena or metadata pages then writes inside `private_ v` of the entry view.
Without that, the contract would be false for the real mimalloc, and a false hypothesis makes the
C-claim say nothing.

A `HeapModel` is SOUND for a layout `L` (from the launch record: the stack RESERVATION (rlimit plus
guard gap, not just the current VMA), the image's `.data`/`.rodata`/`.got`, [vdso]/[vvar], and KW)
when, with `Rep v h`:
- `region` and `private_` are disjoint from the stack reservation, the image, [vdso]/[vvar] and KW
  (N4: rseq lives in glibc's struct pthread near `tpidr`; mimalloc's TLS fields are at
  `tpidr+0x20`, a different range);
- the live blocks lie in `region`, do not overlap each other, and are outside `private_`;
- `Rep` is STABLE under any view change `v → v'` that keeps `tpidr` and changes neither the content
  nor the permissions of any `private_ v` byte (R-C; L3: an unmap or mprotect alone is a change;
  R5: "content" is `space.content` (`u.mem <|> stored`), not `.mem`, so a residency change alone is
  not a change).
  Contents of live blocks may change, registers are arbitrary, and so the caller's own stores into
  its object keep `Rep`. The real allocator does not read live-block contents; free's tag read is
  FreeSmallCtor's pre, not `Rep`.

The per-routine contracts, over a `HeapModel M`:

**AllocSmall M sz.** This is `lean_alloc_small_object_core`, for a constant `sz` (M2: 40).
- pre: `x0 = sz`, `sz` a positive multiple of 8 and at most `MI_SMALL_SIZE_MAX`; `M.Rep v h`.
- post: `p := x0'`, with
  - `p % 8 = 0`;
  - `[p, p + sz)` was in `M.private_ v` at entry, free or unmapped (so it is disjoint from every
    block in `h.live`: freshness);
  - `[p, p + sz)` is now EL0-readable and writable, inside `M.region v'` and outside
    `M.private_ v'`;
  - the 16-bit word at `p + 4` = `sz` (`m_cs_sz`: lean.h "Initializes `m_cs_sz`"; the image's
    `strh w19, [x0, #4]`);
  - `M.Rep v' (h with (p, sz) added)`.
- writes: `M.private_ v` (R-B: stated at the ENTRY view; the new block is inside it).

**FreeSmallCtor M.** This is `lean_free_object` on a constructor object.
- pre: `x0 = p`, `(p, sz) ∈ h.live`, header tag 0 (constructor, any tag ≤ 0xf4 takes the `mi_free`
  path); `M.Rep v h`. (reviewer-3: the `m_cs_sz` conjunct of r2 is unused by the image and is
  dropped.)
- post: `M.Rep v' (h with p removed)`.
- writes: `[p, p + sz) ∪ M.private_ v` (`p` is an input, so this is expressible at entry).

**Lean objects.** `Abi.ObjAt`/`LeanHeader` stay the object vocabulary. The caller writes the header
itself: segment 2's `stp w8, w9, [x0]` sets rc 1 with `m_cs_sz` and tag/other 0, and writes the
fields.

### reviewer-2's M2 obligations under this design

- **(e) Allocation freshness.** `[p, p + 40) ⊆ M.region`. Soundness makes `region` disjoint from the
  stack, which holds the frame `[sp', sp' + 64)`, and from the image, which holds `scalarModulus` in
  `.rodata` `@facts:Signer.dataSlot.value` and its pointer in `.data` `@facts:Signer.dataSlot`. So segment 2's stores clobber neither.
- **(d) Callee-saved, per callee.**
  - `Preserved` is in every contract (§2): `x19..x23, x29, sp` across the allocation, and `x20`
    across the free.
  - Across `lessThanBit` it comes from that card's own post. Proved; no premise.
  - The premise's evidence: a mechanical disassembly check over each callee's call tree that every
    write to X19-X29/D8-D15 is restored from its own save slot, and that there is no `msr` to
    FPCR/DIT/SSBS/TPIDR_EL0. This uses the same objdump pipeline as m13.
- **(c) `.data` written only by relocation and the initializer.** This is a value invariant, not a
  callee property.
  - The card's pre states `read64 (base + dataSlot) = base + dataSlot.value` and `ObjAt (base + dataSlot.value) …` (`@facts:Signer.dataSlot`, `@facts:Signer.dataSlot.value`).
  - DURING the card nothing writes the slot. The callee footprints are heap, `private_` and stack
    below SP, all disjoint from the image by soundness. `lessThanBit` has no store instruction.
  - BEFORE the card, the Join needs an evidence row in the class D1772(3) allows (a call graph on
    the pinned image): historical: in v1 07fea54d the only stores to `lp_secp256k1_Secp256k1_Words_scalarModulus` are `R_AARCH64_RELATIVE` and the
    module initializer, which stores the same pointer.
  - The row also shows that no relocation pass runs AFTER the module initializer (burn-3). The
    static-PIE self-relocation (`_dl_relocate_static_pie`) runs once, before `.preinit_array`, and
    nothing else applies `R_AARCH64_RELATIVE`.
  - Also: `@facts:Signer.dataSlot.value` is in `.rodata` (read-only). The filter's `mprotect` allows prot = 3 (RW), so
    the row must also show that no reachable `mprotect` targets the image. mimalloc's calls target
    its own arena.

## 5. Premise now, proof later

A premise is a contract with no proof, stated as a named `Prop` constant:

```lean
-- phasec CertiFFI/Runtime/Premises.lean (Defs only; C-split)
def LeanHeapPremise (step own proj KW Resv L) (Entries : State → List (VA × Nat) → Prop) : Prop :=
  ∃ M : HeapModel, M.Sound L ∧
    Satisfies step own proj KW Resv (sym "lean_alloc_small_object_core") (AllocSmall M 40) ∧
    Satisfies step own proj KW Resv (sym "lean_free_object") (FreeSmallCtor M) ∧
    -- entry integrity, INSIDE the same existential (burn-3 R2): at every card entry the Join
    -- presents, with the heap blocks its arguments point to, Rep holds with those blocks live.
    (∀ s blocks, Entries s blocks → ∃ h, M.Rep (proj s) h ∧ ∀ b ∈ blocks, b ∈ h.live)

/-- The CLOSED proposition the premises.tsv row names (reviewer-3 R-F). Every argument is a
concrete def from the Join, none opaque and none a parameter:
- `ownStepV1` / `stepV1`: OSWitness's own-step relation at `linuxOS`/`v1Deploy`;
- `KWof r` and `Resvof r` and `Lof r`: from the launch record;
- `sym` from the pinned image's symbol table;
- `EntriesIsCanonical r`: the isCanonical entry states of real executions, each with its `Scalar`
  argument's block.
- NO antecedent (reviewer-3 R5-b). The content frame needs the silent event and the resolved fault
  to keep content. Before the re-freeze the model allowed an unconstrained `stored` (old
  Faults.lean:96), and reviewer-3's plants `rev3_not_silentRefined` / `rev3_not_residencyRefined`
  refuted the refinement; an antecedent would have made the premise a vacuous theorem.
- Option (A), DECIDED (Doug 13:08Z): the spine re-freeze adds ContentKept (outside this thread's rseq
  kernel fields, content kept or a lazy-free byte reads 0), RseqCsOnlyZero and no-new-lazyFree to
  `silentWith`/`resolve` (osw/spine-a-faults 69fe0ad; burn-3 PASS, reviewer-3 PASS, with
  `residencyRefined` a theorem using [propext] and the old refutation plants no longer compiling).
  `stepV1` itself then keeps content, and `leanHeapPremiseM2` below is stated over `stepV1` with no
  antecedent. The premise row is registered only after that re-freeze lands on OSWitness main;
  it LANDED at a9ef059 (spine.lock c73e22d3), so §9 stage S3 is unblocked on that input. Option (B) (a refined `stepV1R` plus the D-LINUXOSR row) is withdrawn: after the
  land `linuxOSR = linuxOS` (reviewer-3 plant `rev3_OSR_eq`).
- Deployment obligations the generic ledger row leaves out of contract scope (reviewer-3 N2):
  other-process or file writers have no contract step. For v1 they are discharged by D-IMAGEUNMOD
  (the only file-backed mappings are the image, write-denied by ETXTBSY) and by anonymous-only
  post-seal mappings. These are Doug's accepted operating rules (no memory offlining during a run;
  no external writer to the signer's file-backed mappings).
- Gate check: a premise's statement must not be refutable from main. The old refutation plants
  must keep FAILING to compile against the re-frozen spine (burn-3's regression check).
- LazyZero (kept by the re-freeze as the only content change) is excluded post-seal by the seccomp evidence row
  `OSWitness.Linux.linuxSeccomp` (calls.tsv; signer_v1_filter allows only 94/64/98/22/222/215/226):
  `madvise` (233) is not allowed, so a purge is a seccomp kill (Terminal).
The end-to-end theorem takes exactly this hypothesis, and the swap proves exactly this. -/
def leanHeapPremiseM2 : Prop :=
  ∀ r : LaunchRecord,
    LeanHeapPremise stepV1 ownStepV1 projV1 (KWof r) (Resvof r) (Lof r) (EntriesIsCanonical r)
```

- **Why entry integrity is inside the bundle (R2).** Without the last conjunct the bundle is
  trivially provable: take `Rep := fun _ _ => False` and an empty `region`/`private_`. Then
  soundness and both `Satisfies` hold vacuously, since every pre requires `Rep`. A "proof" of that
  kind would let C-claim delete the row while nothing real was proved. With the entry conjunct,
  `Rep` must hold at real card entries, so `False` is excluded.
  - Non-vacuity (reviewer-3 R-F): once `Entries` is the fixed `EntriesIsCanonical`, `Rep := False`
    forces `Entries` to be empty. That is sound: the end-to-end claim is then empty too, which is
    an honest outcome. The r2 "witness rule" is not in the statement, so the gate cannot enforce it.
    It is replaced by an optional CHECKED lemma registered with the proof,
    `entriesIsCanonical_nonempty` (some real execution reaches isCanonical's entry), which the
    claims registry lists.
- **One bundle, one existential.** The contracts share `M`. A separate premise per routine would let
  each pick its own `Rep`, so free would not be about alloc's blocks. The existential is what a proof
  later discharges: it exhibits mimalloc's real invariant and proves both contracts.
- **The card is parametric.**
  `isCanonical_card : ∀ M, M.Sound L → Satisfies … (AllocSmall M 40) → Satisfies … (FreeSmallCtor M) → M.Rep (proj s) h → (scalarArg, 72) ∈ h.live → card statement`.
  N5: the argument block in `h.live` is what makes allocation freshness keep segment 2's stores off
  the argument.
  The Join takes `M` and the entry fact from the one premise.
  It never sees mimalloc.
- **Registration.** `tools/premises.tsv` gets a row: kind `runtime-premise`, constant
  `CertiFFI.Runtime.leanHeapPremiseM2` (the closed proposition), owner Doug, evidence (§6), verdict pending until burn-3
  reviews and Doug accepts.
- **C-claim.** The end-to-end theorem's hypotheses may include a constant only if it has a
  premises.tsv row. This needs one gate change (lane 4): accept kind `runtime-premise` exactly as
  `deployment-premise`.
- **Swap.** A later `theorem leanHeapM2 : leanHeapPremiseM2` has exactly the row's statement. The end-to-end
  theorem is re-derived by applying it; the cards and their proofs do not change. C-claim then sees
  the constant is no longer a hypothesis, and the row is deleted. ENFORCED, not optional (burn-3): a
  gate fails if a premises.tsv constant has a proof (a theorem of exactly that statement is in the
  registry) while its row remains. A stale row would misreport the trust.
- **Proving it later** needs mimalloc's call tree (fast path about 30 instructions, slow path large
  plus syscalls) carded through the same `Satisfies`. That is a large but well-posed task. The
  framework does not get in its way.

**Heap integrity at card entry** is the last conjunct of `LeanHeapPremise` (R2), not a separate
premise. It says the whole Lean program has not corrupted the heap before the card runs. No card can
prove it alone, and it is the most expensive part to remove later, because only a whole-program
proof discharges it.
- Evidence: Lean's memory safety (no `unsafe`/`@[extern]` in signer `src/` except the declared
  FFI), the pinned runtime, `ExecSingleThread`.
- `Entries` is supplied by the Join: the card-entry states of real executions, each with the heap
  blocks its arguments point to (for `isCanonical`, the `Scalar` argument).
- Decision D2.

## 6. Evidence for the premise rows

Per routine, all on the pinned image, reproducible:
1. **Image bytes.** Symbol, address, size and sha256 of the bytes for the entry and for every
   function in its call tree. The call tree comes from `m13/cg.py`, rooted at the entry, sound
   (address-taken roots included).
2. **Header source.** lean.h v4.35.0 is the contract text:
   - `lean_alloc_small_object_core`: "Requires `sz` to be a positive multiple of
     `LEAN_OBJECT_SIZE_DELTA` [8] of at most `MI_SMALL_SIZE_MAX`. Initializes `m_cs_sz`."
   - `lean_free_object` and `lean_dec_ref_cold`: their declarations, plus `lean_dec_ref`'s inline
     rc protocol.
   - The runtime's `.cpp` sources are not on GB10, and fetching them is outside contact. The image
     bytes are therefore the authority, and the header is the documentation.
3. **Disassembly checks (mechanical).**
   - callee-saved restore and no system-register writes, as in §4 (d);
   - stack bound per call tree, by summing frame sizes along the deepest path (fast path: 32 bytes
     at the entry);
   - the fast path's stores are exactly the four in §1.
4. **Measurement (optional, GB10).** A small C harness linked against the same toolchain's
   `libleanrt.a` calls `lean_alloc_small_object_core(40)` N times interleaved with
   `lean_free_object`. It checks:
   - 8-byte alignment;
   - `m_cs_sz` = 40;
   - pairwise disjointness of live blocks;
   - blocks outside the stack and image ranges (`/proc/self/maps`).

   This is measurement class, labelled evidence, not proof.

## 7. What M2 needs: two premises, not three

`lean_dec_ref_cold` is unreachable in `isCanonical` under the card's own facts:
- segment 2 stores rc = 1 at `p` (`stp w8, w9, [x0]` with `w8 = 1`);
- `lessThanBit` has no store instruction (35 instructions: ldp/ALU/ret, PHASE-C-ARCH §5), so its card's frame leaves memory unchanged;
- `ExecSingleThread` means no other writer;
- so segment 3 reads `rc = 1` and takes `lean_free_object`.

The cold branch (`rc < 1`) is dead, and the card can prove it. That removes a premise whose call
tree reaches `lean_del_core_other` and the task manager. **Recommendation:** register no
`lean_dec_ref_cold` premise for M2. The framework handles it unchanged when a later card needs it:
its contract is "FreeSmallCtor when rc = 1, else rc decremented".

## 8. Decisions for Doug (DECIDED: D1-D4 YES, boss 13:32Z; D5 = option A)

- **D1. Termination.** Do callee contracts, and the Join's conclusion for cards that allocate, say
  "returns with post, or the run ends"? Out of memory → `fprintf(stderr)` → `exit(1)`: a seccomp
  kill at the stderr write after the seal, `exit_group(1)` before it (N2). As revised:
  - a UNIVERSAL safety clause;
  - `Terminal` = `exit_group`, seccomp kill, or an external kill, NOT the callee's own faults
    (reviewer-3 MED), so a contract also says "does not fault";
  - a separate liveness clause.
  - Alternative: a premise that allocation never fails. Stronger trust; not measurable in general.
  - Recommend the disjunct: it is true, and the v1 claim already treats termination as an outcome
    (A-F9).
- **D2. Heap integrity at entry (§5).** Should it be named, as the last conjunct of the ONE premise
  `LeanHeapPremise` (R2: without it the bundle is trivially provable)?
  - Alternative: leave it as an OPEN item on the card, under D1772(2): it lands, but is not claimed.
  - Recommend: name it inside the bundle (burn-3 agrees), so the C-claim is honest about what it
    trusts.
- **D3. `lean_dec_ref_cold`.** Drop it for M2: the branch is dead and provable (§7). Recommend yes.
- **D4. Step relation.** Should contracts be stated generic in `step` and instantiated at
  OSWitness's own-step relation, because the allocator's slow path makes syscalls?
  - Alternative: assume the fast path only. That is false in general: a page can run out.
  - Recommend generic.

- **D5 (cross-reference, burn-3 R5 / reviewer-3 R5-b).** SETTLED by option (A): the re-freeze
  keeps content except lazy-free → 0 (§5). J4's `linuxQuietLaws` holds with no residency hypothesis
  on the re-frozen spine (`linuxQuietLaws_spine`).

## 9. Build plan (staged; stages ≤ 6 h, pieces ≤ 60 min)

Rules: each piece is ≤ 60 min with one owner and one reviewer, and is landed by the integrator
(sve-v) only after its review. A stage starts only when its inputs have landed. Owners follow the
r5 table. Capacity is to be confirmed by each owner before boss releases a stage (status column).

**S1: framework definitions (≈ 5 h; inputs: none). RELEASED by boss 13:41Z, with S1.1 and S1.6 moved to surge.
Order: S1.1, S1.3, S1.6 first, since S1.4/S1.5 and S2 use their signatures; S1.2 (sve-v) after spine change 2.** IsaWitness Cycle, OSWitness non-spine.
Reviewer: reviewer-2.

| # | piece | owner | est |
|---|---|---|---|
| S1.1 | `View.tpidr` (additive) + `Returned` (pc = ret ∧ sp = entry sp) | surge | 30 min |
| S1.2 | `Terminal` (exit_group / seccomp kill / external kill; not own faults), `KW`, `Resv` (OSWitness non-spine) | sve-v | 45 min |
| S1.3 | `CallContract` structure (pre/post/footprint/frame on content, PermsConfined, tpidr kept) | surge | 45 min |
| S1.4 | `SatisfiesSafe` (universal, first-return) | surge | 60 min |
| S1.5 | `SatisfiesLive` (own ⊆ step, own successor, env steps don't raise rank) | surge | 45 min |
| S1.6 | `StepWithCalls` (by run shape) + `flatten` (defs) | surge | 60 min |

**S2: framework theorems (≈ 5 h; inputs: S1).** Reviewer: reviewer-2, with burn-3 for S2.4.

| # | piece | owner | est |
|---|---|---|---|
| S2.1 | `decompose`, part 1: run → macro steps, the no-call case | surge | 60 min |
| S2.2 | `decompose`, part 2: the call case, first return | surge | 60 min |
| S2.3 | `callRule` (whole safety conclusion carried, R-E) | sve-v | 60 min |
| S2.4 | lift lemma, part 1: svc-free `UserCycle` card, reads avoid KW, own steps | sve-v | 45 min |
| S2.5 | lift lemma, part 2: interleaved environment steps (N3) | sve-v | 45 min |

**S3: heap model and premise row (≈ 4 h; inputs: S1, and the spine-A re-freeze, LANDED at OSWitness
main a9ef059).** Reviewer: burn-3 (phasec), reviewer-3 for S3.3.

| # | piece | owner | est |
|---|---|---|---|
| S3.1 | `Heap`, `HeapModel`, `Sound` (defs, `CertiFFI/Runtime`) | sve-byte | 45 min |
| S3.2 | `AllocSmall`, `FreeSmallCtor`, `LeanHeapPremise`, `leanHeapPremiseM2` (defs) | sve-byte | 45 min |
| S3.3 | premises.tsv row `leanHeapPremiseM2` (kind runtime-premise), with the refutation-gate check against the old plants | runtime-arch | 30 min |
| S3.4 | evidence scripts: closure sha256 per call tree + callee-saved / no-sysreg-write scan | runtime-arch | 45 min |
| S3.5 | evidence: whole-tree stack bound, including slow and OOM paths | runtime-arch | 45 min |
| S3.6 | `.data` slot evidence row (stores to `@facts:Signer.dataSlot`; no `mprotect` on the image) | runtime-arch | 45 min |

**S4: gate (≈ 1.5 h; inputs: none, can run alongside S1).** Reviewer: burn-3.

| # | piece | owner | est |
|---|---|---|---|
| S4.1 | C-claim accepts kind `runtime-premise` exactly as `deployment-premise` | sve-c | 30 min |
| S4.2 | C-claim fails when a premises.tsv constant has a proof while its row remains, + plants | sve-c | 60 min |

**S5: the card (inputs: S2, S3, S4).** `isCanonical` card on top, owner sve-byte, estimate per the M2
plan; not part of this plan.

Critical path: S1 → S2 → S5, with S3 waiting on S1 and on the spine-A land. S4 is independent.
Total owner time: surge ≈ 6 h (S1.1, S1.3-S1.6, S2.1-S2.2), sve-v ≈ 3.25 h (S1.2, S2.3-S2.5),
sve-byte ≈ 1.5 h, runtime-arch ≈ 2.75 h, sve-c ≈ 1.5 h.

Capacity (13:38-13:41Z): surge-program-a YES, idle (S1 started); sve-byte YES after F2/F3, about 1.5 h
(then S3.1-3.2, S5); sve-v YES after spine change 2, about 3-4 h (then S1.2, S2.3-2.5); sve-c no answer,
STOPPED per Doug, so S4 waits for boss; runtime-arch YES (S3.3-3.6 once S1 lands). Later stages start
when their owners free up (boss 13:41Z).
