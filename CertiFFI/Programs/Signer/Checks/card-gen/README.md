# CertiFFI/Programs/Signer/Checks/card-gen: generic card generator (kit lane G, Doug D1999)

Generates a straight-line card's per-word Lean files from a spec. Every file is statements plus
proofs that Lean checks, so a tool bug can only break the build, never soundness.

    python3 -I CertiFFI/Programs/Signer/Checks/card-gen/cardgen.py SPEC OUTDIR [--synthetic]
    # writes OUTDIR/<Name>.lean and OUTDIR/<Name>/{Defs,Steps,Body,FrameSteps,Frame}.lean
    # OUTDIR is normally <phasec>/CertiFFI/Programs/Signer/Function/Card

## Spec (python module)
- `name`: Lean name under `CertiFFI.Programs.Signer.Function.Card`.
- `words`: the 32-bit instruction words.
- `effects`: one declared effect per word: `('orr'|'orn'|'and'|'bic'|'sub', d, n, m)`,
  `('addasr', d, n, m, sh)`, `('lsr', d, n, sh)`, `('ldp', t, t2, lo, hi)`, `('ret',)`.
- `limbs`: `name -> (base register, byte offset)` for every loaded value.
- `tracked`: the registers of `Rs` (must cover every register an effect touches; include 30).
- `elf`, `elf_sha256`, `symbol`: the pinned image. Without them the CLI refuses unless you pass
  `--synthetic`, which marks the files SYNTHETIC (not citable).

## What is checked before anything is emitted (nothing in the spec is trusted)
- Each word is decoded by the tool and must equal the declared effect. For an LDP the decoded
  base register and offset must equal `limbs[lo]`, with `limbs[hi]` at offset + 8.
- The words must equal the pinned ELF's bytes at `symbol`: sha256, a unique `.symtab` entry, and
  the PT_LOAD file offset. The header of every emitted file records the generator version and the
  image (sha, symbol, vaddr, offset, size).
- Shapes the kit lemmas do not cover are refused: zr/sp operands, sp-based LDP, Rt = 31,
  Rt = Rt2, shifts other than the kit's (needs lane L1), and any word outside the table.
- Straight-line only: exactly one `ret`, at the end.

## Kit lemmas used (IsaWitness SvebCardKit, SvebUserFrame; IsaWitness >= f8af41eed)
`regForm_gprR`/`regForm_userR` (ALU), `ldp_gpr`/`ldp_userR`, `ret_gpr_K`/`ret_user_K`.
Frame files use `UserKept` (`SP_EL0`, EL, NZCV, vlow). New frame twins wait for Doug's
CardFrame decision.

## Templates
`templates/*.lean.in` are the card-independent parts (variables, helpers, Ready/Inv shapes), with
`{CARD}`, `{DOC}`, `{WS}`, `{N}`, `{P}`... placeholders. No landed card file is read when generating.
Not generated yet: join material (`flow`, `XView`, `BodyXV`), Words/Hav/Rebuild.

## Tests (GB10)
- `regress.py V1_ELF`: 14 negatives must be refused (flipped word, wrong sha, wrong LDP base or
  offset, wrong effect, Rt = 31, sp base, zr operand, unsupported shift or word, missing image,
  ret not last); the two golden specs must be accepted.
- `check_golden.py <repo> V1_ELF` compares the step proofs modulo whitespace and doc comments.
- `scratch_build.sh <repo> <work> <deps> V1_ELF LEGACY_REF LEGACY_CARD_DIR`: regenerates lessThanBit (Defs blocks, Body,
  FrameSteps, Frame exact text), builds it in a scratch tree and the landed files separately, and
  diffs `#check` (pp.explicit) and `#print axioms` of every generated lemma. Use ref lane2-frame
  for the frame files.
- `synth_build.sh <repo> <work> <deps>`: generates `golden/synth_spec.py` with the CLI and builds
  it end to end, printing the axioms of every lemma.
Builds run under `systemd-run --slice=fleet.slice -p MemoryMax=12G`, `LEAN_NUM_THREADS=4`, with
cwd in the work dir (wsbudget).

## Lock coverage

All owner checks, templates and golden specs are covered by the source lock.
The active signer generator uses the owner templates via sites.py. The standalone
card CLI and synthetic build use the historical generic card layout for tests.
The generated source comments retain their original generator identifiers for
the marker checks. The active driver path is recorded in Inputs/regen.tsv.
