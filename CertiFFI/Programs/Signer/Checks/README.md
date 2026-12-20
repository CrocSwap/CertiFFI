# Signer proof inputs

Run with Python 3.11 or later from the repository root. Use the two locally
built AArch64 ELF files with symbol tables and the original launch, waypoint and rseq
observations. Each input must match its own SHA-256 in [recipe.json](../Inputs/recipe.json).
All paths are explicit. No network service or previously generated file is used.

## Before building

Set the five environment variables below to absolute paths. Keep the tab-separated
input list outside the repository. Use the same list for admission and local builds.

~~~sh
export CF_REGEN_INPUTS="$HOME/inputs.local"
printf '%s\t%s\n' --elf-v1 "$V1" --elf "$V2" --launch "$LAUNCH" \
  --rseq "$RSEQ" --waypoint "$WAYPOINT" > "$CF_REGEN_INPUTS"
python3 -I tools/prebuild.py

~~~

The prebuild command installs and independently replays all outputs. It checks the locked sources and [output digests](../Inputs/regen.tsv).
It rejects tracked, unignored, linked, executable or stale outputs. An existing
file must match exactly. Resolve stale local files before retrying. The check
command and C-regen regenerate in a fresh temporary directory and compare every
installed file byte for byte. Neither command changes the approval pin.

## Isolated generator tests

~~~sh
python3 -I CertiFFI/Programs/Signer/Checks/generate.py \
  --elf "$V2" --elf-v1 "$V1" --launch "$LAUNCH" --rseq "$RSEQ" --waypoint "$WAYPOINT" --out "$STAGE"
~~~

Use a new or empty staging directory under an ignored build directory. The
generator publishes a complete tree only after checking its exact file list.
The integration driver installs the verified modules before Lake resolves
imports. Keep all generated files, observations, and compiled artifacts local.

The live image supplies both load representations, program facts, allocator
facts, launch code and filter. Historical proof sites and the older filter
require v1. The launch record supplies the load base, stack pointer and maps.
The closed T3N example uses a separate rseq observation and a synthetic program
path. It establishes satisfiability only. It cannot attest to a single observed
deployment.

The waypoint is the original text recording of the first post-seal comparison
entry. Its load base must agree with the launch record. The entry offset,
first instruction and entire recorded code run must agree with the ELF.
The recorded registers and six memory runs populate the waypoint model.
Page tables and bytes outside those runs are synthetic. Separate synthetic
instruction tests use operand fields and offsets within the same page layout.

Run the replay and mutation suite with the same five inputs and no output path.
Run the table reader after building the generated modules with the pinned Lean
toolchain. It compares evaluated Lean data with the verified file bytes.

~~~sh
python3 -I CertiFFI/Programs/Signer/Checks/test_generate.py \
  --elf "$V2" --elf-v1 "$V1" --launch "$LAUNCH" --rseq "$RSEQ" --waypoint "$WAYPOINT"
lake env python3 -I CertiFFI/Programs/Signer/Checks/check_elaborated.py \
  --elf "$V2" --elf-v1 "$V1"
~~~

## Historical reference locations

The 34 instruction locators use a function symbol and zero-based word index in the
pinned historical ELF. The generator reads that function, normalizes PC-relative
fields and counts matching earlier instructions. It locates the same occurrence in
the live build, where the word index may differ. The stale-constant check binds the
same recipes. Test both sets of positions with the two verified local files.

~~~sh
python3 -I CertiFFI/Programs/Signer/Checks/test_locators.py --elf-v1 "$V1" --elf "$V2"
~~~

## Walker listing certificates

Run the local tests with `python3 -I CertiFFI/Programs/Signer/Checks/test_walker_tables.py --elf "$V2"`.
The standard generator also emits the listings under `Function/Runtime/Listings`.
The table generator uses the verified ELF reader and rejects unrecognized or
ambiguous forms before emitting files. The format of a row is defined in
`CertiFFI/Card/Walk/Listing.lean`.

For each listing, `words` and `operands` give a static word and its typed
IsaWitness fields. Use `facts h` with a proof that the index is below
`count`. Its projections include the classifier and encoder equalities,
the static word checks and the branch destinations. Frame checks use the
indirect frame for RET and the TPIDR-specific premises of `Walk.mrs` for
system reads. `image` binds the joined slices to `ImageAt.text`.

`successors` gives signed word indices relative to the listing start.
A call has a target and a return link. A RET gives its source register.
`Routes` checks the finite comparator, allocator and both canonical paths
against the static edges and call links. `DirectFree` also checks the
per-step PC and word against the existing two-function numbering.
`MemmovePaths` supplies both loop directions, including the periodic
index, word and PC equations. The zero-length and equal-pointer exits
have their own paths. `MemcpyPaths` and `MemsetPaths` give the zero-length
exit and the loop for every positive count in the same form. Their
`postIndexed` rows are the byte post-index accesses, and `separate` shows
that no writeback register is also the transfer register. The generator
rejects such an overlap before emitting files. `StrlenPaths` has no length
guard, so it gives only the loop. Its tail is the three words after the
latch, addressed by `sidx_tail`, `word_tail` and `pc_tail`. `WcslenPaths`
covers the unrolled wide-character scan: `empty` is the exit before the
loop, and `Exit18`, `Exit11`, `Exit13` and `Exit16` are the four ways out,
named after the listing row that leaves. Each holds for every number of
complete passes, zero included (`every`), and a way out that does not
continue in one run of rows lists its rows in `final`. Static edges do not prove
branch conditions, the runtime value of LR, or the memory effects of an
iteration.
