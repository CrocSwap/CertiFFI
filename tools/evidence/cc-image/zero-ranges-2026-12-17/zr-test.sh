set -eu
P=~/fleet/sprint/pipeline-scratch; W=$P/phasec-pf; T=$P/zrtest
ssh_dummy=1
rm -rf $T; mkdir -p $T/old $T/new; cp $P/pf-new.py $T/programfacts.py; cp $W/tools/card-gen/cardgen.py $T/
# (1) old spec, no option: byte-identical to the committed generated files
cd $T/old; sed "s#^seal_off#seal_off#" $W/tools/card-gen/golden/signer_facts_spec.py > spec.py
timeout 170 nice -n 19 python3 -I $T/programfacts.py spec.py
for f in $(cd $T/old && find CertiFFI -name '*.lean'); do cmp -s $f $W/$f && echo "same $f" || echo "DIFF $f"; done
# (2) v2 d69f with zero_ranges
cd $T/new; cp $P/regen-d69f/v2_spec.py spec.py
printf 'zero_ranges = [("v2Pool", "v2_pool"), ("v2PoolNext", "v2_pool_next")]\n' >> spec.py
mkdir -p CertiFFI/Programs/Signer/Function/Runtime/Proofs
timeout 170 nice -n 19 python3 -I $T/programfacts.py spec.py; echo "gen exit $?"
D=CertiFFI/Programs/Signer/Function/Runtime
grep -nA1 'v2_pool' $D/Defs/SignerFacts.lean; grep -nA4 'v2_pool' $D/Proofs/SignerFacts.lean
# (3) compile the emitted lemma over the real d69f header loads (chunk data replaced by [])
cat > $T/ZrTest.lean <<'LEAN'
abbrev SegOf (α : Type) := Nat × Nat × Nat × α  -- = CertiFFI.Generic.Abi.SegOf (ImageStored.lean:24)
def loads : List (SegOf (List (List Nat)) × Nat) := [
  ((0x0, 0x11e09c, 0x11e09c, []), 4), ((0x12e0c0, 0x303990, 0x303990, []), 5),
  ((0x441a50, 0x1b130, 0x1b5b0, []), 6), ((0x46cb80, 0x8b14, 0x1406e6d8, []), 6)]
def v2Pool : Nat × Nat := (0x4a0000, 0x14000000)
def bad : Nat × Nat := (0x46cb80, 0x10)
LEAN
sed -n '/theorem v2Pool_inZeroTail/,/decide +kernel/p' $D/Proofs/SignerFacts.lean >> $T/ZrTest.lean
cat >> $T/ZrTest.lean <<'LEAN'
-- negative control: a range in seg3's FILE part must not decide
example : ¬ (∃ s ∈ loads, s.1.1 + s.1.2.1 ≤ bad.1 ∧
    bad.1 + bad.2 ≤ s.1.1 + s.1.2.2.1 ∧ s.2 / 2 % 2 = 1) := by decide +kernel
#print axioms v2Pool_inZeroTail
LEAN
cd $T; \
  systemd-run --user --scope --quiet --slice=fleet.slice -p MemoryMax=12G nice -n 19 /usr/bin/time -f "%e wall %M KiB" timeout 60s \
  ~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean -DwarningAsError=true ZrTest.lean 2>&1 | tail -8
