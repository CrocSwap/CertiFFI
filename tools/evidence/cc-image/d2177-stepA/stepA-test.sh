set -eu
P=~/fleet/sprint/pipeline-scratch; W=$P/phasec-pf; T=$P/stepA; rm -rf $T; mkdir -p $T/tool $T/t1 $T/t2 $T/t3
cp $P/pf/programfacts.py $P/pf/factsloc.py $W/tools/card-gen/cardgen.py $T/tool/
G=$W/tools/card-gen/golden
git -C $W show pipeline/program-facts:tools/card-gen/golden/signer_facts_spec.py > $T/v1_spec.py
cp $P/fdtest/named_v1.py $T/signer_named.py
# (1) no facts option: byte-identical to the committed v1 (program-facts branch)
cd $T/t1; python3 -I $T/tool/programfacts.py $T/v1_spec.py
for f in $(find CertiFFI -name '*.lean'); do git -C $W show pipeline/program-facts:$f | cmp -s - $f && echo "same $f" || echo "DIFF $f"; done | sort | uniq -c -w4
# (2) STEP A: v1 with facts
FX='facts_ns = "CertiFFI.Programs.Signer.Facts"
facts_module = "CertiFFI.Programs.Signer.Facts"
facts_path = "CertiFFI/Programs/Signer/Facts.lean"
facts_tsv = "tools/facts/signer.tsv"
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "signer_named.py")).read())'
{ cat $T/v1_spec.py; echo "$FX"; } > $T/v1f_spec.py
cd $T/t2; python3 -I $T/tool/programfacts.py $T/v1f_spec.py; echo "gen A exit $?"
wc -l CertiFFI/Programs/Signer/Facts.lean tools/facts/signer.tsv; grep -E "^def (entryOff|sealOff|sealCallOff|postSealRootOff|cardCallOff|lessThanBitOff|span|load3Memsz) " CertiFFI/Programs/Signer/Facts.lean
grep -nE "Facts\." CertiFFI/Programs/Signer/Function/Runtime/Defs/SignerFacts.lean | head -12
# (3) STEP B: v2 with facts, NO seal_off in the spec
{ grep -v '^seal_off' $G/signer_facts_v2_spec.py; echo "$FX"; } > $T/v2f_spec.py
cp $T/signer_named.py $T/t3/ 2>/dev/null; cd $T/t3; python3 -I $T/tool/programfacts.py $T/v2f_spec.py; echo "gen B exit $?"
grep -E "^def (entryOff|sealOff|sealCallOff|cardCallOff|lessThanBitOff|isCanonicalOff|span|v2PoolOff) " CertiFFI/Programs/Signer/Facts.lean
