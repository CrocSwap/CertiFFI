# D2177 STEP A: regenerate RflRegression.lean from the pre-STEP-A rev and compile it against a built
# tree. usage: rfl-check.sh OLD_REV LEAN_PATH   (run from the phasec tree root)
set -eu
D=tools/evidence/cc-image/d2177-stepA; T=$(mktemp -d)
git show "$1":CertiFFI/Programs/Signer/Function/Runtime/Defs/SignerFacts.lean > $T/old.lean
python3 -I $D/mkrfl.py $T/old.lean "$1" $T/RflRegression.lean
cmp $T/RflRegression.lean $D/RflRegression.lean && echo "RflRegression.lean: regenerates identically"
LEAN_PATH="$2" LEAN_NUM_THREADS=1 timeout 120 \
  ~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean -DwarningAsError=true $D/RflRegression.lean \
  && echo "RflRegression.lean: OK"
rm -rf $T
