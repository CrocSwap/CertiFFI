set -u
P=~/fleet/sprint/pipeline-scratch; W=$P/phasec-pf; T=$P/fdtest; rm -rf $T; mkdir -p $T; cp $P/pf/*.py $T/
cd $W
FILES="tools/premises.tsv $(git grep -lE '0x(1a5240|12e91c|12e140)' master -- 'CertiFFI/*.lean' | sed 's/^master://' | tr '\n' ' ')"
for f in $FILES; do mkdir -p $T/src/$(dirname $f); git show master:$f > $T/src/$f 2>/dev/null || cp $f $T/src/$f; done
cd $T/src
python3 -I $T/factsderive.py ~/fleet/sprint/rta-libuv/signer-1657-p2.elf 07fea54d0a1d74009ad284990221ff3095157781a0a836fbd4c360f24d9bbadf $T/named_v1.py --exclude 0x4022 $FILES 2>&1 | tail -15
cat > $T/res.py <<'PY'
import sys; sys.path.insert(0, sys.argv[1]); from factsloc import Img, resolve, Refuse
ns = {}; exec(open(sys.argv[2]).read(), ns)
old, new = Img(sys.argv[3]), Img(sys.argv[4])
ok = bad = 0
for n, loc in ns["named"]:
    a = resolve(old, loc)
    try:
        b = resolve(new, loc); ok += 1; print(f"{n:44} {a:#9x} -> {b:#11x}  {b - a:+#x}")
    except Refuse as e:
        bad += 1; print(f"{n:44} {a:#9x} -> REFUSE {e}")
print(f"# resolved {ok}, refused {bad}")
PY
python3 -I $T/res.py $T $T/named_v1.py ~/fleet/sprint/rta-libuv/signer-1657-p2.elf ~/fleet/rw/rta-trustv/d2170-v2-nomap-epollnull-2026-12-17/signer-v2.elf > $T/res.txt
tail -1 $T/res.txt; grep -c REFUSE $T/res.txt; grep REFUSE $T/res.txt | head; awk '{print $NF}' $T/res.txt | sort | uniq -c | sort -rn | head -12
