#!/usr/bin/env bash
# Shared-store package check (pkg_links in reference-transaction.sh): builds a fake sealed store and
# consumer under .lake/probe/sc and prints the verdict for each case. Every case except "ok" must refuse.
set -u
L=$(git -C "$(dirname "$0")" rev-parse --show-toplevel); T=$L/.lake/probe/sc; chmod -R u+w $T 2>/dev/null; rm -rf $T; mkdir -p $T/common $T/w/.lake/packages
source <(sed -n "/^pkg_links()/,/^}/p" $L/tools/reference-transaction.sh)
P=$T/store/P; mkdir -p $P && cd $P && git init -q && echo s > src && git add src && git -c user.name=t -c user.email=t@t commit -qm s; rev=$(git rev-parse HEAD)
mkdir -p .lake/build/lib model/.lake/build; echo $rev > .lake/build/built-rev; echo tr > .lake/build/lib/A.trace; echo ol > .lake/build/lib/A.olean; echo m > model/.lake/build/M.olean
sha256sum .lake/build/lib/A.trace > $P.traces.sha256; find .lake model/.lake -type f | sort | xargs sha256sum > $P.all.sha256
chmod -R a-w .lake model/.lake; seal=$(date +%s.%N)
printf "name\trev\tpath\ttraces\tall\tseal\nX\t$rev\t$P\t$(sha256sum < $P.traces.sha256 | cut -d" " -f1)\t$(sha256sum < $P.all.sha256 | cut -d" " -f1)\t$seal\n" > $T/reg.tsv
echo "$(sha256sum < $T/reg.tsv | cut -d" " -f1) $T/reg.tsv" > $T/common/phasec-pkgreg.sha256
C=$T/w/.lake/packages/X; mkdir -p $C/model; ln -s $P/.lake $C/.lake; ln -s $P/model/.lake $C/model/.lake
mf() { printf "{\"packages\":[{\"name\":\"X\",\"type\":\"git\",\"rev\":\"$1\"}]}" > $T/w/lake-manifest.json; }
run() { echo "$1: [$(pkg_links $T/w $T/common)]"; }
mf $rev; run "ok"
mf 0000000000000000000000000000000000000000; run "wrong rev"; mf $rev
rm $C/.lake; mkdir -p $T/elsewhere/.lake; ln -s $T/elsewhere/.lake $C/.lake; run "wrong target"; rm $C/.lake; ln -s $P/.lake $C/.lake
ln -s $P/.lake $C/other; run "link at another path"; rm $C/other
mv $T/common/phasec-pkgreg.sha256 $T/pin.bak; run "no registry pin"; mv $T/pin.bak $T/common/phasec-pkgreg.sha256
chmod u+w $P/.lake/build/lib/A.olean; run "writable file"; chmod a-w $P/.lake/build/lib/A.olean
sleep 0.05; chmod u+w $P/.lake/build/lib/A.olean; echo evil >> $P/.lake/build/lib/A.olean; chmod a-w $P/.lake/build/lib/A.olean; run "olean edited in place (trace intact)"
chmod u+w $P/.lake/build/lib/A.trace; echo x >> $P/.lake/build/lib/A.trace; chmod a-w $P/.lake/build/lib/A.trace; run "tampered trace"
cp $T/reg.tsv $T/reg2.tsv; echo "junk" >> $T/reg.tsv; run "registry edited"
cd $L; chmod -R u+w $T; rm -rf $T
