#!/usr/bin/env bash
# Shared-store package check (pkg_links in reference-transaction.sh): builds a fake sealed store and
# consumer under .lake/probe/sc and prints the verdict for each case. Every case except "ok" must refuse.
set -u
# Deletion safety (boss 15:01Z): the scratch dir T is a fresh mktemp -d with a marker; every rm below is
# of T or a path inside it, and the final removal checks the marker.
L=$(git -C "$(dirname "$0")" rev-parse --show-toplevel) && [ -n "$L" ] && [ -f "$L/tools/reference-transaction.sh" ] || { echo "test-hook-store: cannot find the worktree; refusing"; exit 2; }
T=$(mktemp -d /tmp/test-hook-store.XXXXXX) && [ -n "$T" ] && [ -d "$T" ] || { echo "test-hook-store: mktemp failed"; exit 2; }
echo $$ > "$T/.test-hook-store-owned"; mkdir -p $T/common $T/w/.lake/packages
source <(sed -n "/^pkg_links()/,/^}/p" $L/tools/reference-transaction.sh)
P=$T/store/P; mkdir -p $P && cd $P && git init -q && echo s > src && git add src && git -c user.name=t -c user.email=t@t commit -qm s; rev=$(git rev-parse HEAD)
mkdir -p .lake/build/lib model/.lake/build; echo $rev > .lake/build/built-rev; echo tr > .lake/build/lib/A.trace; echo ol > .lake/build/lib/A.olean; echo m > model/.lake/build/M.olean
sha256sum .lake/build/lib/A.trace > $P.traces.sha256; find .lake model/.lake -type f | sort | xargs sha256sum > $P.all.sha256
chmod -R a-w .lake model/.lake; seal=$(date +%s.%N)
cp -a $P $T/Pbak   # pristine sealed store, for restore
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
# inside the store: a hard-linked file, an escaping inner link (each made under u+w, so ctime also moves;
# rule 5 names them), then a wrong HEAD; each restored before the next case
restore() { cd $T; chmod -R u+w $P; rm -rf $P; cp -a $T/Pbak $P; }
seal_now() { s=$(date +%s.%N); sed -i "2s/[^\t]*$/$s/" $T/reg.tsv; echo "$(sha256sum < $T/reg.tsv | cut -d" " -f1) $T/reg.tsv" > $T/common/phasec-pkgreg.sha256; }
restore; seal_now; run "restored store, resealed (ok)"
chmod u+w $P/.lake/build/lib; ln $P/.lake/build/lib/A.olean $P/.lake/build/lib/B.olean; chmod a-w $P/.lake/build/lib; seal_now; run "hard link inside the store (resealed)"
restore; chmod u+w $P/.lake/build/lib; ln -s /etc/hostname $P/.lake/build/lib/esc; chmod a-w $P/.lake/build/lib; seal_now; run "escaping inner link (resealed)"
restore; (cd $P && git -c user.name=t -c user.email=t@t commit -q --allow-empty -m move); seal_now; run "store HEAD moved off the registered rev"
restore; seal_now; echo "{" > $T/w/lake-manifest.json; run "checker crash (bad manifest)"; mf $rev; run "back to ok"
# a package with no model (e.g. OSWitness: no model/ in the checkout): the consumer links only .lake
restore; chmod -R u+w $P/model; rm -rf $P/model/.lake; chmod -R a-w $P/model; rm $C/model/.lake; rmdir $C/model; seal_now; run "store with no model/.lake, checkout without model/, links only .lake (ok)"
mkdir $C/model; run "same, but the checkout has a model/ (lake would build it locally, unsealed): refused"
restore; seal_now; ln -s $P/model/.lake $C/model/.lake; run "back to ok (both links)"
# burn-3 R2: a real self-built .lake with a hand stamp, only model/.lake linked to the store: refused
rm -rf $T/w3; mkdir -p $T/w3/.lake/packages/X/.lake/build $T/w3/.lake/packages/X/model; cp $T/w/lake-manifest.json $T/w3/
echo $rev > $T/w3/.lake/packages/X/.lake/build/built-rev; ln -s $(readlink -f $T/w/.lake/packages/X/model/.lake) $T/w3/.lake/packages/X/model/.lake
echo "real .lake + only model/.lake linked: [$(pkg_links $T/w3 $T/common)]"
# the store has model/.lake but the consumer links only .lake: refused
rm -rf $T/w4; mkdir -p $T/w4/.lake/packages/X/model; cp $T/w/lake-manifest.json $T/w4/
ln -s $(readlink -f $T/w/.lake/packages/X/.lake) $T/w4/.lake/packages/X/.lake
echo "checkout has model/, links only .lake: [$(pkg_links $T/w4 $T/common)]"
# a second sealed store P2 at another rev, registered: linking to it while the manifest names $rev refuses
P2=$T/store/P2; git clone -q $P $P2 && cd $P2 && echo s2 > src && git -c user.name=t -c user.email=t@t commit -qam s2; rev2=$(git rev-parse HEAD)
mkdir -p .lake/build model/.lake/build; echo $rev2 > .lake/build/built-rev; : > $P2.traces.sha256; : > $P2.all.sha256; chmod -R a-w .lake model/.lake; seal2=$(date +%s.%N)
printf "X\t$rev2\t$P2\t$(sha256sum < $P2.traces.sha256 | cut -d" " -f1)\t$(sha256sum < $P2.all.sha256 | cut -d" " -f1)\t$seal2\n" >> $T/reg.tsv
echo "$(sha256sum < $T/reg.tsv | cut -d" " -f1) $T/reg.tsv" > $T/common/phasec-pkgreg.sha256
rm $C/.lake $C/model/.lake; ln -s $P2/.lake $C/.lake; ln -s $P2/model/.lake $C/model/.lake; run "link to another rev's registered store"
mf $rev2; run "same links, manifest at rev2 (ok)"
chmod u+w $P2/.lake/build/built-rev; echo $rev > $P2/.lake/build/built-rev; chmod a-w $P2/.lake/build/built-rev; run "stale stamp in store"
# a package with its own .lake and a correct hand-written built-rev (self-attested): refused
mkdir -p $T/w2/.lake/packages/X/.lake/build; printf "{\"packages\":[{\"name\":\"X\",\"type\":\"git\",\"rev\":\"$rev\"}]}" > $T/w2/lake-manifest.json
echo $rev > $T/w2/.lake/packages/X/.lake/build/built-rev; echo "hand-stamped local package: [$(pkg_links $T/w2 $T/common)]"
cp $T/reg.tsv $T/reg2.tsv; echo "junk" >> $T/reg.tsv; run "registry edited"
cd "$L"; case $T in /tmp/test-hook-store.*) [ -f "$T/.test-hook-store-owned" ] && { chmod -R u+w "$T"; rm -rf -- "$T"; } ;; esac
