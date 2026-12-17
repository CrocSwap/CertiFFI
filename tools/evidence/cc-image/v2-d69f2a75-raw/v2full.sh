# usage: bash v2full.sh ELF SHA ROOT SEALOFF TAG
set -u
E=$1; S=$2; ROOT=$3; SEAL=$4; TAG=$5
P=~/fleet/sprint/pipeline-scratch; W=$P/phasec-pf; O=$P/out-$TAG
rm -rf $O; mkdir -p $O; cd $W
echo "sha: $(sha256sum $E | cut -c1-64)"
objdump -d --no-show-raw-insn --start-address=$((ROOT-8)) --stop-address=$((SEAL+4)) $E | grep -E '^ +[0-9a-f]+:' 
nm $E | grep -E ' (lp_secp256k1_Secp256k1_Words_lessThanBit|v1_seal|_start)$'
readelf -hW $E | grep Entry
CR="timeout 170 nice -n 19 python3 -I tools/card-gen/callreach.py $E $S 94,64,98,22"
$CR --from $ROOT --forbid mmap,munmap,mprotect,madvise > $O/a.txt 2>&1
$CR main --forbid lean_task_spawn_core,lean_task_pure,lean_task_map_core,lean_task_bind_core,lean_io_as_task,lean_io_map_task,lean_io_bind_task,lean_io_promise_new,_ZN4lean16lean_promise_newEv,lean_init_task_manager,lean_init_task_manager_using,_ZN4lean19scoped_task_managerC1Ej,_ZN4lean19scoped_task_managerC2Ej > $O/b.txt 2>&1
$CR --from $ROOT --forbid epoll_pwait,epoll_ctl,epoll_create1,uv__io_poll,uv_run,uv_loop_configure > $O/e.txt 2>&1
$CR --from $ROOT --forbid lean_get_set_stderr,lean_get_set_stdout,lean_set_panic_messages > $O/f.txt 2>&1
for k in a b e f; do echo "== run $k"; grep -E '^(reachable functions|svc sites|forbidden|RESULT)' $O/$k.txt | sed -E 's/ \(one chain: .*\);/ (chain);/'; done
echo "== ALLOWED"; awk '/^ALLOWED/{p=1;next} /^UNKNOWN/{p=0} p' $O/a.txt | grep -oE 'in [^:]+: nr [0-9]+' | sort | uniq -c
echo "== residue cut"; python3 -I $P/residue_cut.py $O/a.txt strerror_r __libc_assert_fail
echo "== (T)"; python3 -I $P/tcheck.py $O/a.txt
echo "== epoll callers"; objdump -d --no-show-raw-insn $E | awk '/^[0-9a-f]+ <.*>:$/{fn=$2} /\sbl?\s.*<(epoll_pwait|uv__io_poll|uv_run|uv_loop_configure)>/{print fn, $1, $NF}'
echo "== %m formats"; strings -a -t x $E | grep -E '%[-+ #0-9.]*m' 
echo "== regen"
R=$P/regen-$TAG; rm -rf $R; mkdir -p $R/CertiFFI/Programs/Signer/Function/Runtime/Proofs; cd $R
sed -e "s#~/fleet/sprint/rta-libuv/signer-1657-p2.elf#$E#" -e "s#07fea54d0a1d74009ad284990221ff3095157781a0a836fbd4c360f24d9bbadf#$S#" \
    -e "s#seal_off = 0x12e91c#seal_off = $SEAL#" -e "s#^\# programfacts.py spec: the signer image 07fea54d#\# programfacts.py spec: v2 image ${S:0:8} (stale-pin regen)#" \
    $W/tools/card-gen/golden/signer_facts_spec.py > v2_spec.py
timeout 170 nice -n 19 python3 -I $W/tools/card-gen/programfacts.py v2_spec.py; echo "gen exit $?"
grep -nE 'loads|^  \(\(0x|entryOff|card :=|sealOff|span' CertiFFI/Programs/Signer/Function/Runtime/Defs/SignerFacts.lean | head -20
cd $W; bash $P/pm.sh.$TAG > $O/pinmap.txt; tail -1 $O/pinmap.txt
grep -E '12e8fc|12e900|12e918|12e91c|1a5240|46cae8|1b8f14|1b8e9c|310cc8|1b8e38|1b8f1c|491240' $O/pinmap.txt | cut -c1-120
