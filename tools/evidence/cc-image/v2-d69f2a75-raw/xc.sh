P=~/fleet/sprint/pipeline-scratch
A=$P/phasec-pf/tools/evidence/cc-image/stalepin-v2-raw/pinmap.txt; B=$P/out-d69f/pinmap.txt
join <(awk '/^0x/{print $1, $3}' $A | sort) <(awk '/^0x/{print $1, $3, $4, $5}' $B | sort) | while read o n1 n2 tag rest; do
  if [ "$n1" = "??" ] || [ "$n2" = "??" ]; then echo "$o unmapped"; continue; fi
  d=$(( n2 - n1 )); printf "%+d\n" $d; done | sort | uniq -c
echo "== non +0x40/0 rows"
join <(awk '/^0x/{print $1, $3}' $A | sort) <(awk '/^0x/{print $1, $3, $4, $5, $6}' $B | sort) | while read o n1 n2 t1 t2 lab; do
  [ "$n1" = "??" ] && continue; d=$(( n2 - n1 )); [ $d -ne 64 ] && [ $d -ne 0 ] && printf "%s  be61 %s  d69f %s  %+#x  %s %s %s\n" $o $n1 $n2 $d "$t1" "$t2" "$lab"; done
echo "== D-DATASLOT relocs"
for e in ~/fleet/rw/rta-trustv/d2139-v2-nomap-2026-12-17/signer-v2.elf ~/fleet/rw/rta-trustv/d2170-v2-nomap-epollnull-2026-12-17/signer-v2.elf ~/fleet/sprint/rta-libuv/signer-1657-p2.elf; do
  s=$(nm $e | awk '$3=="lp_secp256k1_Secp256k1_Words_scalarModulus"{print $1}')
  v=$(nm $e | awk '$3=="lp_secp256k1_Secp256k1_Words_scalarModulus___closed__0_value"{print $1}')
  echo "$(basename $(dirname $e)) slot=$s closed0_value=$v reloc: $(readelf -rW $e | grep -iE "^0*${s#00000000}\s" | awk '{print $3, $NF}')"
done
