#!/bin/sh
# D2468 PAuth-ENABLED evidence on GB10 (unprivileged). Usage: sh pacev.sh
echo "# PAuth enabled evidence, $(date -u +%FT%TZ), kernel $(uname -r), boot_id $(cat /proc/sys/kernel/random/boot_id)"
echo "## /proc/cpuinfo Features (paca/pacg) per CPU"
awk '/^processor/{p=$3} /^Features/{a=($0~/ paca( |$)/)?"paca":"-"; g=($0~/ pacg( |$)/)?"pacg":"-"; print p, a, g}' /proc/cpuinfo | sort -n | awk '{c[$2" "$3]++} END{for(k in c) print c[k]" CPUs: "k}'
echo "## kernel config"
grep -E "^CONFIG_ARM64_PTR_AUTH(_KERNEL)?=|^CONFIG_ARM64_BTI(_KERNEL)?=" /boot/config-$(uname -r) 2>/dev/null || echo "(no /boot/config)"
echo "## prctl(PR_PAC_GET_ENABLED_KEYS) in a fresh process (bit0 APIA, bit1 APIB, bit2 APDA, bit3 APDB)"
python3 -I -c '
import ctypes; l=ctypes.CDLL(None, use_errno=True)
r=l.prctl(61,0,0,0,0); print("enabled_keys =", r, "errno", ctypes.get_errno(), "-> APIA", bool(r&1), "APIB", bool(r&2), "APDA", bool(r&4), "APDB", bool(r&8))'
echo "## HWCAP from auxv (AT_HWCAP bit 30 PACA, bit 31 PACG)"
python3 -I -c '
import struct; d=open("/proc/self/auxv","rb").read()
for i in range(0,len(d),16):
  t,v=struct.unpack("<QQ",d[i:i+16])
  if t==16: print("AT_HWCAP=%#x PACA=%d PACG=%d" % (v,(v>>30)&1,(v>>31)&1))'
