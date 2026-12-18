#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""R3 evidence check for premise D-TLBMAINT (boss D2448 R3 P7). The row is a kernel-source argument (no host
measurement can show TLB soundness); this check pins the argument's INPUTS so they cannot drift:
 (1) Source identity: the source package (.dsc) and the five cited files are hashed (external.txt), and the
     tree's debian.nvidia/changelog names linux-nvidia (7.0.0-1019.19), the row's [src 7.0.0-1019.19~24.04.2].
 (2) Anchors: each file:line the row cites still says what the argument uses: flush_tlb_mm (306) issues
     __tlbi(aside1is, asid) then __tlbi_sync_s1ish; flush_tlb_page (364) and __flush_tlb_range (516) end with
     __tlbi_sync_s1ish, which is dsb(ish) (181-200); rmap.c 2177-2180 (in try_to_unmap_one) and 2572-2585 (in
     try_to_migrate_one) clear the PTE and either defer (set_tlb_ubc_flush_pending) or flush (flush_tlb_range /
     ptep_clear_flush); migrate.c 1985 try_to_unmap_flush() comes before migrate_folios_move in its function;
     vmscan.c 1540-1541 and 1609-1610 flush before free_unref_folios; context.c 104-131 is flush_context marking
     tlb_flush_pending, and 255-256 run local_flush_tlb_all when it is set.
 (1b) The running kernel is that upload: tools/evidence/kernel/running-kernel-2026-12-18.txt records GB10's
     /proc/version_signature 'Ubuntu 7.0.0-1019.19~24.04.2-nvidia ...' (the ABI osrelease is shared by uploads).
 (3) The signer's mappings do not change after the seal: @facts:Signer.filterAllow is a SUBSET of the
     mapping-neutral set {epoll_pwait 22, write 64, exit_group 94, futex 98} (an allowlist, so brk, shmat,
     remap_file_pages, pkey_mprotect, io_uring and any new number fail); and in all 10 strace runs there is no mmap, munmap, mremap
     or madvise at all, and the only mprotect is before the seal, to PROT_READ (glibc RELRO).
 (6) Per core type (boss D2469): cputype.h:97-98 X925 = 0xD85, A725 = 0xD87; Kconfig:1179-1182 ERRATUM_4118414 selects
     ARM64_WORKAROUND_REPEAT_TLBI; cpu_errata.c:342-371 (inside arm64_repeat_tlbi_list, 312) lists MIDR_CORTEX_X925 and not
     MIDR_CORTEX_A725; tlbflush.h:176-185 __repeat_tlbi_sync tests alternative_has_cap_unlikely(..._REPEAT_TLBI) and
     repeats TLBI + dsb(ish); cpufeature.c:3548 sets the system_cpucaps bit; the running kernel's config has
     ERRATUM_4118414 and WORKAROUND_REPEAT_TLBI (kernel/running-config-2026-12-18.txt); the root boot log of the current boot says
     'Broken broadcast TLBI completio'.
NOT re-checked: the argument itself (that these code facts make the TLB-off abstraction sound), the Arm ARM TLB
and broadcast-TLBI semantics, and kernel paths the row does not cite; scope (5), TTBR1, is the row's.
usage: python3 -I tools/evidence/check/D-TLBMAINT.py [REPO_ROOT]"""
import os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from _common import Check, facts, external_file, strace_runs, strace_shape

c = Check("D-TLBMAINT")
fx = facts(c)
_, _, dsc = external_file(c, "dsc")
if b"7.0.0-1019.19~24.04.2" not in dsc: c.fail("the .dsc is not 7.0.0-1019.19~24.04.2")
_, _, chl = external_file(c, "changelog")
if not chl.decode("utf-8", "replace").startswith("linux-nvidia (7.0.0-1019.19)"): c.fail("changelog head %r" % chl[:60])
# reviewer-2 LOW-2 on 9dd5c1b1: the argued source is the RUNNING kernel's upload. The ABI osrelease
# (7.0.0-1019-nvidia) is shared by uploads; /proc/version_signature names the exact one.
kr = open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "kernel", "running-kernel-2026-12-18.txt"), encoding="utf-8").read()
vsig = [l.split("\t", 1)[1] for l in kr.splitlines() if l.startswith("version_signature\t")]
if len(vsig) != 1 or not vsig[0].startswith("Ubuntu 7.0.0-1019.19~24.04.2-nvidia "): c.fail("running kernel version_signature %r is not upload 7.0.0-1019.19~24.04.2" % vsig)
c.result("runningKernel", vsig[0])
src = {k: external_file(c, k)[2].decode("utf-8", "replace").splitlines() for k in ("tlbflush", "rmap", "migrate", "vmscan", "context")}


def lines(k, a, b):
    return "\n".join(src[k][a - 1:b])


def body(k, a):
    """The function starting at line a, through its closing '}' at column 0."""
    out = []
    for l in src[k][a - 1:]:
        out.append(l)
        if l.startswith("}"): break
    return "\n".join(out)


def encl(k, a):
    """Name of the function enclosing line a (the nearest column-0 definition above it)."""
    for l in reversed(src[k][:a - 1]):
        m = re.match(r"^(?:static\s+)?(?:inline\s+)?[\w\s\*]+?\b(\w+)\(", l)
        if m and not l.startswith((" ", "\t", "#", "}")) and not l.rstrip().endswith(";"): return m.group(1)
    return None


def need(cond, what):
    if not cond: c.fail("anchor: " + what)


need("dsb(ish);" in lines("tlbflush", 181, 200) and "__tlbi_sync_s1ish(void)" in lines("tlbflush", 181, 200), "tlbflush.h:181-200 dsb(ish) / __tlbi_sync_s1ish")
need(src["tlbflush"][305].startswith("static inline void flush_tlb_mm(") and
     re.search(r"__tlbi\(aside1is, asid\);[\s\S]*__tlbi_sync_s1ish\(\);", body("tlbflush", 306)), "tlbflush.h:306 flush_tlb_mm: TLBI ASIDE1IS then sync")
for ln, fn in ((364, "flush_tlb_page"), (516, "__flush_tlb_range")):
    need(src["tlbflush"][ln - 1].startswith("static inline void %s(" % fn) and
         re.search(r"__tlbi_sync_s1ish\(\);\s*\n}", body("tlbflush", ln)), "tlbflush.h:%d %s ends with __tlbi_sync_s1ish" % (ln, fn))
need("set_tlb_ubc_flush_pending" in lines("rmap", 2177, 2180) and "flush_tlb_range" in lines("rmap", 2177, 2180)
     and encl("rmap", 2177) == "try_to_unmap_one", "rmap.c:2177-2180 in try_to_unmap_one (got %r)" % encl("rmap", 2177))
need("set_tlb_ubc_flush_pending" in lines("rmap", 2572, 2585) and "ptep_clear_flush" in lines("rmap", 2572, 2585)
     and encl("rmap", 2572) == "try_to_migrate_one", "rmap.c:2572-2585 in try_to_migrate_one (got %r)" % encl("rmap", 2572))
mf = encl("migrate", 1985)
need(src["migrate"][1984].strip() == "try_to_unmap_flush();" and "migrate_folios_move(" in "\n".join(src["migrate"][1985:]).split("\n}\n")[0],
     "migrate.c:1985 try_to_unmap_flush() before migrate_folios_move in %s" % mf)
for a in (1540, 1609):
    need(lines("vmscan", a, a + 1).split() == ["try_to_unmap_flush();", "free_unref_folios(&free_folios);"], "vmscan.c:%d-%d flush then free" % (a, a + 1))
need(src["context"][103].startswith("static void flush_context(void)") and "tlb_flush_pending" in body("context", 104), "context.c:104 flush_context sets tlb_flush_pending")
need("tlb_flush_pending" in lines("context", 255, 256) and "local_flush_tlb_all();" in lines("context", 255, 256), "context.c:255-256 local_flush_tlb_all on pending")
c.result("anchors", "11 anchors in tlbflush.h, rmap.c, migrate.c (%s), vmscan.c, context.c" % mf)

# reviewer-2 LOW-1 on 9dd5c1b1: an ALLOWLIST, not a ban list: every post-seal syscall must be mapping-neutral.
# epoll_pwait 22, write 64, exit_group 94, futex 98 create, remove or change no VMA and no PTE permission (exit_group
# tears the whole mm down after the run). Adding any other number needs an argument here first.
MAPNEUTRAL = {22: "epoll_pwait", 64: "write", 94: "exit_group", 98: "futex"}
allow = {int(x) for x in fx.raw("filterAllow").split(",")}
if not allow <= set(MAPNEUTRAL): c.fail("filterAllow has %r, not in the mapping-neutral set %r" % (sorted(allow - set(MAPNEUTRAL)), sorted(MAPNEUTRAL)))
runs = strace_runs(c)
for (p, ls), (pre, post) in zip(runs, strace_shape(c, runs)):
    bad = [l for l in ls if re.match(r"(mmap|munmap|mremap|madvise)\(", l)]
    mp = [l for l in pre if l.startswith("mprotect(")]
    if bad or any(l.startswith("mprotect(") for l in post) or any(not re.match(r"mprotect\(0x[0-9a-f]+, \d+, PROT_READ\) = 0$", l) for l in mp):
        c.fail("%s: mapping calls %r, pre-seal mprotect %r" % (p, bad[:3], mp))
c.result("mappingsFixed", "post-seal allowlist %s mapping-neutral; %d strace runs: no mmap/munmap/mremap/madvise, mprotect only pre-seal PROT_READ" % (sorted(allow), len(runs)))
# (6) per core type (boss D2469; reviewer-2 A2): the X925 TLBI-completion erratum workaround is built in, kernel-wide, detected.
x = {k: external_file(c, k)[2].decode("utf-8", "replace").splitlines() for k in ("cputype", "kconfig", "errata", "cpufeature", "rootboot")}
def xl(k, a, b): return "\n".join(x[k][a - 1:b])
need("ARM_CPU_PART_CORTEX_X925\t0xD85" in xl("cputype", 97, 97) and "ARM_CPU_PART_CORTEX_A725\t0xD87" in xl("cputype", 98, 98), "cputype.h:97-98 X925 0xD85 / A725 0xD87")
need(x["kconfig"][1178].strip() == "config ARM64_ERRATUM_4118414" and "select ARM64_WORKAROUND_REPEAT_TLBI" in xl("kconfig", 1179, 1182), "Kconfig:1179-1182 ERRATUM_4118414 selects REPEAT_TLBI")
need(x["errata"][311].startswith("static const struct arm64_cpu_capabilities arm64_repeat_tlbi_list[]") and x["errata"][341].strip() == "#ifdef CONFIG_ARM64_ERRATUM_4118414"
     and "MIDR_ALL_VERSIONS(MIDR_CORTEX_X925)," == x["errata"][358].strip() and "MIDR_CORTEX_A725" not in xl("errata", 312, 372), "cpu_errata.c:312/342-371 repeat-TLBI list has X925, not A725")
need("alternative_has_cap_unlikely(ARM64_WORKAROUND_REPEAT_TLBI)" in lines("tlbflush", 176, 185) and "__tlbi(op, ##arg);" in lines("tlbflush", 176, 185) and "dsb(ish);" in lines("tlbflush", 176, 185), "tlbflush.h:176-185 __repeat_tlbi_sync")
need("__set_bit(caps->capability, system_cpucaps);" in x["cpufeature"][3547], "cpufeature.c:3548 sets the system_cpucaps bit")
kc = open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "kernel", "running-config-2026-12-18.txt"), encoding="utf-8").read()
need([l.split("\t", 1)[1] for l in kc.splitlines() if l.startswith("version_signature\t")] == vsig, "running-config record is the same upload as running-kernel")
kcfg = [l for l in kc.splitlines() if l.startswith("config\t")]
need(any("CONFIG_ARM64_ERRATUM_4118414=y" in l for l in kcfg) and any("CONFIG_ARM64_WORKAROUND_REPEAT_TLBI=y" in l for l in kcfg), "running kernel config has ERRATUM_4118414 and WORKAROUND_REPEAT_TLBI")
need(any(l.endswith("CPU features: detected: Broken broadcast TLBI completion") for l in x["rootboot"]), "root boot log: Broken broadcast TLBI completion detected")
c.result("coreTypes", "X925 erratum 4193781 workaround (ERRATUM_4118414 -> REPEAT_TLBI) built in, kernel-wide, detected at boot; A725 unlisted")
c.ok("source pinned (7.0.0-1019.19~24.04.2), 11 anchors hold, per-core-type repeat-TLBI holds, mappings fixed after the seal")
