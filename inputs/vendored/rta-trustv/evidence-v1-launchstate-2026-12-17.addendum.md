# Addendum to evidence-v1-launchstate-2026-12-17.md: state at the first instruction (runtime-arch)
gdb starti (exec0.gdb, sha256 05de1bf98c0d8fca) on relink-1.elf (07fea54d), env -i, stdin /dev/null, cwd /. /proc/PID/status at the first user instruction, 2 runs identical:
    Threads:	1
    SigPnd:	0000000000000000
    ShdPnd:	0000000000000000
    SigBlk:	0000000000000000
    SigIgn:	0000000000000000
    SigCgt:	0000000000000000
    CapPrm:	0000000000000000
    CapEff:	0000000000000000
    NoNewPrivs:	0
    Seccomp:	0
    dumpable-readable=True
Reading: filters = [] (Seccomp 0), NNP 0, inherited mask empty (SigBlk 0), nothing ignored (SigIgn 0), no capabilities, 1 thread, no pending signal.
CAVEAT: under gdb the exec parent is gdb, so SigBlk/SigIgn are the values gdb passes to the inferior. In the m14 launch the parent is env -i from a non-interactive ssh shell. Seccomp, NNP and caps do not depend on this (none set by either parent). The signal fields are the launcher's choice, which is why they are deployment data (LaunchConfig.inheritedMask/Ignored).
