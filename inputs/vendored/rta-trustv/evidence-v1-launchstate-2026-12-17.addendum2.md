# Addendum 2 to evidence-v1-launchstate-2026-12-17.md: launch mask/ignored without gdb (D2132) (runtime-arch)
This closes addendum 1's gdb-parent caveat. Same launch path as m14 (non-interactive ssh shell, cwd /, env -i, stdin /dev/null, as doug), but the exec'd program is /usr/bin/grep reading its own /proc/self/status. The blocked mask and SIG_IGN dispositions are inherited across execve (handlers reset to SIG_DFL, ignored stays ignored; fs/exec.c flush_signal_handlers), so grep sees exactly what the signer inherits. 3 runs, identical:
    SigPnd:	0000000000000000
    SigBlk:	0000000000000000
    SigIgn:	0000000000000000
    CapEff:	0000000000000000
    NoNewPrivs:	0
    Seccomp:	0
    Seccomp_filters:	0
So at the v1 launch: inheritedMask = 0, inheritedIgnored = 0, filters = [] (Seccomp_filters 0), NNP 0, no caps. This agrees with the gdb starti values in addendum 1.
