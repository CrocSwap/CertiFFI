# v1 launch state: deployment facts + exec law (Doug D2129) (runtime-arch, 2026-12-17)

## Exec law (LaunchK spine): mlockedAll = false after every execve
linux-nvidia ae07646a606b3f18707246b0762464452cb40cbe, read-only from git.launchpad.net:
- kernel/fork.c (sha256 0e3b93f4dedf0acf) :1108-1117, mm_init:
    	mm_flags_clear_all(mm);
    	if (current->mm) {
    		unsigned long flags = __mm_flags_get_word(current->mm);
    
    		__mm_flags_overwrite_word(mm, mmf_init_legacy_flags(flags));
    		mm->def_flags = current->mm->def_flags & VM_INIT_DEF_MASK;
    	} else {
    		__mm_flags_overwrite_word(mm, default_dump_filter);
    		mm->def_flags = 0;
    	}
- include/linux/mm.h (sha256 92c812f7d025c2ed) :572: #define VM_INIT_DEF_MASK	VM_NOHUGEPAGE
  So the new mm of an exec inherits only VM_NOHUGEPAGE; VM_LOCKED (MCL_FUTURE) never survives; no VMA of the new image is locked.

## Deployment fact 1: dumpable = true (SUID_DUMP_USER) at the v1 launch
- fs/exec.c (sha256 af1d3a7298fae9c0) :1205-1215, begin_new_exec:
    	/*
    	 * Figure out dumpability. Note that this checking only of current
    	 * is wrong, but userspace depends on it. This should be testing
    	 * bprm->secureexec instead.
    	 */
    	if (bprm->interp_flags & BINPRM_FLAGS_ENFORCE_NONDUMP ||
    	    !(uid_eq(current_euid(), current_uid()) &&
    	      gid_eq(current_egid(), current_gid())))
    		set_dumpable(current->mm, suid_dumpable);
    	else
    		set_dumpable(current->mm, SUID_DUMP_USER);
- Signer file modes: -rwxr-xr-x doug:doug /home/doug/fleet/sprint/rta-repin/relink-1.elf; -rwxrwxr-x doug:doug /home/doug/fleet/sprint/rta-libuv/signer-1657-p2.elf. No setuid/setgid bit. getcap: [] (empty = no file capabilities).
- Launch (m14): env -i, argv = path, stdin /dev/null, cwd /, as doug. So euid = uid, egid = gid, BINPRM_FLAGS_ENFORCE_NONDUMP unset (the file is readable), and the else branch gives SUID_DUMP_USER.
- Trace corroboration: rta-repin/val/r-1.st line 37, prctl(PR_SET_DUMPABLE, SUID_DUMP_DISABLE), executed by the program after launch, 10/10.
- A NOT universal law (setuid/setgid/ENFORCE_NONDUMP give otherwise), so this is a deployment fact of v1, not LaunchK (reviewer-2 03:35Z, Doug D2129).

## Deployment fact 2: seccompFilters = [] at the v1 launch
- Seal-time gdb (evidence-seal-signals-sp-2026-12-17.txt): /proc Seccomp = 0 at the entry of the program's first and only seccomp call, and 2 after it.
- Trace: no seccomp(2) or prctl(PR_SET_SECCOMP) before line 59, 10/10. The launching shell/env -i installs none (a filter survives exec, so 0 at the first call means none was inherited).
