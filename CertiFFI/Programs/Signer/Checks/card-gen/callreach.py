#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""tools/card-gen/callreach.py: G5 callee syscall reachability (D2087 pipeline P-d, ProgBehaviour b4).

From the card symbols (roots), follows direct calls and tail calls (`bl SYM`, `b SYM` to another
function's entry) through the pinned ELF's disassembly (binutils objdump, .symtab functions). For
every reachable `svc #0` it folds the syscall number from the nearest preceding `mov w8|x8, #imm`
in the same function, with no intervening write to x8, label or branch target. It reports:
  - reachable functions, and every INDIRECT call/branch site (`blr`/`br`), which is UNRESOLVED:
    G5 cannot follow it, so that part stays ARGUED (D-SEALRES (b)) unless the site is listed in
    the spec's `indirect_ok` with a reason;
  - each reachable svc site with its folded number (or UNKNOWN), checked against the allowlist.
Exit 0 iff no pointer obligation remains and every indirect site is justified. A number outside the
allowlist is TERMINAL under launch policy L (v1Filter kills it), so it carries no obligation. This is reproducible, diffable TOOL evidence, not a mechanized proof.

  python3 -I CertiFFI/Programs/Signer/Checks/card-gen/callreach.py ELF SHA256 ALLOW(comma list) ROOT... [--indirect-ok FILE]
      [--flag SYM,...]   (G7: report reachability of non-local resume functions from handler roots)
      [--forbid SYM,...] (D2139: SYMs must be unreachable and never address-taken)
      [--from ADDR]      (post-seal continuation: from ADDR in its function, following returns into
                          every caller; ROOT names are then ignored)
FILE lines: `0xADDR reason`.
"""
import hashlib, re, subprocess, sys

INSN = re.compile(r"^\s*([0-9a-f]+):\s+([0-9a-f]{8})\s+(\S+)\s*(.*)$")
FUNC = re.compile(r"^([0-9a-f]+) <([^>]+)>:$")
TGT = re.compile(r"^([0-9a-f]+) <([^+>]+)(\+0x[0-9a-f]+)?>")


def disasm(elf):
    out = subprocess.run(["objdump", "-d", "-w", elf], capture_output=True, text=True, check=True).stdout
    funcs, cur = {}, None
    for line in out.split("\n"):
        m = FUNC.match(line)
        if m:
            cur = m.group(2); funcs[cur] = (int(m.group(1), 16), []); continue
        m = INSN.match(line)
        if m and cur:
            funcs[cur][1].append((int(m.group(1), 16), m.group(3), m.group(4).split("//")[0].strip()))
    return funcs


WRAPPERS = {"syscall"}  # functions whose svc number is the caller's x0


def fold(prev, targets, reg):
    """The constant in w/x<reg> set by the nearest preceding `mov`, if no write to it, branch,
    return or branch target intervenes."""
    for k2 in range(len(prev) - 1, -1, -1):
        at2, op2, args2 = prev[k2]
        mm = re.match(r"^[wx]" + reg + r",\s*#(0x[0-9a-f]+|\d+)$", args2)
        if op2 == "mov" and mm:
            return int(mm.group(1), 0)
        mr = re.match(r"^[wx]" + reg + r",\s*[wx](\d+)$", args2)
        if op2 == "mov" and mr:  # register copy: keep folding the source register
            return fold(prev[:k2], targets, mr.group(1))
        if re.match(r"^[wx]" + reg + r"\b", args2) or op2.startswith("b") or op2 == "ret" \
                or (at2 + 4) in targets:
            return None
    return None


def main(argv):
    ok_file, flags = None, []
    if "--flag" in argv:
        i = argv.index("--flag"); flags = argv[i + 1].split(","); argv = argv[:i] + argv[i + 2:]
    if "--indirect-ok" in argv:
        i = argv.index("--indirect-ok"); ok_file = argv[i + 1]; argv = argv[:i] + argv[i + 2:]
    forbid = []
    if "--forbid" in argv:
        i = argv.index("--forbid"); forbid = argv[i + 1].split(","); argv = argv[:i] + argv[i + 2:]
    from_addr = None
    if "--from" in argv:
        i = argv.index("--from"); from_addr = int(argv[i + 1], 16); argv = argv[:i] + argv[i + 2:]
    elf, sha, allow, roots = argv[0], argv[1], {int(x) for x in argv[2].split(",")}, argv[3:]
    if hashlib.sha256(open(elf, "rb").read()).hexdigest() != sha:
        sys.exit("not the pinned ELF")
    justified = {}
    if ok_file:
        for l in open(ok_file):
            if l.strip() and not l.startswith("#"):
                a, r = l.split(None, 1); justified[int(a, 16)] = r.strip()
    funcs = disasm(elf)
    entry = {v[0]: k for k, v in funcs.items()}
    parent = {}  # function -> (caller, call site) for caller chains
    partial = {}  # function -> set of reachable insn addresses (continuation roots only)
    if from_addr is not None:
        # POST-SEAL CONTINUATION: from from_addr inside its function, intra-procedural reach;
        # on a return (or tail call) the path continues after EVERY call site of the function in
        # every caller (over-approximation), recursively.
        roots = []
        owner = next(f for f, (e, ins) in funcs.items() if any(a == from_addr for a, _, _ in ins))
        calls_to = {}
        for f, (e, ins) in funcs.items():
            for a, op, args in ins:
                m = TGT.match(args)
                if op == "bl" and m and int(m.group(1), 16) in entry:
                    calls_to.setdefault(entry[int(m.group(1), 16)], []).append((f, a))
        work, done = [(owner, from_addr, ("root", from_addr))], set()
        while work:
            f, start, par = work.pop()
            if (f, start) in done:
                continue
            done.add((f, start))
            ins = funcs[f][1]
            idx = {a: k for k, (a, _, _) in enumerate(ins)}
            stack, got, returns = [start], partial.setdefault(f, set()), False
            while stack:
                a = stack.pop()
                if a in got or a not in idx:
                    continue
                got.add(a)
                _, op, args = ins[idx[a]]
                m = TGT.match(args)
                t = int(m.group(1), 16) if m else None
                if op == "ret" or (op in ("b", "br") and (t is None or t in entry and entry.get(t) != f)):
                    returns = True; continue
                if op == "b":
                    stack.append(t); continue
                if (op.startswith("b.") or op in ("cbz", "cbnz", "tbz", "tbnz")) and t is not None:
                    stack.append(t)
                stack.append(a + 4)
            parent.setdefault(f, par)
            if f not in roots:
                roots.append(f)
            if returns:
                for c, site in calls_to.get(f, []):
                    work.append((c, site + 4, (f + " (returns into)", site)))
    seen, todo, edges = set(), list(roots), {}
    indirect, svcs, wcalls = [], [], []
    while todo:
        f = todo.pop()
        if f in seen or f not in funcs:
            continue
        seen.add(f)
        insns = [x for x in funcs[f][1] if f not in partial or x[0] in partial[f]]
        targets = set()
        for at, op, args in insns:  # branch targets inside f break the mov-fold window
            m = TGT.match(args)
            if m and op.startswith("b") and int(m.group(1), 16) != funcs[f][0]:
                targets.add(int(m.group(1), 16))
        for k, (at, op, args) in enumerate(insns):
            m = TGT.match(args)
            if op in ("bl", "b") and m and int(m.group(1), 16) in entry and entry[int(m.group(1), 16)] != f:
                callee = entry[int(m.group(1), 16)]
                edges.setdefault(f, set()).add(callee); todo.append(callee)
                parent.setdefault(callee, (f, at))
                if callee in WRAPPERS:  # number passed in x0 by the caller (libc syscall())
                    wcalls.append((at, f, callee, fold(insns[:k], targets, "0")))
            elif op in ("blr", "br", "blraa", "blrab", "braa", "brab", "blraaz", "blrabz", "braaz", "brabz"):
                indirect.append((at, f, op, args))
            elif op == "svc":
                svcs.append((at, f, fold(insns[:k], targets, "8")))
    print(f"# G5 callee syscall reach, ELF {sha}")
    print(f"# roots: {' '.join(roots)}; allowlist: {sorted(allow)}")
    print(f"reachable functions: {len(seen)}")
    for f in sorted(seen):
        print(f"  {funcs[f][0]:#x} {f}" + (f" -> {', '.join(sorted(edges.get(f, ())))}" if edges.get(f) else ""))
    # Under launch policy L (v1Filter KILLs every number outside the allowlist; Doug D2102: L in C)
    # a reachable svc is either TERMINAL (killed, no obligation) or ALLOWED. An ALLOWED call's
    # integer arguments are filtered by v1Filter too (futex op, mmap/mprotect prot, ...), but its
    # POINTER arguments are not. They must target the program's own memory outside the card
    # footprint: that is the per-program obligation G5 leaves (ARGUED, D-SEALRES (b)). An UNKNOWN
    # number is decided by the filter at run time, so it is one of the two cases; it is listed under
    # the pointer obligation as well.
    PTR = {98: "x0 uaddr (futex word)", 22: "x1 events buffer (epoll_pwait)", 215: "x0 addr (munmap)",
           226: "x0 addr (mprotect)", 222: "x0 hint (mmap; MAP_FIXED excluded by v1Filter flags)",
           64: "x1 buf (write; read-only access)", 94: "-"}
    # a svc inside a WRAPPER takes its number from each caller: count the call sites instead
    wrapped = [x for x in svcs if x[1] in WRAPPERS]
    svcs = [x for x in svcs if x[1] not in WRAPPERS]
    for at, f, callee, num in wcalls:
        svcs.append((at, f + f" (via {callee})", num))
    if wrapped:
        print(f"wrapper svc sites (number from the caller's x0): "
              f"{', '.join(f'{a:#x} in {f}' for a, f, _ in wrapped)}; {len(wcalls)} reachable call sites")
    term = [x for x in svcs if x[2] is not None and x[2] not in allow]
    allowed = [x for x in svcs if x[2] in allow]
    unknown = [x for x in svcs if x[2] is None]
    print(f"svc sites: {len(svcs)} = {len(term)} TERMINAL under L + {len(allowed)} ALLOWED + {len(unknown)} UNKNOWN")
    print("TERMINAL (v1Filter kills; no obligation):")
    for at, f, num in sorted(term):
        print(f"  {at:#x} in {f}: nr {num}")
    def chain(f):
        out, g = [], f.split(" (via")[0]
        for _ in range(40):
            if g not in parent:
                break
            c, site = parent[g]
            out.append(f"{c}@{site:#x}")
            if c == "root":
                break
            g = c.split(" (returns into)")[0]
        return " <- ".join(out)
    print("ALLOWED (pointer-argument obligation per site):")
    for at, f, num in sorted(allowed):
        print(f"  {at:#x} in {f}: nr {num}  ptr: {PTR.get(num, '?')}")
        if num in (222, 215, 226):
            print(f"      one chain: {chain(f)}")
            # ALL reachable callers, transitively up to 4 levels (a chain is only one witness)
            rev = {}
            for c, cs in edges.items():
                for d in cs:
                    rev.setdefault(d, set()).add(c)
            lvl, seen_c = {f}, {f}
            for depth in range(1, 5):
                lvl = {c for d in lvl for c in rev.get(d, ()) if c not in seen_c}
                seen_c |= lvl
                if not lvl:
                    break
                print(f"      callers depth {depth} ({len(lvl)}): {', '.join(sorted(lvl)[:12])}"
                      + (" ..." if len(lvl) > 12 else ""))
    print("UNKNOWN number (filter decides; if allowed, pointer obligation as above):")
    for at, f, num in sorted(unknown):
        print(f"  {at:#x} in {f}")
    obligations = len(allowed) + len(unknown)
    bad = obligations > 0
    print(f"indirect sites: {len(indirect)} (reach beyond them not followed; the filter still applies")
    print("  at every syscall, so they widen only the pointer-obligation set, not the syscall set)")
    for at, f, op, args in sorted(indirect):
        r = justified.get(at)
        bad |= r is None
        print(f"  {at:#x} in {f}: {op} {args} " + (f"JUSTIFIED: {r}" if r else "UNRESOLVED"))
    if flags:
        # G7 (P-g): a handler is Terminal under v1Filter unless it can resume NON-LOCALLY: a normal
        # return runs rt_sigreturn (139), which v1Filter kills. So reaching any flagged resume
        # function (longjmp family, setcontext) makes the handler NOT Terminal.
        hit = sorted(f for f in flags if f in seen)
        print(f"non-local resume reachable: {', '.join(hit) if hit else 'none'} (flagged: {', '.join(flags)})")
        bad |= bool(hit)
    if forbid:
        # D2139 (v2): the forbidden functions (map wrappers) must have NO reachable caller. Direct
        # reach is the call graph above. Indirect reach needs the function's address to be TAKEN:
        # any non-branch instruction naming it (adrp/add/ldr literal) or any dynamic relocation
        # whose addend is its entry. Both are listed; either one fails the check.
        import subprocess
        relocs = subprocess.run(["readelf", "-rW", elf], capture_output=True, text=True).stdout
        addends = {int(w, 16) for l in relocs.splitlines() for w in l.split()[-1:]
                   if all(c in "0123456789abcdef" for c in w) and len(w) >= 3}
        for g in forbid:
            if g not in funcs:
                print(f"forbidden {g}: ABSENT from the image")
                continue
            e = funcs[g][0]
            taken = [(at, f) for f, (_, ins) in funcs.items() for at, op, args in ins
                     if not op.startswith("b") and f"<{g}>" in args]
            print(f"forbidden {g} @ {e:#x}: reachable post-root: {'YES' if g in seen else 'no'}"
                  + (f" (one chain: {chain(g)})" if g in seen else "")
                  + f"; address taken in code: {len(taken)}"
                  + (f" {[(hex(a), f) for a, f in taken[:4]]}" if taken else "")
                  + f"; relocation addend: {'YES' if e in addends else 'no'}")
            bad |= g in seen or bool(taken) or e in addends
    print(f"per-site pointer obligations: {obligations}; unresolved indirect sites: "
          f"{sum(1 for x in indirect if x[0] not in justified)}")
    print("RESULT:", "CLOSED" if not bad else "OPEN: the listed pointer obligations stay ARGUED (D-SEALRES (b))")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    if len(sys.argv) < 4:
        sys.exit(__doc__)
    main(sys.argv[1:])
