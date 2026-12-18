"""S3.6: every instruction in the image that forms the address of a target slot (adrp page + add/ldr/str
lo12 offset, or adr), and every store whose base register holds it. Usage: slotstores.py ELF ADDR"""
import re, subprocess, sys
elf, slot = sys.argv[1], int(sys.argv[2], 16)
# GOT-style indirection: data words whose R_AARCH64_RELATIVE addend is the slot hold its address
rel = subprocess.run(["readelf", "-rW", elf], capture_output=True, text=True).stdout
GOT = {int(l.split()[0], 16) for l in rel.splitlines() if "R_AARCH64_RELATIVE" in l and int(l.split()[-1], 16) == slot}
print("# words holding the slot address (RELATIVE addend = slot):", sorted(hex(g) for g in GOT))
page, lo = slot & ~0xfff, slot & 0xfff
dis = subprocess.run(["objdump", "-d", "--no-show-raw-insn", elf], capture_output=True, text=True).stdout
HDR = re.compile(r"^([0-9a-f]+) <(.+)>:$"); INS = re.compile(r"^\s*([0-9a-f]+):\s+(\S+)\s*(.*)$")
cur = None; adrp = {}; full = {}; hits = []
for line in dis.splitlines():
    m = HDR.match(line)
    if m: cur = m.group(2); adrp = {}; full = {}; continue
    m = INS.match(line)
    if not m: continue
    a, op, args = int(m.group(1), 16), m.group(2), m.group(3).split("//")[0].strip()
    ops = [x.strip() for x in re.split(r",(?![^\[]*\])", args)]
    if op == "adrp":
        v = int(ops[1].split()[0], 16)
        adrp[ops[0]] = v; full.pop(ops[0], None); continue
    if op == "adr":
        v = int(ops[1].split()[0], 16)
        if v == slot: full[ops[0]] = v; hits.append((cur, a, op, args, "address formed (adr)"))
        continue
    if op == "add" and len(ops) == 3 and ops[1] in adrp and ops[2].startswith("#"):
        v = adrp[ops[1]] + int(ops[2][1:].split()[0], 0)
        if v == slot: full[ops[0]] = v; hits.append((cur, a, op, args, "address formed (adrp+add)"))
        if ops[0] != ops[1]: pass
        else: adrp.pop(ops[1], None)
        continue
    mm = re.search(r"\[(x\d+|sp)(?:,\s*#(-?(?:0x)?[0-9a-f]+))?\]", args)
    if mm and op.startswith(("ld", "st")):
        base, off = mm.group(1), int(mm.group(2), 0) if mm.group(2) else 0
        addr = None
        if base in adrp: addr = adrp[base] + off
        elif base in full: addr = full[base] + off
        pair = op.startswith(("ldp", "stp", "ldnp", "stnp"))
        w = 16 if pair else 8
        if addr is not None and addr <= slot < addr + w:
            kind = "STORE" if op.startswith("st") else "load"
            hits.append((cur, a, op, args, kind))
        if addr is not None and addr in GOT and op in ("ldr",):
            hits.append((cur, a, op, args, "address formed (load of a word holding the slot address)"))
            full[ops[0]] = slot; adrp.pop(ops[0], None); continue
    if op in ("mov", "orr") and len(ops) >= 2 and ops[-1] in full:
        hits.append((cur, a, op, args, "ESCAPE (slot address copied; not followed)"))
    elif any(o in full for o in ops[1:]) and not (mm and op.startswith(("ld", "st"))):
        hits.append((cur, a, op, args, "ESCAPE (slot address used as operand; not followed)"))
    if mm and op.startswith("st") and ops[0] in full:
        hits.append((cur, a, op, args, "ESCAPE (slot address stored to memory; not followed)"))
    # any other write to a tracked reg kills it
    if ops and ops[0] and not op.startswith(("st", "cmp", "cmn", "tst", "b", "cb", "tb", "ret", "nop")):
        for r in ([ops[0]] + ([ops[1]] if op.startswith("ldp") and len(ops) > 1 else [])):
            if re.fullmatch(r"[xw]\d+", r):
                for v in ("x" + r[1:], "w" + r[1:]): adrp.pop(v, None); full.pop(v, None)
for h in hits: print(f"{h[1]:#x} {h[2]} {h[3]}  [{h[4]}]  in {h[0]}")
print(f"# {len({h[0] for h in hits})} functions: {sorted({h[0] for h in hits})}")
print(f"# {sum(1 for h in hits if h[4].startswith('ESCAPE'))} escapes")
print(f"# {sum(1 for h in hits if h[4]=='STORE')} stores, {sum(1 for h in hits if h[4]=='load')} loads, {sum(1 for h in hits if h[4].startswith('address'))} address formations")
