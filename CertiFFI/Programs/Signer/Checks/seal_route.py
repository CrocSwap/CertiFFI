# SPDX-License-Identifier: Apache-2.0
"""Construct proof inputs from the live ELF and the synthetic seal layout.

The evaluator only proposes points and byte patches. Each hop must independently
prove its instruction, guards, operands and successor in Lean.
"""

import factsloc
from fixtures import seal_fields
from seal_program import BIAS, DIRECTORY, relocations, selection

ROUTE = DIRECTORY.parent / "Route"
NS = "CertiFFI.Programs.Signer.Runtime.SealWitness.Path.Places"
STACK = 0x7000f000
THREAD = 0x50000800
CONTEXT = 0x20010000
MASK = (1 << 64) - 1
SCALAR = "lp_secp256k1_Secp256k1_Words_scalarModulus"
TARGET = "lp_secp256k1_Secp256k1_Words_lessThanBit"


def signed(x, bits):
    sign = 1 << (bits - 1)
    return (x ^ sign) - sign


def rotate(value, shift, bits):
    shift %= bits
    return ((value >> shift) | (value << (bits - shift))) & ((1 << bits) - 1)


class Memory:
    """Sparse overlay on the three mapped file segments of ProgramWitness.virtualByte."""

    def __init__(self, img):
        self.img = img
        self.bytes = {}
        f = seal_fields(img)
        for offset, value in relocations(img)[2]:
            self.put(BIAS + offset, 8, BIAS + value)
        self.copy(CONTEXT, BIAS + f["contextInit"], 192)
        self.copy(CONTEXT + 200, BIAS + f["callback1"], 32)
        for i, name in enumerate(("dataLo", "dataHi", "messageLo", "messageHi")):
            self.copy(STACK + 336 + 16*i, BIAS + f[name], 16)
        for name, delta, value in (("runtime_once", 0, 2), ("runtime_thread", 0, 1),
                                   ("__pthread_keys", 16, 1)):
            self.put(BIAS + img.sym(name)[0] + delta, 1, value)
        # Synthetic context, frame, TLS and allocator as in Program.Bytes.
        words = {
            CONTEXT + 232: 1, STACK + 144: STACK + 400,
            STACK + 152: BIAS + f["wrapperReturn"], STACK + 160: CONTEXT,
            THREAD + 16: 0x20060000, THREAD + 40: 0x20060000,
            THREAD + 32: 1, THREAD - 0x618: 1, THREAD - 0x620: 1,
            0x20000000: THREAD, 0x20020000: THREAD, 0x20040000: THREAD,
            0x20020008: 0x20030000, 0x20020010: 8, 0x20020018: 0x20030070,
            0x20030000: 0x20030038, 0x20040008: 0x20050000, 0x20040010: 1,
            0x20050000: 0x20050050, 0x20060150: 0x20020000, 0x20060140: 0x20040000,
            0x30000008: 0x30020000, 0x30020008: 0x20000000,
            0x30020018: 0x20020000, 0x30020028: 0x20040000,
            BIAS + img.sym(SCALAR)[0]: BIAS + img.sym(SCALAR + "___closed__0_value")[0],
            BIAS + img.sym("_mi_page_map")[0]: 0x30000000,
            BIAS + img.sym("_mi_page_map_max_address")[0]: 1 << 43,
        }
        for address, value in words.items():
            self.put(address, 8, value)

    def byte(self, a):
        if a in self.bytes:
            return self.bytes[a]
        for seg in self.img.loads[:3]:
            i = a - BIAS - seg["vaddr"]
            if 0 <= i < seg["filesz"]:
                return self.img.d[seg["off"] + i]
        return 0

    def get(self, a, n):
        return sum(self.byte(a + j) << (8*j) for j in range(n))

    def put(self, a, n, value):
        for j in range(n):
            self.bytes[a + j] = (value >> (8*j)) & 255

    def copy(self, dst, src, n):
        self.put(dst, n, self.get(src, n))


def holds(flags, cond):
    if flags is None:
        raise ValueError("condition depends on untracked flags")
    n, z, c, v = flags
    return {0: z, 1: not z, 2: c, 8: c and not z, 11: n != v}[cond]


def logical_mask(w, width):
    # A64 DecodeBitMasks, logical immediate case.
    imms = (w >> 10) & 63
    length = (((w >> 22 & 1) << 6) | (~imms & 63)).bit_length() - 1
    if length < 1 or (1 << length) > width:
        raise ValueError("invalid logical immediate size")
    size = 1 << length
    ones = (imms % size) + 1
    if ones == size:
        raise ValueError("reserved logical immediate")
    element = rotate((1 << ones) - 1, w >> 16 & 63, size)
    return sum(element << j for j in range(0, width, size))

class Route:
    def __init__(self, img):
        self.img = img
        self.mem = Memory(img)
        seal, = factsloc.bls(img, "__wrap_secp256k1_ecdsa_sign", "v1_seal")
        self.pc = BIAS + seal + 4
        self.sp = STACK
        self.x = [0]*31
        self.x[19:25] = [STACK + 272, STACK + 368, STACK + 336, 0, 0, CONTEXT]
        self.x[29:31] = [STACK + 144, self.pc]
        self.vec = [0]*32
        self.fl = None

    def reg(self, i):
        return 0 if i == 31 else self.x[i]

    def base(self, i):
        return self.sp if i == 31 else self.x[i]

    def write(self, i, v, width=64, stack=False):
        v &= (1 << width) - 1
        if i != 31:
            self.x[i] = v
        elif stack:
            self.sp = v

    def transfer(self, h, w):
        # Pair offset/pre/post, unsigned immediate, unscaled or register offset.
        opc, simd = w >> 30, w >> 26 & 1
        rn, rt, rt2 = w >> 5 & 31, w & 31, w >> 10 & 31
        base = self.base(rn)
        load = bool(w >> 22 & 1)
        mode = 2
        pair = w & 0x3a000000 == 0x28000000
        if pair:
            mode = w >> 23 & 3
            n = 4 << (opc if simd else opc >> 1)
            offset = signed(w >> 15 & 127, 7)*n
            name = ("ldp" if load else "stp") + ("Q" if simd else ("Post" if mode == 1 else "Pre" if mode == 3 else "Off"))
        elif w & 0x3ffffc00 == 0x08dffc00:
            name, offset, n = "ldar", 0, 1 << opc
        else:
            n = 16 if simd else 1 << opc
            name = "ldr" if load else "str"
            if w >> 24 & 1:
                offset = (w >> 10 & 4095)*n
                name += "U"
            elif w >> 21 & 1:
                if w >> 13 & 7 != 3:
                    raise ValueError("unsupported extended index")
                offset = self.reg(w >> 16 & 31)*(n if w >> 12 & 1 else 1)
                name += "Reg"
            else:
                offset = signed(w >> 12 & 511, 9)
                name = "ldur" if load else "stur"
            name += {1: "B", 2: "H", 4: "", 8: "", 16: "Q"}[n]
        address = (base + (0 if mode == 1 else offset)) & MASK
        for j, reg in enumerate([rt, rt2] if pair else [rt]):
            a = address + j*n
            if load:
                if simd:
                    self.vec[reg] = self.mem.get(a, n)
                else:
                    self.write(reg, self.mem.get(a, n))
            else:
                self.mem.put(a, n, self.vec[reg] if simd else self.reg(reg))
        if mode in (1, 3):
            self.write(rn, base + offset, stack=True)
        total = n*(2 if pair else 1)
        h.update(addr=address, n=total, data=self.mem.get(address, total), store=not load)
        return name

    def execute(self, h):
        pc, w = h["pc"], h["w"]
        rd, rn, rm = w & 31, w >> 5 & 31, w >> 16 & 31
        width = 64 if w >> 31 else 32
        mask = (1 << width) - 1
        a, b = self.reg(rn) & mask, self.reg(rm) & mask
        self.pc += 4
        if w & 0x7c000000 == 0x14000000:
            if w >> 31:
                self.x[30] = self.pc
            self.pc = pc + 4*signed(w & 0x3ffffff, 26)
            return "bl" if w >> 31 else "b"
        if w & 0xfffffc1f in (0xd61f0000, 0xd65f0000):
            self.pc = self.reg(rn)
            return "ret" if w >> 22 & 1 else "br"
        if w & 0xff000010 == 0x54000000:
            if holds(self.fl, w & 15):
                self.pc = pc + 4*signed(w >> 5 & 0x7ffff, 19)
            return "cond"
        if w & 0x7e000000 == 0x34000000:
            nonzero = bool(w >> 24 & 1)
            if bool(self.reg(rd) & mask) == nonzero:
                self.pc = pc + 4*signed(w >> 5 & 0x7ffff, 19)
            return "cbnz" if nonzero else "cbz"
        if w & 0x7f000000 == 0x36000000:
            bit = (w >> 31)*32 + (w >> 19 & 31)
            if not self.reg(rd) >> bit & 1:
                self.pc = pc + 4*signed(w >> 5 & 0x3fff, 14)
            return "tbz"
        if w & 0x3a000000 == 0x28000000 or w & 0x3a000000 == 0x38000000 or w & 0x3ffffc00 == 0x08dffc00:
            return self.transfer(h, w)
        if w & 0x1f000000 == 0x10000000:
            delta = signed((w >> 5 & 0x7ffff)*4 + (w >> 29 & 3), 21)
            page = w >> 31
            self.write(rd, (pc & -4096) + delta*4096 if page else pc + delta)
            return "adrp" if page else "adr"
        if w & 0xffffffe0 == 0xd53bd040:
            self.write(rd, THREAD)
            return "mrs"
        if w & 0xffffffe0 == 0x6f00e400:
            self.vec[rd] = 0
            return "movi"
        if w & 0xfffffc00 == 0x4e080c00:
            self.vec[rd] = self.reg(rn)*((1 << 64) + 1)
            return "dup"
        if w & 0x1f000000 in (0x11000000, 0x0b000000):
            sub, flags = w >> 30 & 1, w >> 29 & 1
            if w >> 24 & 31 == 17:
                a = self.base(rn) & mask
                b = (w >> 10 & 4095) << (12 if w >> 22 & 1 else 0)
                kind = "Imm"
            elif w >> 21 & 1:
                if w >> 13 & 7 != 2:
                    raise ValueError("expected UXTW")
                b = (b & 0xffffffff) << (w >> 10 & 7)
                kind = "Extend"
            else:
                b = (b << (w >> 10 & 63)) & mask
                kind = "Shift"
            result = a - b if sub else a + b
            self.write(rd, result, width, stack=not flags and kind != "Shift")
            if flags:
                if not sub:
                    raise ValueError("unsupported flag addition")
                sign = 1 << (width - 1)
                self.fl = [bool(result & sign), not (result & mask), a >= b,
                           bool((a ^ b) & (a ^ result) & sign)]
            return ("subs" if flags else "sub" if sub else "add") + kind
        if w & 0x7f200000 == 0x2a000000:
            name, result = "orr", a | (b << (w >> 10 & 63))
        elif w & 0x7f800000 in (0x52800000, 0x12800000):
            result = (w >> 5 & 65535) << (16*(w >> 21 & 3))
            name = "movz" if w >> 30 & 1 else "movn"
            if name == "movn":
                result = ~result
        elif w & 0x7f800000 == 0x53000000:
            r, s = w >> 16 & 63, w >> 10 & 63
            selected = a & ((1 << (s + 1)) - 1)
            result = selected >> r if r <= s else selected << (width - r)
            name = "ubfm"
        elif w & 0x7f800000 in (0x12000000, 0x72000000):
            result = a & logical_mask(w, width)
            name = "ands" if w >> 29 & 1 else "and"
            if name == "ands":
                self.fl = [bool(result >> (width - 1)), not result, False, False]
        elif w & 0x7fe00c00 == 0x1a800000:
            name, result = "csel", a if holds(self.fl, w >> 12 & 15) else b
        elif w & 0x7fe08000 == 0x1b000000:
            name, result = "madd", a*b + self.reg(w >> 10 & 31)
        else:
            raise ValueError(f"unsupported word {w:#x} at {pc:#x}")
        self.write(rd, result, width)
        return name

    def points(self):
        target = BIAS + self.img.sym(TARGET, func=True)[0]
        result = []
        seg = self.img.loads[1]
        for i in range(4096):
            offset = self.pc - BIAS
            if offset % 4 or not (seg["vaddr"] <= offset <= seg["vaddr"] + seg["filesz"] - 4):
                raise ValueError(f"outside aligned text at {self.pc:#x}")
            w = int.from_bytes(self.img.read(offset, 4), "little")
            h = dict(i=i, pc=self.pc, w=w, x=self.x.copy(), sp=self.sp, fl=self.fl,
                     vec=self.vec.copy())
            result.append(h)
            if self.pc == target:
                return result
            h["form"] = self.execute(h)
        raise ValueError("comparator not reached within generator budget")

def render_point(h):
    def option(value, bits):
        return "none" if value is None else f"some {value}#{bits}"

    gpr = ",".join(f"{v}#64" for v in h["x"])
    flags = option(h["flags"], 4)
    q0, q1 = (option(v, 128) for v in h["tracked"])
    return (f"def p{h['i']} : Point := ⟨{h['pc']}#64,{h['w']}#32,#v[{gpr}],"
            f"{h['sp']}#64,{flags},{q0},{q1},{str(h['clear']).lower()}⟩")


def annotate(points):
    # Track each comparison through its last consumer. Q0 and Q1 become known
    # after full-width vector writes. An indirect branch can set BTYPE.
    need_flags = False
    for h in reversed(points):
        op = h.get("form")
        if op in ("subsImm", "subsShift", "ands"):
            need_flags = False
        if op in ("cond", "csel"):
            need_flags = True
        h["flags"] = sum(int(b) << (3-i) for i, b in enumerate(h["fl"])) if need_flags else None
    tracked = set()
    clear = True
    memory = "virtualByte"
    for h in points:
        h["tracked"] = [h["vec"][i] if i in tracked else None for i in (0, 1)]
        h["clear"], h["memory"] = clear, memory
        if h.get("form") in ("movi", "dup", "ldpQ"):
            tracked.add(h["w"] & 31)
            if h["form"] == "ldpQ":
                tracked.add(h["w"] >> 10 & 31)
        if h.get("store"):
            memory = f"m{h['i'] + 1}"
        clear = h.get("form") != "br"


def emit(stage, name, imports, body):
    root = ".".join(DIRECTORY.parent.parts)
    lines = ["/- SPDX-License-Identifier: Apache-2.0 -/", "module"]
    for dep in imports:
        prefix = root
        if dep.startswith(("DecRef.", "Push.")):
            prefix = "CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary"
        lines.append(f"public import {prefix}.{dep}")
    lines.extend(["", "@[expose] public noncomputable section", f"namespace {NS}",
                  "open CertiFFI.Programs.Signer.Runtime.Seal", "open ProgramWitness ArchWitness",
                  "set_option autoImplicit false", "set_option maxRecDepth 20000",
                  "set_option maxHeartbeats 4000000", "", *body, f"end {NS}", "end", ""])
    with (stage / ROUTE / (name + ".lean")).open("x") as f:
        f.write("\n".join(lines))


def generate(img, stage):
    points = Route(img).points()
    annotate(points)
    (stage / ROUTE).mkdir(parents=True, exist_ok=True)
    end = points[-1]
    body = [render_point(end)]
    groups = {}
    for h in points:
        off = h["pc"] - BIAS
        chunk = (off - img.loads[1]["vaddr"]) // 2208
        groups.setdefault(chunk, []).append((f"pathPC{h['i']}", off, 4))
        if h.get("store"):
            size = h["n"]
            body.append(f"def m{h['i']+1} := patch {h['memory']} {h['addr']}#64 "
                        f"{size} {h['data']}#{size*8}")
    if points[-2]["form"] != "bl":
        raise ValueError("expected direct final call")
    body.append(f"def m{end['i']} := {end['memory']}")
    emit(stage, "EndpointData", ["Path.LaunchView"], body)
    for i, requests in enumerate(groups.values()):
        selection(img, stage, f"RouteWords{i}", requests)
    words = {int(name.removeprefix("pathPC")): f"Program.RouteWords{i}"
             for i, requests in enumerate(groups.values()) for name, _, _ in requests}
    import seal_steps
    import seal_access
    seal_access.generate(img, stage, points)
    seal_steps.generate(stage, points, words)
    return end["i"]
