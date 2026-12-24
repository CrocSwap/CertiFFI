# SPDX-License-Identifier: Apache-2.0
"""Candidate equations for a selected decoded path. No branch reachability claims.

A value ID 32*word+reg names a scalar obligation at that write, never a
pointer grant. A 32-bit equation describes low bits only. None loses provenance.
"""
from dataclasses import dataclass, replace
from typing import Optional

from ..encodings import signed
from .step_table import TABLE


@dataclass(frozen=True)
class Expr:
    root: int
    off: int = 0
    stride: int = 0
    source: str = "root"
    width: int = 64


@dataclass(frozen=True)
class State:
    regs: tuple
    flags: Optional[int] = None  # word producing NZCV

    @classmethod
    def entry(cls):
        return cls(tuple(Expr(r+1) for r in range(31)) + (Expr(0),))

    @property
    def gpr(self):
        return self.regs[:31]

    g = gpr

    @property
    def sp(self):
        return self.regs[31]


@dataclass(frozen=True)
class Access:
    ea: Optional[Expr]
    size: int
    write: bool
    lane_size: int
    regs: tuple


@dataclass(frozen=True)
class Step:
    before: State
    after: State
    access: Optional[Access]


def args(step, regs):
    result = []
    for r in regs:
        if not 0 <= r < 31 or step.before.regs[r] is None:
            raise ValueError(f"unresolved argument register {r}")
        result.append(step.before.regs[r])
    return tuple(result)


def writes_flags(row):
    entry = TABLE.get(row.tag)
    return entry.flags_out if entry else False


# Indexed signed loads select the destination width separately from the
# memory width. The trailing five fields carry the index and base operands.
_INDEX_BYTES = {"ldrbReg": 1, "strbReg": 1, "ldrsbReg": 1,
                "ldrhReg": 2, "strhReg": 2, "ldrshReg": 2, "ldrswReg": 4}


def memory(row):
    """Base, lane size, lanes, effective displacement, writeback displacement."""
    t, f = row.tag, row.fields
    if t.startswith(("ldp", "stp")):
        sf, imm, rt2, rn, rt = f
        width = 4 << sf
        disp = signed(imm, 7)*width
        lanes = (rt, rt2)
    elif t in ("ldrbU", "strbU", "ldrhU", "strhU", "ldrbPost", "ldrhPost", "strbPost"):
        imm, rn, rt = f
        width = 2 if t[3] == "h" else 1
        disp = signed(imm, 9) if t.endswith("Post") else imm*width
        lanes = (rt,)
    elif t in ("ldrU", "strU", "ldur", "stur", "ldrPost", "strPost", "strPre"):
        sf, imm, rn, rt = f
        width = 4 << sf
        disp = imm*width if t.endswith("U") else signed(imm, 9)
        lanes = (rt,)
    elif t in _INDEX_BYTES:
        rn, rt = f[-2:]
        return rn, _INDEX_BYTES[t], (rt,), None, None
    elif t in ("ldrsbU", "ldrshU", "ldrswU", "ldursb", "ldursh", "ldursw", "ldrsbPost", "ldrshPost", "ldrswPost"):
        imm, rn, rt = f[-3:]
        kind = t[4] if t.endswith(("U", "Post")) else t[-1]
        width = {"b": 1, "h": 2, "w": 4}[kind]
        disp = imm*width if t.endswith("U") else signed(imm, 9)
        lanes = (rt,)
    elif t == "sturb":
        imm, rn, rt = f
        return rn, 1, (rt,), signed(imm, 9), None
    elif t in ("ldrReg", "strReg"):
        sf, _, _, _, rn, rt = f
        return rn, 4 << sf, (rt,), None, None
    else:
        return None
    wb = disp if t.endswith(("Pre", "Post")) else None
    if wb is not None and rn != 31 and rn in lanes:
        raise ValueError("overlapping writeback")
    if t.startswith("ld") and len(set(lanes)) != len(lanes):
        raise ValueError("overlapping load destinations")
    return rn, width, lanes, 0 if t.endswith("Post") else disp, wb


def writes(row, *, preserved=()):
    entry = TABLE.get(row.tag)
    if entry:
        return entry.writes(row, memory(row), preserved)
    # Transfer analysis also handles forms without a recorded theorem.
    if row.tag == "ldpPre":
        rn, _, lanes, _, _ = memory(row)
        return frozenset((set(lanes) - {31}) | {rn})
    raise ValueError(f"unsupported transfer {row.tag}")


def _offset(x, k, width=64):
    if x is None or width > x.width or k is None:
        return None
    return replace(x, off=x.off+k, width=width)


def _constant(k, width=64):
    return Expr(0, k % (1 << width), source="constant", width=width)


def _index(f, regs, size):
    rm, option, shift, _, _ = f[-5:]
    x = regs[rm] if rm != 31 else _constant(0)
    bits = {2: 32, 3: 64, 6: 32, 7: 64}.get(option)
    if not bits or not x or x.width < bits or x.source != "constant" or x.stride:
        return None
    k = x.off % (1 << bits)
    return (signed(k, bits) if option >= 6 else k) * (size if shift else 1)


def _step(i, row, state, preserved):
    t, f, old = row.tag, row.fields, state.regs
    out = list(old)
    for r in writes(row, preserved=preserved):
        out[r] = None if t == "bl" else Expr(32*i+r, source="value")
    access = None
    mem = memory(row)
    if mem:
        rn, width, lanes, disp, wb = mem
        if disp is None:
            disp = _index(f, old, width)
        access = Access(_offset(old[rn], disp), width*len(lanes),
                        t.startswith("st"), width, lanes)
        if wb is not None:
            out[rn] = _offset(old[rn], wb)
    elif t in ("addImm", "subImm", "addsImm", "subsImm"):
        sf, rd, rn, imm, shift = f
        k = imm << (12*shift)
        if rd != 31 or not writes_flags(row):
            out[rd] = _offset(old[rn], -k if t.startswith("sub") else k, 32 << sf)
    elif t == "orr" and f[1] == f[3] == 0 and f[4] == 31 and f[-1] != 31:
        x = old[f[2]] if f[2] != 31 else _constant(0)
        out[f[-1]] = _offset(x, 0, 32 << f[0])
    elif t in ("movz", "movn") and f[-1] != 31:
        sf, hw, imm, rd = f
        k = imm << (16*hw)
        out[rd] = _constant((k if t == "movz" else ~k) % (1 << (32 << sf)))
    flags = None if t == "bl" else i if writes_flags(row) else state.flags
    return Step(state, State(tuple(out), flags), access)


def trace(rows, initial=None, *, calls=None, loops=(), pages=None):
    """One linear pass. Loop updates are candidates requiring recurrence proofs."""
    state = initial or State.entry()
    calls = calls or {}
    result = []
    for i, row in enumerate(rows):
        for loop in loops:
            if i == loop.head or i == loop.exit:
                regs = list(state.regs)
                for r, _ in loop.invalidated:
                    regs[r] = None
                for r in {u.reg for u in loop.updates}:
                    x = regs[r]
                    if x is None:
                        continue
                    changes = [u for u in loop.updates if u.reg == r]
                    width = min([x.width] + [u.width for u in changes])
                    if i == loop.head:
                        stride = sum(u.step for u in changes)
                        regs[r] = replace(x, stride=stride, width=width)
                    elif loop.count is None:
                        regs[r] = None
                    else:
                        # A complete body already contributed one iteration.
                        regs[r] = replace(x, stride=0, off=x.off+x.stride*(loop.count-1))
                state = State(tuple(regs))
        step = _step(i, row, state, calls.get(i, ()))
        if row.tag == "adrp" and pages and i in pages:
            # Page origins require separate placement proofs at this PC.
            page = pages[i]
            if page.source != "root" or page.width != 64 or page.root < 32 or page.stride:
                raise ValueError(f"invalid page root at word {i}")
            rd = row.fields[-1]
            if rd != 31:
                regs = list(step.after.regs)
                regs[rd] = page
                step = replace(step, after=replace(step.after, regs=tuple(regs)))
        result.append(step)
        state = step.after
    return tuple(result)
