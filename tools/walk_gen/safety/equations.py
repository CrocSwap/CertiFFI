# SPDX-License-Identifier: Apache-2.0
"""Produce checked projection terms from an ordinary block's actual snapshots."""
from ..record_segments import _terms
from .transfer import memory, writes


class Projections:
    def __init__(self, rows, steps, snapshots, g, sp):
        if not snapshots:
            raise ValueError("empty snapshot sequence")
        self.rows, self.steps = rows, steps
        self.g, self.stack = g, sp
        self.start = snapshots[0][0]
        self.states, self.fields, self.defs = {}, {}, {}
        names = []
        for expected, (i, info, pre, post) in enumerate(snapshots, self.start):
            if i != expected or self.states.get(i, pre) != pre or rows[i].flow != "next":
                raise ValueError(f"discontinuous ordinary block at {i}")
            self.states[i], self.states[i+1] = pre, post
            self.fields[i] = dict(info["ok_fields"])
            self.defs[i] = tuple(names)
            for a, b in zip(pre[:2], post[:2]):
                if a != b:
                    names.append(b.lstrip("(").split()[0])
        self.defs[i+1] = tuple(names)

    def gpr(self, i):
        return self.states[i][0]

    def _root(self, r):
        return self.stack if r == 31 else f"{self.g}[{r}]"

    def _chain(self, i, r):
        for k in range(i-1, self.start-1, -1):
            row = self.rows[k]
            if r not in writes(row):
                continue
            f = row.fields
            if row.tag in ("addImm", "subImm") and f[0]:
                op = "+" if row.tag == "addImm" else "-"
                return f"({self._chain(k, f[2])} {op} {f[3] << (12*f[4])}#64)"
            if row.tag == "orr" and f[0] and f[1] == f[3] == 0 and f[4] == 31 and f[2] < 31:
                return self._chain(k, f[2])
            access = memory(row)
            if access is not None:
                rn, _, _, _, wb = access
                if rn == r and wb is not None:
                    return f"({self._chain(k, rn)} + {wb % (1 << 64)}#64)"
            raise ValueError(f"unsupported projection of register {r} at word {k}")
        return self._root(r)

    def _proof(self, i, lhs, rhs, chain):
        if lhs == rhs:
            return f"(show {lhs} = {rhs} from rfl)"
        rules = (*self.defs[i], "baseOf", "Fin.getElem_fin", "Vector.getElem_setIfInBounds",
                 "↓reduceIte", "Transfer.copyX", "KitL1.addSubImmU_val64",
                 "KitL1.op64U", "snapRegs")
        simp = f"simp (disch := decide +kernel) only [{', '.join(rules)}]"
        return (f"(show {lhs} = {rhs} from by "
                f"(try {simp}) <;> change {chain} = {rhs} <;> bv_omega)")

    def local(self, i, j):
        """The arithmetic expression relative to this block's input snapshot."""
        if not 0 <= j <= 31 or i not in self.states:
            raise ValueError("invalid local projection")
        return self._chain(i, j)

    def _unchanged(self, i, j):
        """Skip opaque instruction results when only other registers changed."""
        if j == 31 or any(j in writes(self.rows[k]) for k in range(self.start, i)):
            return None
        names = [self.gpr(k+1).lstrip("(").split()[0] for k in range(self.start, i)
                 if self.gpr(k+1) != self.gpr(k)]
        if not names:
            return None
        terms = ", ".join(names + ["Vector.getElem_setIfInBounds_ne"])
        return (f"(show {self.gpr(i)}[{j}] = {self.g}[{j}] from by "
                f"simp (disch := decide +kernel) only [{terms}])")

    def local_eq(self, i, j):
        rhs = self.local(i, j)
        lhs = self.states[i][1] if j == 31 else f"{self.gpr(i)}[{j}]"
        return self._unchanged(i, j) or self._proof(i, lhs, rhs, rhs)

    def _offset(self, i, lhs, expr, chain):
        if (expr is None or expr.width != 64 or expr.stride or expr.source != "root"
                or not 0 <= expr.root <= 31):
            raise ValueError(f"unresolved static root at word {i}")
        rhs = f"{self._root((expr.root-1) % 32)} + BitVec.ofInt 64 ({expr.off})"
        return self._proof(i, lhs, rhs, chain)

    def _value(self, i, r):
        state = self.steps[i-1].after if i not in self.fields else self.steps[i].before
        return state.regs[r]

    def arg(self, i, j):
        return self._offset(i, f"{self.gpr(i)}[{j}]", self._value(i, j), self._chain(i, j))

    def immediate(self, i, j, width):
        """Project an immediate write through any later non-writing steps."""
        if i not in self.states or not 0 <= j < 31 or width not in (32, 64):
            raise ValueError("invalid immediate projection")
        for k in range(i-1, self.start-1, -1):
            row = self.rows[k]
            if j in writes(row):
                break
        else:
            raise ValueError("no immediate in this segment")
        if row.tag not in ("movz", "movn"):
            raise ValueError("register overwritten or nonconstant")
        sf, hw, imm, rd = row.fields
        if rd != j or hw >= (2 << sf):
            raise ValueError("invalid immediate write")
        value = imm << (16 * hw)
        if row.tag == "movn":
            value = ~value
        value %= 1 << min(width, 32 << sf)
        low = ".extractLsb' 0 32" if width == 32 else ""
        lhs = f"{self.gpr(i)}[{j}]{low}"
        rules = (*self.defs[i], "Fin.getElem_fin", "Vector.getElem_setIfInBounds", "↓reduceIte")
        # MOVZ/MOVN discard the old register file. Check the closed expression
        # only after definitional equality with the actual reached write.
        op = "MoveWideOp_Z" if row.tag == "movz" else "MoveWideOp_N"
        closed = (f"(CertiFFI.Card.Rules.Release.Export.KitL1.moveWideG .{op} "
                  f"⟨{sf}, {hw}, {imm}, {rd}⟩ (Vector.replicate 31 0#64)){low}")
        return (f"(show {lhs} = {value}#{width} from by "
                f"simp (disch := decide +kernel) only [{', '.join(rules)}] <;> "
                f"change {closed} = _ <;> decide +kernel)")

    def sp(self, i):
        return self._offset(i, self.states[i][1], self._value(i, 31), self._chain(i, 31))

    def reg(self, i, src, j):
        direct = self._unchanged(i, j) if src == j else None
        return direct or self._proof(i, f"{self.gpr(i)}[{j}]", self._root(src), self._chain(i, j))

    def address(self, i):
        access = self.steps[i].access
        if access is None:
            raise ValueError(f"no memory access at word {i}")
        field = ("hWr_" if access.write else "hRead_") + str(i)
        actual = tuple(_terms(self.fields[i][field]))[3]
        rn, _, _, d, _ = memory(self.rows[i])
        if d is None:
            raise ValueError(f"unresolved register offset at word {i}")
        base = self._chain(i, rn)
        chain = f"({base} + {d % (1 << 64)}#64)" if d else base
        return self._offset(i, actual, access.ea, chain)


def projections(rows, steps, snapshots, *, g="g", sp="sp"):
    return Projections(rows, steps, snapshots, g, sp)
