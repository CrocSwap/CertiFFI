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
            if row.tag in ("movz", "movn"):
                sf, hw, imm, _ = f
                if hw >= (2 << sf):
                    raise ValueError("invalid immediate write")
                n = imm << (16 * hw)
                return f"{(~n if row.tag == 'movn' else n) % (1 << (32 << sf))}#64"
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
                 "↓reduceIte", "Transfer.copyX", "IsaWitness.Release.Export.KitL1.addSubImmU_val64",
                 "IsaWitness.Release.Export.KitL1.op64U", "snapRegs")
        simp = f"simp (disch := decide +kernel) only [{', '.join(rules)}]"
        return (f"(show {lhs} = {rhs} from by "
                f"(try {simp}) <;> change {chain} = {rhs} <;> bv_omega)")

    def local(self, i, j):
        """The arithmetic expression relative to this block's input snapshot."""
        if not 0 <= j <= 31 or i not in self.states:
            raise ValueError("invalid local projection")
        return self._chain(i, j)

    def _skip(self, k, name):
        # A load may define two lanes and a writeback in one snapshot.
        access = memory(self.rows[k])
        if access and access[4] is None and 31 not in access[2]:
            # Stop at the preceding snapshot even if it too reduces to a write.
            skip = "Vector.getElem_setIfInBounds_ne (by decide) (by decide +kernel)"
            return f"rw [{name}, " + ", ".join([skip] * len(access[2])) + "]"
        if access:
            return f"simp (disch := decide +kernel) only [{name}, Vector.getElem_setIfInBounds_ne]"
        return f"rw [{name}, Vector.getElem_setIfInBounds_ne (by decide) (by decide +kernel)]"

    def _copy(self, i, j):
        """Follow register copies, ignoring opaque writes to unrelated registers."""
        if j == 31:
            return None
        r, lines = j, []
        copied = False
        for k in range(i-1, self.start-1, -1):
            if self.gpr(k+1) == self.gpr(k):
                continue
            row = self.rows[k]
            name = self.gpr(k+1).lstrip("(").split()[0]
            if r not in writes(row):
                lines.append(self._skip(k, name))
                continue
            f = row.fields
            if row.tag in ("movz", "movn"):
                origin = self.immediate(k+1, r, 64)
                if not lines:
                    return origin
                lines.append(f"exact {origin}")
                return (f"(show {self.gpr(i)}[{j}] = {self._chain(i,j)} from by "
                        + "; ".join(lines) + ")")
            if (row.tag == "addImm" and f[0] and f[2] == 31 and f[4] == 0
                    and self.states[k][1] == self.stack):
                lines.append(f"rw [{name}, Vector.getElem_setIfInBounds_self (by decide)]")
                lines.append(f"exact Transfer.addSP {self.gpr(k)} (pcAt base {k}) {self.stack} {r} {f[3]}")
                return (f"(show {self.gpr(i)}[{j}] = {self._chain(i,j)} from by "
                        + "; ".join(lines) + ")")
            if not (row.tag == "orr" and f[0] and f[1] == f[3] == 0 and f[4] == 31 and f[2] < 31):
                return None
            lines.append(f"rw [{name}, Vector.getElem_setIfInBounds (by decide), "
                         "ite_eq_left (by decide +kernel), Transfer.copyX _ _ _ (by decide)]")
            r = f[2]
            copied = True
        if not copied:
            return None
        lines[-1] += " <;> rfl"
        return (f"(show {self.gpr(i)}[{j}] = {self._root(r)} from by "
                + "; ".join(lines) + ")")

    def copy32(self, i, j, src):
        """Low word after a single register move at block entry."""
        if i != self.start + 1 or i not in self.states or not (0 <= j < 31 and 0 <= src < 31):
            raise ValueError("expected a one-step W copy")
        row = self.rows[self.start]
        if row.tag != "orr" or row.fields != (0, 0, src, 0, 31, j):
            raise ValueError("not a W register move")
        name = self.gpr(i).lstrip("(").split()[0]
        return (f"(show BitVec.setWidth 32 {self.gpr(i)}[{j}] = BitVec.setWidth 32 {self.g}[{src}] "
                f"from by rw [{name}, Vector.getElem_setIfInBounds (by decide), "
                "ite_eq_left (by decide +kernel), IsaWitness.Release.Export.Walk.copyW _ _ _ (by decide), "
                "BitVec.setWidth_setWidth_of_le _ (by decide)] <;> rfl)")

    def page(self, i, j, proof, addr):
        """Apply the placement witness at the last adjacent page and low pair."""
        if not 0 <= j < 31 or i not in self.states:
            raise ValueError("invalid page projection")
        tail = []
        for k in range(i-1, self.start-1, -1):
            if j in writes(self.rows[k]):
                break
            if self.gpr(k+1) != self.gpr(k):
                name = self.gpr(k+1).lstrip("(").split()[0]
                tail.append(self._skip(k, name))
        else:
            raise ValueError("missing address pair")
        add = self.rows[k]
        if (k <= self.start or add.tag != "addImm" or add.fields[:3] != (1,j,j)
                or add.fields[4] or self.rows[k-1].tag != "adrp"
                or self.rows[k-1].fields[-1] != j):
            raise ValueError("expected adjacent ADRP and same-register ADD")
        page, low = (self.gpr(t).lstrip("(").split()[0] for t in (k, k+1))
        g, sp = self.states[k-1][:2]
        tail += [f"rw [{low}, Vector.getElem_setIfInBounds_self (by decide)]",
                 f"apply ({proof}).finish {self.gpr(k)} {self.states[k][1]}",
                 f"rw [{page}, Vector.getElem_setIfInBounds (by decide), ite_eq_left (by decide +kernel)]",
                 f"exact ({proof}).machine {g} {sp}"]
        return f"(show {self.gpr(i)}[{j}] = {addr} from by " + "; ".join(tail) + ")"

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
        return self._unchanged(i, j) or self._copy(i, j) or self._proof(i, lhs, rhs, rhs)

    def _offset(self, i, lhs, expr, chain):
        if (expr is None or expr.width != 64 or expr.stride or expr.source != "root"
                or not 0 <= expr.root <= 31):
            raise ValueError(f"unresolved static root at word {i}")
        rhs = f"{self._root((expr.root-1) % 32)} + BitVec.ofInt 64 ({expr.off})"
        return self._proof(i, lhs, rhs, chain)

    def _value(self, i, r):
        state = self.steps[i-1].after if i not in self.fields else self.steps[i].before
        return state.regs[r]

    def _add_sub(self, i, j):
        """Expose the reaching ADD or SUB before reducing its input register file."""
        expr = self._value(i, j)
        if (j >= 31 or expr is None or expr.width != 64 or expr.stride or
                expr.source != "root" or not 0 <= expr.root <= 31):
            return None
        steps = []
        for k in range(i-1, self.start-1, -1):
            if self.gpr(k+1) == self.gpr(k):
                continue
            row = self.rows[k]
            name = self.gpr(k+1).lstrip("(").split()[0]
            if j not in writes(row):
                if memory(row):
                    return None
                steps.append(f"rw [{name}, Vector.getElem_setIfInBounds_ne (by decide) (by decide +kernel)]")
                continue
            if row.tag not in ("addImm", "subImm") or row.fields[0] != 1 or row.fields[4]:
                return None
            _, rd, rn, imm, _ = row.fields
            base = self.states[k][1] if rn == 31 else f"{self.gpr(k)}[{rn}]"
            steps.append(f"rw [{name}, Vector.getElem_setIfInBounds_self (by decide)]")
            if row.tag == "subImm":
                steps.append("rw [IsaWitness.Release.Export.KitL1.addSubImmU_val64 true _ _ rfl]")
                steps.append(f"change {base} - {imm}#64 = _")
            else:
                lemma = "Transfer.addSP" if rn == 31 else "Transfer.addImm"
                args = f"{rd} {imm}" if rn == 31 else f"{rd} {rn} {imm} (by decide)"
                steps.append(f"rw [{lemma} {self.gpr(k)} (pcAt base {k}) {self.states[k][1]} {args}]")
                steps.append(f"change {base} + {imm}#64 = _")
            if base != self.local(k, rn):
                source = self._add_sub(k, rn) or self.local_eq(k, rn)
                steps.append(f"rw [{source}] <;> bv_omega")
            else:
                steps.append("bv_omega")
            rhs = f"{self._root((expr.root-1) % 32)} + BitVec.ofInt 64 ({expr.off})"
            return (f"(show {self.gpr(i)}[{j}] = {rhs} from by "
                    + "; ".join(steps) + ")")
        return None

    def arg(self, i, j):
        added = self._add_sub(i, j)
        if added:
            return added
        lhs, expr, chain = f"{self.gpr(i)}[{j}]", self._value(i, j), self._chain(i, j)
        # A copied root with zero displacement needs the ORR result theorem
        # before solving the offset equality, just as in a local projection.
        if (expr and expr.source == "root" and expr.width == 64 and not expr.stride
                and not expr.off and 1 <= expr.root <= 31 and chain == self._root(expr.root-1)):
            copied = self._copy(i, j)
            if copied:
                return (f"(show {lhs} = {chain} + BitVec.ofInt 64 (0) from by "
                        f"rw [{copied}] <;> bv_omega)")
        return self._offset(i, lhs, expr, chain)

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
        # Skip unrelated writes before reducing the single reaching write.
        steps = [self._skip(t, self.gpr(t+1).lstrip("(").split()[0])
                 for t in range(i-1, k, -1) if self.gpr(t+1) != self.gpr(t)]
        name = self.gpr(k+1).lstrip("(").split()[0]
        steps.append(f"rw [{name}, Vector.getElem_setIfInBounds_self (by decide)]")
        # MOVZ/MOVN discard the old register file. Check the closed expression
        # only after definitional equality with the actual reached write.
        op = "MoveWideOp_Z" if row.tag == "movz" else "MoveWideOp_N"
        closed = (f"(IsaWitness.Release.Export.KitL1.moveWideG .{op} "
                  f"⟨{sf}, {hw}, {imm}, {rd}⟩ (Vector.replicate 31 0#64)){low}")
        return (f"(show {lhs} = {value}#{width} from by "
                + "; ".join(steps) + f" <;> change {closed} = _ <;> decide +kernel)")

    def sp(self, i):
        return self._offset(i, self.states[i][1], self._value(i, 31), self._chain(i, 31))

    def reg(self, i, src, j):
        direct = self._unchanged(i, j) if src == j else None
        if self._chain(i, j) == self._root(src):
            direct = direct or self._copy(i, j)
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
        if self.rows[i].tag.endswith("Post"):
            return self._offset(i, actual, access.ea, chain)
        ea = access.ea
        if (rn < 31 and ea and ea.width == 64 and ea.source == "root"
                and not ea.stride and ea.root == rn + 1 and ea.off == d):
            kept = self._unchanged(i, rn)
            if kept:
                add = f"(fun x : BitVec 64 => x + BitVec.ofInt 64 ({d}))"
                return (f"(show {actual} = {self.g}[{rn}] + BitVec.ofInt 64 ({d}) "
                        f"from congrArg {add} {kept})")
        if rn == 31 and self.gpr(i) != self.g:
            # Reduce the SP selection before simplifying the register file.
            sp = self.states[i][1]
            addr = f"({sp} + {d % (1 << 64)}#64)"
            proof = self._offset(i, addr, access.ea, chain if d else f"({base} + 0#64)")
            return f"(Eq.trans (show {actual} = {addr} from rfl) {proof})"
        return self._offset(i, actual, access.ea, chain)


def projections(rows, steps, snapshots, *, g="g", sp="sp"):
    return Projections(rows, steps, snapshots, g, sp)
