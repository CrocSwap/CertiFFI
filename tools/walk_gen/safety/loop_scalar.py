# SPDX-License-Identifier: Apache-2.0
"""Prove register-only scalar expressions by following the actual block writes."""
from .assembly import _term
from .loop import LoopGap
from .transfer import writes


def _definition(expr):
    return expr.lstrip("(").split()[0]


def _rhs(row, i, sp):
    f = row.fields
    if row.tag in ("eorShift", "bic") and f[:2] == (1, 0) and f[3] == 0:
        _, _, rm, _, rn, rd = f
        op, lemma = ("^^^", "xorX") if row.tag == "eorShift" else ("&&& ~~~", "bicX")
        return ((rn, rm), lambda x, y: f"({x} {op} {y})",
                f"Scalar.{lemma} _ {rm} {rn} {rd} (by decide) (by decide)")
    if row.tag in ("subImm", "addImm") and f[0] == 1 and f[4] == 0:
        _, rd, rn, imm, _ = f
        op, lemma = ("-", "Scalar.subX") if row.tag == "subImm" else ("+", "Transfer.addImm")
        return ((rn,), lambda x: f"({x} {op} {imm}#64)",
                f"{lemma} _ (pcAt base {i}) {sp} {rd} {rn} {imm} (by decide)")
    if row.tag == "ubfm" and f[:2] == (1, 1) and f[3] == 63:
        _, _, shift, _, rn, rd = f
        return ((rn,), lambda x: f"({x} >>> {shift})",
                f"Scalar.lsrX _ {rn} {rd} {shift} _ _ (by decide) ?_ ?_")
    raise LoopGap(i, f"unsupported scalar dependency {row.tag}")


def emit_value(rows, snapshots, reg, *, inputs, name="scalar"):
    """Return tactics and the scalar expression on the supplied input values.

    inputs maps each live source to (expression, equality on the initial g).
    Each local equality uses a single setIfInBounds reduction. Opaque writes
    to unrelated registers are skipped only after checking their destination.
    """
    if not snapshots or not name.isidentifier() or not 0 <= reg < 31:
        raise ValueError("invalid scalar projection")
    start = snapshots[0][0]
    for i, (word, _, pre, post) in enumerate(snapshots, start):
        if (i != word or not 0 <= i < len(rows) or rows[i].flow != "next"
                or len(pre) != 4 or len(post) != 4
                or (i > start and snapshots[i-start-1][3] != pre)):
            raise LoopGap(i, "discontinuous scalar block")
    end = start + len(snapshots)
    cache, lines = {}, []

    def visit(k, r):
        if (k, r) in cache:
            return cache[k, r]
        if not 0 <= r < 31:
            raise LoopGap(k, "expected a scalar register")
        if k == start:
            if r not in inputs:
                raise LoopGap(k, f"missing live scalar X{r}", "missing evidence")
            value, proof = inputs[r]
            return _term(value), _term(proof)
        i, _, pre, post = snapshots[k-start-1]
        changed = r in writes(rows[i])
        if pre[0] == post[0]:
            if changed:
                raise LoopGap(i, "missing snapshot write", "contradiction")
            return visit(i, r)
        label = f"{name}At{k}X{r}"
        lhs = f"{post[0]}[{r}]"
        if changed:
            regs, compute, lemma = _rhs(rows[i], i, pre[1])
            deps = [visit(i, src) for src in regs]
            expr = compute(*(v for v, _ in deps))
            local = compute(*(f"{pre[0]}[{src}]" for src in regs))
            eqs = ", ".join(dict.fromkeys(p for _, p in deps))
            if rows[i].tag == "ubfm":
                # Match the actual block masks before solving either equality.
                body = ["    rw [Scalar.written _ (by decide) (by decide)]",
                        f"    refine ({lemma}).trans ?_",
                        "    · apply BitVec.eq_of_toNat_eq; decide +kernel",
                        "    · apply BitVec.eq_of_toNat_eq; decide +kernel",
                        f"    · change {local} = _", f"      rw [{eqs}]"]
            else:
                body = [f"    rw [Scalar.written _ (by decide) (by decide), {lemma}]",
                        f"    change {local} = _", f"    rw [{eqs}]"]
        else:
            expr, proof = visit(i, r)
            body = ["    rw [Scalar.kept _ (by decide) (by decide)]",
                    f"    exact {proof}"]
        lines.extend([f"  have {label} : {lhs} = {expr} := by",
                      f"    unfold {_definition(post[0])}", *body])
        cache[k, r] = expr, label
        return expr, label

    expr, proof = visit(end, reg)
    lines.append(f"  have {name} : {snapshots[-1][3][0]}[{reg}] = {expr} := {proof}")
    return "\n".join(lines) + "\n", expr
