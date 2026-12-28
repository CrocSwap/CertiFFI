# SPDX-License-Identifier: Apache-2.0
"""Restore and advance the loop-header registers from a returned call."""
from .equations import projections
from .loop import LoopGap
from .loop_progress import increase
from .loop_branch import emit_latch


def carriers(steps, loop):
    """Header values saved in nonvolatile registers by the entry sequence."""
    if not loop.head:
        raise LoopGap(0, "expected an initialized header")
    pre = steps[loop.head-1].after.regs
    return {j: e for j, e in enumerate(pre) if 19 <= j < 29 and e is not None
            and (e.root != j+1 or e.source != "root")}


def resume_registers(steps, loop, preserves):
    """Bind ret to the precise pre-link snapshot via prior.snap."""
    regs = carriers(steps, loop)
    if loop.counter.reg not in regs or not set(regs).union({31}) <= preserves:
        raise LoopGap(loop.head, "unpreserved loop register")
    lines = ["  have afterSP := ret.sp.trans (prior.snap.2.2.1.trans regs.sp)"]
    for j in regs:
        lines.append(f"  have saved{j} := (ret.callee {j} (by decide) (by decide)).trans"
                     f" (congrArg (fun v : Vector VA 31 => v[{j}]) prior.snap.2.1)")
        if j == loop.counter.reg and loop.count is None:
            lines.append(f"  have before{j} := (congrArg (fun x : VA => "
                         f"(BitVec.setWidth {loop.counter.width} x).toNat) saved{j}).trans regs.r{j}")
        else:
            lines.append(f"  have before{j} : g[{j}] = _ := saved{j}.trans regs.r{j}")
    return "\n".join(lines) + "\n"


def tail(rows, steps, snapshots, loop, *, taken, count, header):
    """Given before{r}, afterSP and a register-only block, check the branch.
    On a backedge, also bind nextRegs on the exact outgoing snapshot t.
    """
    c, end = loop.counter, loop.latch
    eq = projections(rows, steps, snapshots)
    if (eq.start != loop.calls[0]+1 or any(s.access for s in steps[eq.start:end])
            or eq.local(end, 31) != "sp"):
        raise LoopGap(end, "expected a register-only return segment")
    j = c.reg
    pre = f"before{j}"
    if loop.count is None:
        if (c.width, c.step, c.test) != (32, -1, eq.start) or c.test+1 != end:
            raise LoopGap(end, "expected a single W countdown update")
        counter = pre
    else:
        if (c.start, c.step) != (1, 1):
            raise LoopGap(c.test, "expected a unit one-based counter")
        bound = f"show g[{j}].toNat = 1 + 1 * i from by rw [{pre}, BitVec.toNat_ofNat]; omega"
        counter = increase(loop, eq, bound)
    proof = emit_latch(rows, loop, snapshots, taken=taken, count=count, counter=counter)
    if not taken:
        return proof
    parts = [f"  have nextRegs : {header} (i+1) t := by", "    constructor",
             f"    · exact {eq.local_eq(end,31)}.trans afterSP"]
    for r in carriers(steps, loop):
        if r == j and loop.count is None:
            x = "⟨" + ", ".join(map(str, rows[c.test].fields)) + "⟩"
            u = f"(snapRegs (pcAt base {c.test}) g sp 0#4)"
            term = f"""have step := (Loop.countdown32 (n := {count}) (i := i) {x} {u}
        inRange (by decide) (by decide +kernel) {pre}).1
      have updated : t.g[{j}] = BitVec.ofNat 64 ({count} - (i+1)) := by
        change (g.setIfInBounds {j} (IsaWitness.Release.Export.KitL1.addSubImmU true {x} {u}).1)[{j}] = _
        rw [Scalar.written _ (by decide) (by decide)]
        exact step
      have old : (BitVec.setWidth 32 g[{j}]).toNat = {count} - i := {pre}
      have limit := (BitVec.setWidth 32 g[{j}]).isLt
      rw [updated, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega"""
        elif r == j:
            term = f"""refine {eq.local_eq(end,r)}.trans ?_
      rw [{pre}]
      change BitVec.ofNat 64 (i+1) + BitVec.ofNat 64 1 = BitVec.ofNat 64 ((i+1)+1)
      exact (BitVec.ofNat_add ..).symm"""
        else:
            delta, stride = loop.delta(r, end)
            if delta != stride or stride < 0:
                raise LoopGap(end, "expected a nonnegative header displacement")
            if stride:
                term = (f"exact Loop.nextAddress (stride := {stride}) (i := i) "
                        f"before{r} {eq.local_eq(end,r)}")
            else:
                term = f"exact {eq.local_eq(end,r)}.trans before{r}"
        parts.append(f"    · {term}")
    return proof + "\n".join(parts) + "\n"
