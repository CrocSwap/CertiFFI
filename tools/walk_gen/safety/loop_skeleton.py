# SPDX-License-Identifier: Apache-2.0
"""Discover scalar loop control independently of the value invariant.

All locations are listing word indices. Trip counts are conditional on the
reported arithmetic and path obligations. This module never proves a run.
"""
from dataclasses import dataclass

from . import flags
from .transfer import memory, writes, writes_flags
from .loop_stop import REVERSED_ORDER, comparison, cursor_order


@dataclass(frozen=True)
class Cursor:
    word: int
    base: int
    index: int | None
    size: int
    write: bool
    stride: int
    displacement: int
    # Linear combination of header registers for this effective address.
    terms: tuple[tuple[int, int], ...]


@dataclass(frozen=True)
class Skeleton:
    head: int
    latches: tuple[int, ...]
    guard: int
    bypass: int
    test: int
    exit: int
    early: tuple[tuple[int, int], ...]
    kind: str
    counter: int
    step: int
    bound: int | None
    trips: str
    # Setup distance to the loop bound, before division by the absolute step.
    distance: tuple[int, tuple[tuple[int, int], ...]]
    cursors: tuple[Cursor, ...]
    comparison: int
    rotated: bool
    setup: tuple[int, ...]
    paths: tuple[tuple[int, ...], ...]
    obligations: tuple[str, ...]


class Unsupported(ValueError):
    """A gap, never an inferred zero-trip or a proof of unreachability."""


def _need(condition, why):
    if not condition:
        raise Unsupported(why)


def _reachable(graph, root, skip=None):
    seen, stack = set(), [root]
    while stack:
        i = stack.pop()
        if i != skip and i not in seen:
            seen.add(i)
            stack.extend(graph[i])
    return seen


def region(rows, entry=0):
    """Use a cyclic component's actual entry, even when it follows its latch."""
    graph = {}
    for i, row in enumerate(rows):
        _need(row is not None, f"missing decode at {i}")
        _need(row.flow in ("next", "branch", "jump") or row.tag == "ret",
              f"unresolved transfer at {i}")
        count = 0 if row.tag == "ret" else 2 if row.flow == "branch" else 1
        _need(len(row.targets) == count and
              (row.flow not in ("next", "branch") or row.targets[-1] == i+1),
              f"invalid edge layout at {i}")
        _need(all(0 <= t < len(rows) for t in row.targets), f"external edge at {i}")
        graph[i] = row.targets
    _need(entry in graph, "missing entry")
    live = _reachable(graph, entry)
    pred = {i: set() for i in live}
    for i in live:
        for dst in graph[i]:
            pred[dst].add(i)
    # Every nonempty cycle has a non-forward edge. A backwards jump to a
    # shared return block is not a loop unless the destination reaches it.
    components = set()
    for i in live:
        for j in graph[i]:
            if j <= i:
                forward = _reachable(graph, j)
                if i in forward:
                    components.add(frozenset(forward & _reachable(pred, j)))
    _need(len(components) == 1, f"expected one loop, found {len(components)}. {flags.UNROLLED}")
    region, = components
    heads = [i for i in region if i == entry or pred[i] - region]
    _need(len(heads) == 1, "irreducible loop with multiple entries")
    head, = heads
    exits = sorted((i, j) for i in region for j in graph[i] if j not in region)
    _need(1 <= len(exits) <= 2, "expected a bound exit and at most one early exit")
    paths, stack = [], [(head, ())]
    while stack:
        i, path = stack.pop()
        _need(i not in path, "nested cycle")
        path = path + (i,)
        for j in graph[i]:
            if j == head:
                paths.append(path)
            elif j in region:
                stack.append((j, path))
        _need(len(paths)+len(stack) <= 64, "too many distinct iteration paths")
    _need(set().union(*paths) == region, "uncovered cyclic instruction")
    # Only follow the unique path that can enter this component.
    setup, guards = [], []
    reaches = _reachable(pred, head)
    i = entry
    while i != head:
        setup.append(i)
        take = [j for j in graph[i] if j in reaches]
        _need(len(take) == 1, "multiple setup paths")
        if len(graph[i]) == 2:
            guards.append((i, next(j for j in graph[i] if j not in reaches)))
        i = take[0]
    if head == entry and len(graph[head]) == 2:
        guards.extend((a, b) for a, b in exits if a == head)
    return head, tuple(setup), tuple(sorted(paths)), guards, exits


def _region(rows, entry):
    head, setup, paths, guards, exits = region(rows, entry)
    _need(guards, "the tool cannot find a test before the loop that skips it when there is nothing to do. gcc -Os "
          "often puts this test at the top of the loop instead, and the tool can read that form only if the loop "
          "starts at the first instruction of the function. In that case try -O1 or -O2. A loop that always runs at "
          "least once, such as one with a fixed number of rounds, gets this message, too. If your function takes a "
          "count, check what it does if the count is 0")
    _need(len(guards) == 1 or all(rows[g].tag == "cbz" for g, _ in guards),
          "unresolved multiple entry guards")
    return head, setup, paths, guards, exits


# Each expression is a constant plus integer coefficients on incoming
# registers. Losing a source makes dependent addresses unknown.
def _reg(r):
    return (0, ((r, 1),))


def _add(x, y, factor=1):
    if x is None or y is None:
        return None
    terms = dict(x[1])
    for r, c in y[1]:
        terms[r] = terms.get(r, 0) + factor*c
    return x[0]+factor*y[0], tuple(sorted((r, c) for r, c in terms.items() if c))


def _walk(rows, path):
    regs = [_reg(r) for r in range(32)]
    accesses, units = [], {}
    flags = None
    for i in path:
        row = rows[i]
        t, f = row.tag, row.fields
        mem = memory(row)
        result = {}
        if mem:
            rn, size, lanes, d, wb = mem
            index = None
            if d is None:
                index, opt, shift = f[-5:-2]
                _need(opt in (3, 7), f"the address at word {i} takes a 32-bit index (UXTW or SXTW). Loops need a 64-bit index: "
                      "size_t or uint64_t in C, usize or u64 in Rust")
                idx = (0, ()) if index == 31 else regs[index]
                address = _add(regs[rn], idx, size if shift else 1)
            else:
                address = _add(regs[rn], (d, ()))
            _need(address is not None, f"the address at word {i} depends on a register that the tool cannot follow. "
                  "In a loop, addresses may only advance with an index or a pointer. Often this is a lookup in a table "
                  "with an index computed from the data, which is not supported in loops")
            accesses.append((i, rn, index, size*len(lanes), t.startswith("st"), address))
            if wb is not None:
                result[rn] = _add(regs[rn], (wb, ()))
        elif t in ("addImm", "subImm", "addsImm", "subsImm") and f[0]:
            _, rd, rn, imm, shift = f
            delta = (imm << (12*shift)) * (-1 if t.startswith("sub") else 1)
            result[rd] = _add(regs[rn], (delta, ()))
        elif t in ("addShift", "subShift") and f[:2] == (1, 0):
            _, _, rm, shift, rn, rd = f
            scale = (1 << shift) * (-1 if t == "subShift" else 1)
            if rn != 31 and rm != 31:
                if rm in units and regs[rn] == units[rm] and rd == rn and rm != rn:
                    # Conditional unit under a separately required nonzero fact.
                    result[rd] = _add(regs[rn], (scale, ()))
                else:
                    result[rd] = _add(regs[rn], regs[rm], scale)
        elif t == "ubfm" and f[0] and f[3] + 1 == f[2] and f[4] != 31:
            # LSL by an immediate, as in the byte length of an array.
            result[f[-1]] = _add((0, ()), regs[f[4]], 1 << (64 - f[2]))
        elif t == "orr" and f[:2] == (1, 0) and f[3:5] == (0, 31):
            result[f[-1]] = (0, ()) if f[2] == 31 else regs[f[2]]
        elif t == "movz":
            _need(f[1] < (2 << f[0]), "reserved immediate shift")
            result[f[-1]] = (f[2] << (16*f[1]), ())
        dest = writes(row)
        for r in dest:
            regs[r] = result.get(r)
            units.pop(r, None)
        if t == "csinc" and f[1:4] == (31, 0, 31) and flags is not None and f[-1] < 31:
            units[f[-1]] = flags
        if writes_flags(row):
            flags = regs[f[2]] if t == "subsImm" and f[:2] == (1, 31) and f[3] == 0 else None
    return regs, accesses


def _tested(rows, paths, k, r, bound, displacement):
    """Check the compared versions, including flags set before an update."""
    for path in paths:
        stop = path.index(k)
        op = rows[k]
        if op.tag == "subsImm" and op.fields[1] == r:
            stop += 1
        state, _ = _walk(rows, path[:stop])
        if state[r] != _add(_reg(r), (displacement, ())):
            return False
        if bound is not None and state[bound] != _reg(bound):
            return False
    return True


def _bound(rows, paths, exits, steps, fixed):
    for i, dst in exits:
        if not all(i in path for path in paths):
            continue
        tests = {comparison(rows, path, i) for path in paths}
        if len(tests) != 1 or None in tests:
            continue
        decision = tests.pop()
        k, a, b = decision.producer, decision.left, decision.right
        imm, sf, cond = decision.immediate, decision.width == 64, decision.condition
        if sf != 1 or a == 31 or b == 31:
            continue
        # Normalize to the condition for continuing around the loop.
        if rows[i].targets[0] == dst:
            cond ^= 1
        cond, a, b = cursor_order(cond, a, b)
        for r, other in ((a, b), (b, a)):
            if r not in steps or (other is not None and other not in fixed):
                continue
            delta = steps[r]
            if delta == -1 and other is None and (imm, cond) in ((0, 1), (1, 8)):
                offset = 0 if i == paths[0][0] or imm == 1 else -1
                if _tested(rows, paths, k, r, None, offset):
                    return i, dst, k, r, None, cond, offset
            if delta == -1 and other is None and (imm, cond) == (1, 12):
                if _tested(rows, paths, k, r, None, -1):
                    return i, dst, k, r, None, cond, -1
            if delta > 0 and other is not None and (cond == 1 or (cond == 3 and r == a)):
                for offset in ((delta, 0) if cond == 3 else (delta,)):
                    if _tested(rows, paths, k, r, other, offset):
                        return i, dst, k, r, other, cond, offset
    pointers = {memory(rows[i])[0] for path in paths for i in path if memory(rows[i])}
    down = [f"x{r} down by {-d}" for r, d in sorted(steps.items()) if d < -1 and r not in pointers]
    raise Unsupported("the tool cannot read the test that ends this loop. " + (
        f"The loop counts {' and '.join(down)}, which often is the number of bytes that remain. " if down else "") +
        "The tool reads a 64-bit index or pointer that moves up by a fixed step and is compared with an end in a "
        "register, or a count that goes down by one to 0. If the loop goes backward through an array and the order does "
        "not matter, go forward. If the index is a 32-bit type such as unsigned int, use size_t. If the number of "
        "rounds is fixed in the code, pass it as an argument. This is a limit of the tool, not a fault found in your "
        "function")


def discover(rows, entry=0):
    """Infer a conditional scalar skeleton. No ABI, model or symbol inputs."""
    head, setup, paths, guards, exits = _region(rows, entry)
    # A conditional unit is justified only on a positive iteration path.
    # It cannot seed the count or participate in the bypass predicate.
    _need(all(rows[i].tag != "csinc" for i in setup),
          "conditional setup value needs an independent proof")
    initial, _ = _walk(rows, setup)
    walks = [_walk(rows, path) for path in paths]
    fixed, steps = set(), {}
    for r in range(31):
        values = {out[r] for out, _ in walks}
        if len(values) == 1:
            v = values.pop()
            if v and v[1] == _reg(r)[1]:
                if v[0]:
                    steps[r] = v[0]
                else:
                    fixed.add(r)
    test, done, cmp, r, bound, cond, offset = _bound(rows, paths, exits, steps, fixed)
    # A bottom test can describe completed elements only when all their
    # accesses have already occurred. A header CBZ instead counts positive
    # body entries and is visited once more on termination.
    if test == head:
        _need(rows[test].tag == "cbz" and bound is None and test == guards[0][0],
              "unsupported test before the body")
    else:
        for path, (_, accesses) in zip(paths, walks):
            _need(all(path.index(i) < path.index(test) for i, *_ in accesses),
                  "termination test precedes a body access")
    cursors = {}
    for _, accesses in walks:
        for i, rn, idx, size, write, (d, terms) in accesses:
            _need(all(j in steps or j in fixed for j, _ in terms), f"unresolved index at {i}")
            stride = sum(steps.get(j, 0)*c for j, c in terms)
            cursor = Cursor(i, rn, idx, size, write, stride, d, terms)
            _need(cursors.setdefault(i, cursor) == cursor, f"path-dependent cursor at {i}")
    _need(any(c.stride for c in cursors.values()), "no advancing memory cursor")
    start = initial[r]
    _need(start is not None, "unknown induction origin")
    for c in cursors.values():
        _need(all(initial[j] is not None for j, _ in c.terms), f"unknown cursor seed at {c.word}")
    if bound is None:
        kind, length = "countdown", start
    else:
        end = initial[bound]
        _need(end is not None, "the tool cannot compute the end of this loop from the arguments. If the count is a "
              "32-bit type such as unsigned int or int, use size_t for the count and the index. If the function computes "
              "or loads the end itself, for example n / 4 or a minimum, pass the length or the end as an argument. This "
              "is a limit of the tool, not a fault found in your function")
        kind = "pointer-end" if any(c.base == r for c in cursors.values()) else "count-up"
        # The reversed operand order is established for end pointers only.
        _need(kind == "pointer-end" or rows[test].fields[-1] not in REVERSED_ORDER,
              "CMP limit, index with HI or LS is accepted only for an end pointer")
        length = _add(end, start, -1)
    obligations = ["prove no wrap, valid accesses and all path effects"]
    if any(rows[k].tag == "csinc" for path in paths for k in path):
        obligations.append("prove conditional unit on every positive iteration")
    if bound is None:
        trips = f"X{r}"
    else:
        trips = f"(X{bound} - X{r}) / {steps[r]}"
        obligations.append("prove ordered endpoints and exact divisibility")
    if bound is None and cond == 12:
        # The compare sees the updated countdown; the terminal value is one.
        length, trips = _add(start, (1, ()), -1), f"X{r} - 1"
        obligations.append("prove signed countdown starts in [1, 2^63)")
    if cond == 3 and offset == 0:
        _need(start == (1, ()) and steps[r] == 1, "unsupported unsigned upper test")
        length, trips = initial[bound], f"X{bound}"
    for guard, bypass in guards:
        prefix = setup if guard != head else (head,)
        pred = comparison(rows, prefix, guard)
        _need(pred, "unknown entry condition")
        k, a, b = pred.producer, pred.left, pred.right
        imm, sf, code = pred.immediate, pred.width == 64, pred.condition
        _need(a != 31 and b != 31 and (rows[k].tag != "subsImm" or rows[k].fields[1] == 31),
              "unsupported guard operands")
        _need(sf, "wrong guard width or polarity")
        before, _ = _walk(rows, prefix[:prefix.index(k)])
        left, right = before[a], before[b] if b is not None else (imm, ())
        bypass_code = code ^ int(rows[guard].targets[1] == bypass)
        if b is not None and kind == "pointer-end":
            bypass_code, left, right = cursor_order(bypass_code, left, right)
        if bypass_code == 2 and bound is not None:
            _need(left == start and right == initial[bound] and length != (0, ()),
                  "ordered bypass must compare the original cursor and limit")
            obligations.append("prove the bypass is exactly the empty ordered span")
            continue
        if b is None and (bypass_code, imm) in ((11, 1), (13, 0)):
            _need(left == length and length != (0, ()), "signed bypass uses a different count")
            obligations.append("prove the count lies in [0, 2^63)")
            continue
        _need(bypass_code == 0, "wrong guard width or polarity")
        guard_diff = _add(left, right, -1)
        _need(guard_diff and length != (0, ()) and
              (guard_diff in (length, _add((0, ()), length, -1)) or
               length == _add((0, ()), guard_diff, steps[r])),
              "zero-trip branch does not establish the loop bound")
    guard, bypass = guards[0]
    early = tuple(edge for edge in exits if edge != (test, done))
    if early:
        obligations.append("trip expression is an upper bound until the early exit is excluded")
    return Skeleton(head, tuple(sorted({path[-1] for path in paths})), guard, bypass,
                    test, done, early, kind, r, steps[r], bound, trips, length,
                    tuple(cursors[k] for k in sorted(cursors)), cmp,
                    any(k < head for path in paths for k in path), setup, paths,
                    tuple(obligations))
