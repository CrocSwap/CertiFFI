# SPDX-License-Identifier: Apache-2.0
"""Static CFG path follower and loop decomposer for walk_gen."""

from .encodings import require


def follow(blocks, start, decisions):
    """Follow one finite static path. Reject holes, ambiguous PCs and leftover choices."""
    by_pc = {}
    for name, (base, rows) in blocks.items():
        for i, row in enumerate(rows):
            addr = base + 4 * i
            require(addr not in by_pc, "overlapping listings")
            by_pc[addr] = name, i, row, base
    path, used, pc = [], 0, start
    links = []
    seen = set()
    while True:
        require(pc in by_pc, f"edge leaves selected listings at {pc:#x}")
        name, i, row, base = by_pc[pc]
        require((pc, used, tuple(links)) not in seen, f"unbounded path at {name}[{i}]")
        seen.add((pc, used, tuple(links)))
        path.append((name, i))
        if row.flow == "indirect":
            require(row.fields == (30,), f"expected LR return at {name}[{i}]")
            if links:
                pc = links.pop()
                continue
            require(used == len(decisions), "unused branch decisions")
            return path
        which = 0
        if row.flow == "branch":
            require(used < len(decisions), f"missing decision at {name}[{i}]")
            which = 0 if decisions[used] else 1
            used += 1
        if row.flow == "call":
            link = base + 4 * row.targets[1]
            require(link not in links, f"recursive call at {name}[{i}]")
            links.append(link)
        pc = base + 4 * row.targets[which]


def loop_parts(data, choices):
    entry, rows = data
    blocks = {"loop": data}

    def trace(decisions):
        return [i for _, i in follow(blocks, entry, decisions)]

    once = trace((*choices, False))
    twice = trace((*choices, True, False))
    backs = [i for i in once if rows[i].flow == "branch" and rows[i].targets[0] <= i]
    require(len(backs) == 1, "expected one loop on path")
    latch, = backs
    head = rows[latch].targets[0]
    front = once[:once.index(head)]
    body = list(range(head, latch + 1))
    tail = once[once.index(latch) + 1:]
    require(front and tail and once == front + body + tail
            and twice == front + body * 2 + tail
            and tail == list(range(tail[0], tail[0] + len(tail))), "unexpected loop shape")
    return front, body, tail


def exit_parts(data, choices, cycle, leave):
    """Split a scan path into front, body and tail from zero, one and two passes."""
    entry, rows = data
    blocks = {"loop": data}
    zero, once, twice = ([i for _, i in follow(blocks, entry, (*choices, *cycle * n, *leave))]
                         for n in range(3))
    latches = {i for i in once if rows[i].flow == "branch" and rows[i].targets[0] <= i}
    require(len(latches) == 1, "expected one loop on path")
    latch, = latches
    body = list(range(rows[latch].targets[0], latch + 1))
    width = len(body)
    starts = [k for k in range(len(once) - width + 1) if once[k:k+width] == body]
    require(starts, "unexpected scan shape")
    front, tail = once[:starts[0]], once[starts[0]+width:]
    require(front and tail and zero == front + tail and twice == front + body * 2 + tail
            and front[-1] == latch, "unexpected scan shape")
    return front, body, tail
