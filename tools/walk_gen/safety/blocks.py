# SPDX-License-Identifier: Apache-2.0
"""Discharge a straight-line recorded segment from checked effective addresses.

The block generator supplies the exact symbolic field expressions. Decoded
accesses choose the projections to try. Each projection is checked against
the corresponding block field and against the placed plan independently.
"""
from ..emit_block import _needs_concrete_entry_flags
from ..record_segments import _terms
from .assembly import _term
from .transfer import memory


def _relative(roots, expr, width, proof, actual):
    if (expr is None or expr.source != "root" or expr.width != 64 or expr.stride
            or expr.root not in roots):
        raise ValueError("unresolved static access origin")
    src = roots[expr.root]
    bias = src["size"] if expr.root == 0 else 0
    offset = bias + expr.off
    if offset < 0 or offset + width > src["size"]:
        raise ValueError("access outside allocation")
    if expr.root == 0:
        reg = _term(src["reg"])
    elif expr.root >= 32 and src["reg"] is None:
        reg = f"(BitVec.add_zero {_term(src['base'])}).symm"
    else:
        reg = f"({_term(src['reg'])}.trans (BitVec.add_zero _).symm)"
    value = (f"Assembly.atOffset (actual := {actual}) {bias} {offset} ({expr.off}) "
             f"{reg} {_term(proof)} (by decide)")
    return src, offset, value


def emit_block(rows, block, fields, steps, roots, *, address, sp, align,
               read=None, code="code", placed="placement.planAt",
               positive="placement.positive", at_pc="atPC", initial="init",
               source="s", anchor="s", env="E", good="good", det="det",
               plan="plan", scope="P"):
    """Emit tactics in a block namespace with base, g, sp, fl, V and load
    witnesses in scope. Output u, run, cur, snap, record and t. Callbacks
    address(i) and sp(i) prove the transfer equations before word i.
    read(i, view, addr, size, data) proves ReadOK on that exact byte view.
    The branch instruction, if any, is left for the control proof.
    """
    k, start = block.idx, block.start
    end = block.end - int(block.kind != "fall")
    if (not 0 <= start < end <= len(rows) or len(steps) < end
            or any(rows[i].flow != "next" for i in range(start, end))):
        raise ValueError("not a nonempty ordinary segment")
    if _needs_concrete_entry_flags(rows, start, block.end):
        raise ValueError("concrete incoming flags required")
    ok, params = fields
    xs = " ".join(["base g sp fl V", *(n for n, _ in params)])
    lines, proofs, extra = [], {}, []
    for i in range(start, end):
        access = steps[i].access
        wr, rd = f"hWr_{i}", f"hRead_{i}"
        if access is None:
            if wr in ok or rd in ok or memory(rows[i]) is not None:
                raise ValueError(f"missing transfer at word {i}")
            continue
        label = wr if access.write else rd
        if label not in ok:
            raise ValueError(f"missing block field {label}")
        kind, _, view, addr, size, *rest = _terms(ok[label])
        if kind not in ("WriteOK", "WriteNormalOK", "ReadOK") or (kind == "ReadOK") == access.write:
            raise ValueError(f"access kind mismatch at word {i}")
        src, off, eq = _relative(roots, access.ea, access.size, address(i), addr)
        span = _term(src["span"])
        lines += [f"  have addr{i} := {eq}",
                  f"  have span{i} : SpanAt {_term(scope)} {addr} {size} ({_term(align)} {i}) :=",
                  f"    {span}.subspan {off} (by decide) addr{i} (by decide) (by decide)"]
        extra.append(f"span{i}")
        if access.write:
            if src["write"] is None:
                raise ValueError(f"missing write permission at word {i}")
            grant = _term(src["write"]) + (".write" if access.ea.root == 0 else "")
            lines += [f"  have wr{i} : WriteNormalOK {_term(env)} {_term(anchor)} {addr} {size} := by",
                      f"    rw [addr{i}]; exact {grant} {off} {access.size} (by decide)"]
            proofs[wr] = f"wr{i}"
            if kind == "WriteOK":
                proofs[wr] += ".toWriteOK"
                extra.append(f"wr{i}")
        else:
            if read is None or len(rest) != 1:
                raise ValueError(f"missing byte view at word {i}")
            proofs[rd] = _term(read(i, view, addr, size, rest[0]))
        al, stack = f"hAl_{i}", f"hSp_{i}"
        if al in ok:
            parts = list(_terms(ok[al]))
            if len(parts) != 5 or parts[0] != "Mem.Store.isAligned" or parts[1] != addr:
                raise ValueError(f"unsupported alignment field at word {i}")
            proofs[al] = (f"beq_iff_eq.mpr ({span}.subspan (m := {size}) (d := {parts[2]}) "
                          f"{off} (by decide) addr{i} (by decide) (by decide)).aligned")
        if stack in ok:
            pred = ok[stack]
            guarded = pred.startswith("stackOK ")
            if guarded:
                _, actual, _ = _terms(pred)
            elif pred.startswith("(") and " != " in pred:
                actual = pred[1:].split(" != ", 1)[0]
            else:
                raise ValueError(f"unsupported stack check at word {i}")
            x = steps[i].before.sp
            if x is None or x.root != 0:
                raise ValueError(f"lost stack origin at word {i}")
            frame, slot, eqsp = _relative(roots, x, 0, sp(i), actual)
            if slot % 16:
                raise ValueError(f"misaligned stack at word {i}")
            lines.append(f"  have spAt{i} := {eqsp}")
            intro = "intro _; " if guarded else ""
            proofs[stack] = (f"by {intro}rw [spAt{i}]; exact "
                             f"{_term(frame['write'])}.alignBits {slot // 16} (by decide)")
    if set(ok) != set(proofs):
        raise ValueError(f"unresolved block fields: {sorted(set(ok) ^ set(proofs))}")
    lines.append(f"  have ok : Block{k}Ok {_term(env)} {_term(anchor)} {xs} := by")
    if ok:
        lines.append("    constructor")
        lines.extend(f"    · exact {proofs[label]}" for label in ok)
    else:
        lines.append("    exact ⟨trivial⟩")
    args = " ".join(map(_term, (env, good, det, anchor, source)))
    lines.extend([
        f"  obtain ⟨u,run,cur,snap,record⟩ := seg{k}Body {args} {xs}",
        f"    {_term(code)} ok {_term(at_pc)} {_term(initial)} {_term(plan)} {_term(align)}",
        f"    (fun j hj => {_term(placed)} ({start}+j) (Nat.lt_of_lt_of_le",
        f"      (Nat.add_lt_add_left hj {start}) (by decide))) {_term(positive)} {_term(scope)}",
    ])
    if extra:
        lines.append("    " + " ".join(extra))
    lines.extend([f"  let t := block{k}_out {xs}", f"  change atSnap {_term(anchor)} t u at snap"])
    return "\n".join(lines) + "\n"
