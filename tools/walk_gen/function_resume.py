# SPDX-License-Identifier: Apache-2.0
"""Replay a straight memory block after a child, up to the next BL."""
import re

from .function_binding import block_loads
from .function_entry import active, require
from .function_spills import access, schedule
from .record_segments import _terms


def _updates(row):
    if row.tag in ("stp", "strU"):
        return ()
    if row.tag in ("ldrU", "ldp"):
        return access(row)[2]
    require(row.tag in ("addImm", "subImm", "orr", "movz", "andImm", "bic", "subShift", "andShift", "eorImm"),
            "unsupported resumption instruction")
    return (row.word & 31,)


def _preserve(rows, start, end, k, saved, reg=None):
    """Undo register updates at one fixed base or any live anchor."""
    text = ""
    for i in reversed(range(start, end)):
        updates = _updates(rows[i])
        if updates:
            text += f"    unfold b{k}_g_{i+1}\n"
        for dst in reversed(updates):
            require(dst < 31 and dst not in saved and dst != reg, "clobbered anchor")
            if reg is not None:
                proof = "(by decide) (by decide)"
            else:
                ne = "omega" if dst < 19 else "rintro rfl; exact nomatch hx"
                proof = f"(by omega) (by change {dst} ≠ i; {ne})"
            text += f"    rw [getElem_setIfInBounds_ne _ {proof}]\n"
    return text


def _window(plan, saved, row):
    rn, off, regs = access(row)
    size = 8 * len(regs)
    own = plan.depth - plan.spec.frame
    if rn == 31:
        require(0 <= off <= plan.spec.frame-size, "access outside caller frame")
        return rn, None, own + off, size
    args = {f"p{b.reg}": b for b in active(plan.spec) if b.reg is not None}
    buf = args.get(saved[rn][1]) if rn in saved else None
    require(buf and buf.active == "True" and buf.align % 8 == 0 and
            type(buf.size) is int and 0 <= off <= buf.size-size, "invalid live window")
    require(not row.tag.startswith("st") or buf.writable, "read-only live window")
    return rn, buf.reg, off, size


def _saved(plan, rows, fields, writes, k, snap):
    if not writes:
        return "", "live.saved"
    own = plan.depth - plan.spec.frame
    stores, saves, _, _ = schedule(plan, rows, fields)
    defs = [f"block{k}_out", *(f"b{k}_V_{i+1}" for i, *_ in writes),
            *(f"addr{i}" for i, *_ in writes)]
    text = f"""  have kept : Spills.Saved ({snap}).V (a.stack + {own}#64) s₀.regs.gpr := by
    simp only [{",".join(defs)}]
    constructor
"""
    for j in saves:
        pos, size = stores[j]
        at = own + pos
        text += f"""    · have slot : SpanAt P (a.stack + {own}#64 + {pos}#64) {size} 8 :=
        h.frame.subspan {at} (by decide) (by rw [BitVec.add_assoc]; rfl) (by decide) (by decide)
"""
        for i, root, off, n in reversed(writes):
            if root is None:
                require(off+n <= at or at+size <= off, "store overlaps live spill")
                sep = f"Apart.slices h.frame {off} {at}"
            else:
                sep = f"h.apart{root}.swap.subwindows h.span{root} h.frame {off} {at}"
            text += f"""      apply Spill.keep _ slot span{i}
        (by rw [BitVec.add_assoc]; exact {sep} (by decide) (by decide))
"""
        text += f"      exact live.saved.slot{j}\n"
    return text, "kept"


def resume_block(plan, block, rows, saved, fields, *, extended=False):
    """Emit through before : Held and return the ordered blockBind load arguments."""
    held, original = ("Extended", "(forget live)") if extended else ("Held", "live")
    k, start, end = block.idx, block.start, block.end
    require(k and start < end and rows[end].tag == "bl", "need a resumed BL block")
    ok, params = fields[k]
    own = plan.depth - plan.spec.frame
    vals = [n for n, _ in block_loads(rows, block)]
    require(vals == [n for n, _ in params], "inconsistent resumed loads")
    xs = " ".join(["base g sp fl V", *vals])
    snap = f"block{k}_out {xs}"
    text = """  let base := b
  let g := r.regs.gpr
  let sp := r.regs.SP_EL0
  let fl : Option (BitVec 4) := none
  let V := el0ReadByte? (seeReset r)
"""
    loads, writes, args = [], [], []
    addresses = ""
    def filled():
        return "".join(f"    unfold b{k}_V_{j+1}\n    apply Filled.patchAt\n"
                       for j, *_ in reversed(writes)) + "    exact live.mem.present\n"
    for i in range(start, end):
        row = rows[i]
        if not row.tag.startswith(("ld","st")):
            continue
        require(row.tag in ("ldrU","ldp","strU","stp"), "unsupported resumed access")
        rn, root, off, size = _window(plan, saved, row)
        ptr, span, writer = (("a.stack", "h.frame", "h.budget.write") if root is None
                             else (f"a.p{root}", f"h.span{root}", f"h.writeSlice{root}"))
        addr = f"({ptr} + {off}#64)"
        wr = row.tag.startswith("st")
        parts = list(_terms(ok[f"hWr_{i}" if wr else f"hRead_{i}"]))
        expr = parts[3].replace("LoadStore.", "IsaWitness.Forms.Impl.Forms.LoadStore.")
        text += f"  have span{i} : SpanAt P {addr} {size} 8 := {span}.subspan {off} (by decide) rfl (by decide) (by decide)\n"
        args.append(f"(by rw [addr{i}]; exact span{i})")
        if wr:
            text += f"  have w{i} := carryWrite ({writer} {off} {size} (by decide)) live.walk\n"
            if parts[0] == "WriteOK":
                args.append(f"(by rw [addr{i}]; exact w{i})")
            writes.append((i, root, off, size))
        else:
            # Shared block definitions take all parameters. A load only
            # observes patches made before it, so later values reduce away.
            view = re.sub(r"\b(?:lo|hi|d)_\d+\b", lambda m: m[0] if m[0] in loads else "0#64", parts[2])
            names = [f"d_{i}"] if size == 8 else [f"lo_{i}", f"hi_{i}"]
            packed = "packedBytes (n := 8)" if size == 8 else "pairBytes"
            text += f"  have f{i} : Filled P {view} := by\n" + filled()
            text += f"""  obtain ⟨{','.join(names)},bytes{i}⟩ := CT0Decode.{packed} (f := fun j =>
    {view} ({addr} + BitVec.ofNat 64 j)) (fun j hj => f{i} _ (span{i}.covers j hj))
"""
            loads.extend(names)
        addresses += f"  have addr{i} : {expr} = {addr} := by\n"
        if root is None:
            addresses += f"""    change r.regs.SP_EL0 + {off-own}#64 = _
    rw [live.sp, BitVec.add_assoc]
    rfl
"""
        else:
            addresses += "    rw [baseOf_gpr _ _ _ (by decide)]\n"
            addresses += _preserve(rows, start, i, k, saved, rn)
            addresses += f"    change r.regs.gpr[{rn}] + {off}#64 = _\n    rw [reg{rn} {original}]\n"
    require(args and loads == vals, "incomplete resumed access")
    text += addresses + f"  have ok : Block{k}Ok E r {xs} := by\n    constructor\n"
    for field, ty in ok.items():
        kind, i = field.split("_")
        if kind == "hSp":
            text += f"    · intro _; unfold sp; rw [live.sp]; exact h.budget.alignBits {own//16} (by decide)\n"
            continue
        if kind == "hRead":
            proof = f"⟨bytes{i},fun j hj => live.mem.normal _ (span{i}.covers j hj),span{i}.low⟩"
        elif kind == "hWr":
            proof = f"w{i}" + (".toWriteOK" if ty.startswith("WriteOK ") else "")
        else:
            require(kind == "hAl", "unsupported access guard")
            proof = f"beq_iff_eq.mpr span{i}.aligned"
        text += f"    · rw [addr{i}]; exact {proof}\n"
    text += f"""  obtain ⟨u,run,cur,out,log⟩ := seg{k}Body E good det r r {xs}
    (Live.code code) ok start ⟨.refl _,rfl,rfl,True.intro,fun _ _ => rfl⟩
    plan (fun _ => 8) (fun j hj => rows _ (by omega)) (fun _ _ => by decide) P
    """ + "\n    ".join(args) + f"""
  have snap : atSnap r ({snap}) u := out
  have fill : Filled P ({snap}).V := by
    simp only [block{k}_out]
""" + filled()
    keep, proof = _saved(plan, rows, fields, writes, k, snap)
    text += keep + f"""  have before : {held} P a s₀ u := by
    refine Persistent.Live.ofSnapshot h live.mem live.walk snap fill live.sp {proof} ?_
    intro i hi lo x hx
    simp only [block{k}_out]
"""
    text += _preserve(rows, start, end, k, saved) + "    exact live.regs i hi lo x hx\n"
    return text, " ".join(vals)
