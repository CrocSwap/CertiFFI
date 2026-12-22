# SPDX-License-Identifier: Apache-2.0
"""Infer all store footprints from functional permissions at the same anchor."""
from .program import program
import re

from .ct0_route import written
from .function_entry import lean_header, _camel_name, require
from .record_segments import _terms
from .region_windows import _memory


def _pair_grant(row, d, i, ok, block, rows):
    """An unchanged general register can address signed-offset load pairs."""
    reg, off, size = _memory(row)
    require(reg != 31 and d in (1, 4, 8) and off % d == 0 and d <= size // 2, "bad pair alignment")
    addr = tuple(_terms(ok[f"hRead_{i}"]))[3]
    require(addr.startswith("(baseOf ") and " + LoadStore.LdpOffset.offset " in addr, "bad pair address")
    regs = tuple(_terms(addr[1:-1]))[1]
    delta = f" - {-off}#64" if off < 0 else f" + {off}#64"
    base = f"g[{reg}]{delta}"
    steps = []
    for j in reversed(range(block.start, i)):
        dest = written(rows[j])
        require(reg not in dest, "changed pair base")
        if dest:
            steps.append(f"unfold b{block.idx}_g_{j+1}")
            steps.extend(["rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]"] * len(dest))
    imm = f"(-{abs(off)}#64)" if off < 0 else f"{off}#64"
    finish = "all_goals rw [BitVec.sub_eq_add_neg]" if off < 0 else "all_goals rfl"
    eq = "\n        ".join([f"change {regs}[{reg}] + {imm} = _", *steps, finish])
    proof = f"""by
      have eq : {addr} = {base} := by
        {eq}
      rw [eq]
      exact read{i}"""
    return f"(read{i} : SpanAt P ({base}) {size} {d})", [(f"span{i}", proof)]


def _grant(row, d, i, ok, frame, block=None, rows=None):
    reg, off, size = _memory(row)
    if f"hWr_{i}" in ok:
        kind = next(_terms(ok[f"hWr_{i}"]))
        require(kind in ("WriteOK", "WriteNormalOK"), "unknown store permission")
        normal = kind == "WriteNormalOK"
        perm = f"ok.hWr_{i}" + (".toWriteOK" if normal else "")
        if d == 1:
            al = "(Nat.mod_one _)"
        else:
            require(f"hAl_{i}" in ok, "missing store alignment")
            al = f"(beq_iff_eq.mp ok.hAl_{i})"
        fields = [(f"span{i}", f"stores.span (d := {d}) {perm} {al}")]
        if not normal:
            fields.append((f"normal{i}", f"stores.write {perm}"))
        return "", fields
    if reg == 31:
        require(0 <= off and off + size <= frame and 16 % d == off % d == 0, "bad frame slice")
        return f"(frame : SpanAt P sp {frame} 16)", [
            (f"span{i}", f"frame.subspan {off} (m := {size}) (d := {d}) (by decide) rfl (by decide) (by decide)")]
    # The equality with the block-entry register is checked by Lean. A
    # changed pointer must have a separately justified binding.
    if row.tag == "ldp" and block is not None:
        return _pair_grant(row, d, i, ok, block, rows)
    if row.tag == "ldrU":
        require(d in (1, 4, 8) and d <= size and off % d == 0, "bad load alignment")
        arg = f"(read{i} : SpanAt P (g[{reg}] + BitVec.ofNat 64 {off}) {size} {d})"
        return arg, [(f"span{i}", f"read{i}")]
    require(off == 0 and size == d == 1, "expected byte cursor")
    defs = list(dict.fromkeys(re.findall(r"\bb\d+_g_\d+\b", ok[f"hRead_{i}"])))
    facts = ", ".join(["baseOf", "CertiFFI.Card.Rules.Release.Export.KitL1.rd64G", *defs])
    proof = f"by change SpanAt P _ 1 1; simpa (disch := decide) [{facts}] using read{i}"
    return f"(read{i} : SpanAt P g[{reg}] 1 1)", [(f"span{i}", proof)]


def emit_store_coverage(plan, rows, fields, widths, windows):
    name = _camel_name(plan.spec.symbol)
    ns = f"{program().gen}.{name}RecordedBlocks"
    require(len(rows) == len(widths), "width mismatch")
    text = lean_header().replace(program().card + ".WindowFacts", "CertiFFI.Card.Entry.StoreCoverage\n" +
                          f"public import {program().gen}.{name}RecordedWindows\n" +
                          f"public import {program().card}.Standalone.{name}IndexedRows")
    if any(row.tag == "ldp" and _memory(row)[0] != 31 for row in rows):
        text = text.replace("@[expose]", f"public import {program().kernel}.EC.BlockGlue\n\n@[expose]")
        text += f"open {program().kernel}.EC (getElem_setIfInBounds_ne)\n"
    text += f"""
namespace {ns}
open CertiFFI.Card.Entry {name}Blocks {program().card}.Standalone.Indexed
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
variable {{E : Env}} {{P : BitVec 64 → Prop}} {{s₀ : State}}
"""
    seen = set()
    for block in plan.blocks:
        k = block.idx
        ok, params = fields[k]
        extra, grants = [], []
        for i in range(block.start, block.end):
            if f"hWr_{i}" not in ok and f"hRead_{i}" not in ok:
                continue
            arg, terms = _grant(rows[i], widths[i], i, ok, plan.spec.frame, block, rows)
            if arg and arg not in extra:
                extra.append(arg)
            grants.extend(terms)
        if not grants:
            continue
        seen.add(k)
        raw = windows.partition(f"structure Coverage{k} ")[2].split("\n\n", 1)[0]
        require(re.findall(r"^  ((?:normal|span)\d+) :", raw, re.M) ==
                [label for label, _ in grants], "coverage inventory mismatch")
        variables = "".join(f" {{{x} : {ty}}}" for x, ty in params)
        args = " ".join(["base g sp fl V"] + [x for x, _ in params])
        binders = "".join("\n    " + arg for arg in extra)
        vals = ",\n    ".join(term for _, term in grants)
        text += f"""
theorem Coverage{k}.ofAccess {{base sp : BitVec 64}} {{g : Vector (BitVec 64) 31}}
    {{fl : Option (BitVec 4)}} {{V : Bytes}}{variables}
    (stores : StoreCoverage E P s₀) (ok : Block{k}Ok E s₀ {args}){binders} :
    Coverage{k} E P width{name} s₀ {args} :=
  ⟨{vals}⟩
"""
    require(seen == set(map(int, re.findall(r"^structure Coverage(\d+) ", windows, re.M))),
            "unmatched coverage block")
    return text + f"\nend {ns}\nend\n"
