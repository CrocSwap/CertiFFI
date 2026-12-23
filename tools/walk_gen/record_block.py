# SPDX-License-Identifier: Apache-2.0
"""Join a recorded prefix and its flag-dependent transfer on the original anchor."""
from .program import program
import re

from .ct0 import _camel_name
from .emit_block import render_blocks
from .encodings import require
from .render import EmitConfig, Span, module


def _signature(blocks, key):
    token = f"theorem {key} "
    require(blocks.count(token) == 1, f"expected a single {key}")
    header, mark, _ = blocks.split(token)[1].partition(" := by\n")
    require(mark and header.count("Contract E ") == 1, f"bad signature {key}")
    return header.split(" :\n    Contract E ")


def _branch(block, rows, taken, calls, skip):
    idx = block.end - 1
    dest = block.branch_target if taken else block.end
    fields = "⟨" + ", ".join(str(x) for x in rows[idx].fields) + "⟩"
    method, equality = ("bcond", "bcond_taken_eq") if block.kind == "condBranch" else ("cbz", "cbz_taken_eq")
    code = "hCode.1" if calls else "hCode"
    next_mem = (f"(hCode.2 {dest} (by decide)).choose_spec" if calls
                else f"(hCode {dest} (by decide))")
    step = (f"simp only [↓reduceIte, pcAt]; exact {equality} base entry {idx} {dest} _ (by decide)"
            if taken else "simp only [Bool.false_eq_true, ↓reduceIte, pcAt]; bv_omega")
    guard = "rw [hCond]; "
    if block.kind == "jump":
        method, fields, guard = "jump", f"{rows[idx].fields[0]}#26", ""
        step = f"simp only [pcAt]; exact jump_taken_eq base entry {idx} {dest} {fields} (by decide)"
    single = block.start == idx
    start = "start snap" if single else "atY post"
    end = "edge,exit,out,last" if single else "run.append edge,exit,out,log.append last"
    return f"""  obtain ⟨t,edge,exit,out,last⟩ := Recorded.{method} (P := P) (s₀ := s₀)
    good det {fields} ({code} {idx} (by decide)) {next_mem}
    (placed {idx} (by decide)) (continues_of_ok (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hLow
    (by {guard}{step}) {start}
  exact ⟨{skip}t,{end}⟩"""


def emit_recorded_blocks(plan, rows, addr, records, *, windows_only=False, counted=False):
    """Match the BlockOk and output binders of the original functional blocks.

    The memory obligations come from the corresponding segment, never from
    an independently decoded listing. An isolated CBZ is recorded directly.
    """
    symbol = plan.spec.symbol
    name = _camel_name(symbol)
    ns = program().gen
    span = Span(name, symbol, 4 * len(rows), len(rows), name+"Text", symbol, "")
    blocks = render_blocks(EmitConfig(ns, ns), span, addr, rows)
    require(plan.returns == (len(rows)-1,) and all(b.end <= plan.returns[0] for b in plan.blocks),
            "recorded blocks require one final RET")
    skip = "" if counted else "_,"
    result = {}
    windows = []
    for b in plan.blocks:
        k = b.idx
        n = b.end - b.start - int(b.kind != "fall")
        if (not n and b.kind != "cbz") or b.kind not in ("fall", "condBranch", "cbz", "jump"):
            continue
        facts = []
        if n:
            rec = records[f"{name}Record{k}.lean"]
            key = f"theorem seg{k}Body "
            if windows_only and key not in rec:
                key = f"theorem seg{k} "
            require(rec.count(key) == 1, f"missing anchored segment {k}")
            header = rec.split(key)[1].split(" : ∃", 1)[0]
            facts = re.findall(r"^    \(((?:span|normal)\d+) : (.+)\)$", header, re.M)
            require(len(facts) == len(re.findall(r"\((?:span|normal)\d+ :", header)),
                    f"unrecognized footprint binder {k}")
        labels = " ".join("cover." + label for label, _ in facts)
        fields = "".join(f"  {label} : {expr}\n" for label, expr in facts)
        fields = re.sub(r"\ba\b", "s₀", fields)
        namespace = f" {name}Records" if n else ""
        body = f"""open {name} {name}Blocks{namespace}
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Entry CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms OSWitness.Machine
variable {{plan : AccessPlan}} {{P : BitVec 64 → Prop}}
"""
        for suffix in (("",) if b.kind in ("fall", "jump") else ("_taken", "_fall")):
            stem = f"block{k}{suffix}"
            args, conclusion = _signature(blocks, stem)
            match = re.search(rf"Block{k}Ok E s₀ ([\w ]+)\)", args)
            require(match, f"missing BlockOk arguments {k}")
            xs = match[1]
            extra = ""
            if facts:
                if suffix != "_fall":
                    binders = args.splitlines()[1].strip()
                    require(binders.startswith("(base :"), "missing symbolic binders")
                    windows.append(f"\nstructure Coverage{k} (E : Env) (P : BitVec 64 → Prop) "
                             f"(align : Nat → Nat) (s₀ : State)\n    {binders} : Prop where\n{fields}")
                extra = f"\n    (cover : Coverage{k} E P align s₀ {xs})"
            finish = (f"  exact ⟨{skip}y,run,atY,post,log⟩" if b.kind == "fall" else
                      _branch(b, rows, b.kind == "jump" or suffix == "_taken", bool(plan.calls), skip))
            prefix = f"""  obtain ⟨y,run,atY,post,log⟩ := seg{k}Body E good det s₀ x {xs}
    hCode hOk start snap plan align (fun j hj => placed ({b.start}+j) (by omega))
    positive P{(' ' + labels) if labels else ''}
""" if n else ""
            contract = f"RecordedContractN plan E P {b.end-b.start}" if counted else "RecordedContract plan E P"
            body += f"""
theorem {stem} {args}
    (align : Nat → Nat)
    (placed : ∀ i < {plan.returns[0]}, plan (pcAt base i) = some (operands i,align i))
    (positive : ∀ i < count, 0 < align i){extra} :
    {contract} {conclusion} := by
  intro x start snap
{prefix}{finish}
"""
        if windows_only:
            continue
        imports = ([f"{ns}.{name}Record{k}"] if n else []) + [f"{ns}.{name}RecordedWindows", "CertiFFI.Card.Entry.RecordedContract"]
        if counted:
            imports.append("CertiFFI.Card.Entry.RecordedCount")
        if b.kind != "fall":
            imports.append("CertiFFI.Card.Entry.RecordedBranch")
        result[f"{name}RecordedBlock{k}.lean"] = module(ns, name + "RecordedBlocks", imports, body)
    opens = f"""open {name}Blocks CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open CertiFFI.Card.Walk.OpStep CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms OSWitness.Machine
"""
    result[f"{name}RecordedWindows.lean"] = module(
        ns, name + "RecordedBlocks",
        [f"{ns}.{name}Blocks", "CertiFFI.Card.Entry.AccessSpan"], opens + "".join(windows))
    return result
