# SPDX-License-Identifier: Apache-2.0
"""Footprint bindings at anchored block entries, independent of loop count.

A register view names a caller window, an affine displacement at entry and
facts identifying its address. The decoded operation supplies the immediate,
size and base register. Lean checks each actual address and store grant.
"""
from .program import program
from dataclasses import dataclass, replace
import re

from .ct0 import _camel_name
from .ct0_widths import width
from .encodings import require, signed
from .emit_block import render_blocks
from .render import EmitConfig, Span
from .record_segments import _terms


@dataclass(frozen=True)
class Window:
    pointer: str
    length: int | str
    alignment: int
    writable: bool = False
    guard: str = ""


@dataclass(frozen=True)
class View:
    window: str
    facts: tuple = ()
    index: str = ""
    stride: int = 1
    bias: int = 0


@dataclass(frozen=True)
class Binding:
    registers: dict
    arguments: str
    premises: str = ""
    initial: bool = False


def _memory(row):
    tag, fs = row.tag, row.fields
    require(tag in ("ldrU", "strU", "ldrbU", "strbU", "ldur", "ldrPost", "strPost",
                    "ldrbPost", "ldrhPost", "ldrsbPost", "ldrshPost", "ldrswPost", "strbPost", "ldp", "stp", "ldpPost", "stpPre", "stpPost"),
            f"unsupported region access {tag}")
    pair = tag.startswith(("ldp", "stp"))
    size = {"ldrhPost": 2, "ldrbPost": 1, "strbPost": 1, "ldrbU": 1, "strbU": 1,
            "ldrsbPost": 1, "ldrshPost": 2, "ldrswPost": 4}.get(tag, 8 if fs[0] else 4)
    if tag.endswith("Post"):
        imm = 0
    elif pair:
        imm = signed(fs[1], 7) * size
    elif tag == "ldur":
        imm = signed(fs[1], 9)
    else:
        imm = fs[-3] * size
    return fs[-2], imm, size * (2 if pair else 1)


def _slice(row, align, view, window):
    _, imm, size = _memory(row)
    off = view.bias + imm
    require(view.stride > 0 and (isinstance(window.length, str) or window.length >= off + size) and off >= 0, "outside window")
    require(width(row, align) == align and window.alignment % align == 0 and off % align == 0,
            "incompatible window alignment")
    if not view.index:
        return str(off), size, "by decide"
    require(view.stride % align == 0, "unaligned iterator")
    term = f"{view.stride} * ({view.index}) + {off}"
    dvd = f"Nat.dvd_add (Nat.dvd_trans (by decide : {align} ∣ {view.stride}) (Nat.dvd_mul_right _ _)) (by decide : {align} ∣ {off})"
    return term, size, dvd


def _access(row, align, field, view, window, defs):
    kind, _, _, addr, *_ = _terms(field)
    require(kind in ("WriteOK", "WriteNormalOK", "ReadOK"), "unknown permission")
    off, size, dvd = _slice(row, align, view, window)
    proof = "by decide" if not view.index and isinstance(window.length, int) else "by omega"
    # Keep the symbolic address opaque outside one equality, including for
    # writes that also require untagged normal memory on the entry anchor.
    facts = list(view.facts)
    if "baseOf" in addr:
        facts.append("baseOf")
        if _memory(row)[0] != 31:
            facts.append("read64")
    if _memory(row)[0] != 31:
        facts.extend(defs)
    immediate = re.search(r"LoadStore\.\w+\.offset \(⟨[^⟩]+⟩\)", addr)
    normalize = ""
    if immediate:
        delta = _memory(row)[1]
        val = f"(0#64 - {-delta}#64)" if delta < 0 else f"{delta}#64"
        normalize = f"rewrite (config := {{ transparency := .default }}) [show {immediate[0]} = {val} by decide +kernel] <;> "
    facts = ", ".join(facts)
    simplify = f"simp (disch := decide) [{facts}] <;> " if facts else ""
    finish = "(apply BitVec.eq_of_toNat_eq; simp <;> omega)"
    if immediate and delta < 0 and view.index:
        finish = f"(refine affineBack _ _ _ {-delta} ?_; omega)"
    eq = f"""by
      {simplify}{normalize}{finish}"""
    return addr, off, size, proof, eq, dvd, kind == "WriteOK"


def render_windows(plan, rows, fields, widths, functional, owner, windows, bindings, *, snapshot=False):
    # Snapshot mode gives the caller an explicit root. No permission is
    # ever inferred backwards from a reached state.
    anchor = "s₀" if snapshot else "c.s₀"
    initial = "c" if snapshot else "c.init"
    name = _camel_name(plan.spec.symbol)
    ns = program().function + ".CTKernel"
    require(len(rows) == len(widths), "width inventory mismatch")
    require(all(re.fullmatch(r"[A-Za-z_]\w*", key) for key in windows), "invalid window name")
    require(all(re.fullmatch(r"[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*", key)
                for key in (functional, owner)), "invalid module or namespace")
    text = f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import {functional}
public import {ns}.Gen.{name}RecordedWindows
public import {program().card}.Standalone.{name}IndexedRows

@[expose] public noncomputable section
namespace {owner}
open CertiFFI.Card Interrupt Walk.OpStep Walk.WordResult Walk.Region
open IsaWitness.Release.Export.Walk.WordResult (add64)
open {ns}.Gen.{name}Blocks {ns}.Gen.{name}RecordedBlocks
open {program().card}.Standalone.Indexed
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

structure RegionWindows (E : Env) (P : BitVec 64 → Prop) (c : Call) : Prop where
"""
    for key, win in windows.items():
        length = f"({win.length})" if isinstance(win.length, str) else str(win.length)
        guarded = f"({win.guard}) → " if win.guard else ""
        text += f"  {key} : {guarded}SpanAt P ({win.pointer}) {length} {win.alignment}\n"
        if win.writable:
            text += (f"  write_{key} : {guarded}∀ off size, off + size ≤ {length} → "
                     f"WriteNormalOK E {anchor} (({win.pointer}) + BitVec.ofNat 64 off) size\n")
    text += """
namespace RegionWindows
private theorem affineBack (p : BitVec 64) (x y d : Nat) (h : x = y + d) :
    p + BitVec.ofNat 64 x + (0#64 - BitVec.ofNat 64 d) = p + BitVec.ofNat 64 y := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

variable {E : Env} {base sp : BitVec 64} {P : BitVec 64 → Prop} {c : Call}
  {g : Vector (BitVec 64) 31} {fl : Option (BitVec 4)} {V : Walk.Bytes}
  (w : RegionWindows E P c)
include w
"""
    if snapshot:
        text = text.replace("(c : Call)", "(s₀ : State) (c : StateSnap)")
        text = text.replace("{c : Call}", "{s₀ : State} {c : StateSnap}")
        text = text.replace("RegionWindows E P c)", "RegionWindows E P s₀ c)")
    gen = ns + ".Gen"
    span = Span(name, plan.spec.symbol, len(rows)*4, len(rows), name+"Text", plan.spec.symbol, "")
    snapshots = render_blocks(EmitConfig(gen, gen), span, 0, rows)
    used = set()
    for b in plan.blocks:
        k = b.idx
        ok, params = fields[k]
        accesses = [(i, ok[key]) for i in range(b.start, b.end)
                    for key in (f"hRead_{i}", f"hWr_{i}") if key in ok]
        if not accesses:
            continue
        require(k in bindings, f"missing block binding {k}")
        bind = bindings[k]
        used.add(k)
        require(not bind.initial or b.start == 0, "initial snapshot after entry")
        state = " ".join(f"{initial}.{x}" for x in ("g", "sp", "fl", "V")) if bind.initial else "g sp fl V"
        text += f"""
theorem cover{k} {bind.premises} :
    Coverage{k} E P width{name} {anchor} base {state} {bind.arguments} := by
"""
        data = list(_terms(bind.arguments))
        require(len(data) == len(params), "load binding count mismatch")
        subst = {key: term for (key, _), term in zip(params, data)}
        terms, regs, advanced = [], set(), set()
        sp_delta, sp_defs = 0, []
        for i, field in accesses:
            reg, _, _ = _memory(rows[i])
            require(reg not in advanced, f"reused writeback base register {reg}")
            if reg != 31 and rows[i].tag.endswith(("Post", "Pre")):
                advanced.add(reg)
            regs.add(reg)
            require(reg in bind.registers, f"unknown pointer register {reg}")
            v = bind.registers[reg]
            if reg == 31:
                v = replace(v, bias=v.bias + sp_delta, facts=v.facts + tuple(sp_defs))
                if rows[i].tag in ("stpPre", "stpPost", "ldpPost"):
                    sp_delta += signed(rows[i].fields[1], 7) * 8
                    sp_defs.append(f"b{k}_sp_{i+1}")
                else:
                    require(not rows[i].tag.endswith("Post"), "unsupported SP writeback")
            require(v.window in windows, f"unknown window {v.window}")
            win = windows[v.window]
            defs = [f"b{k}_g_{j}" for j in range(b.start + 1, i + 1)
                    if f"def b{k}_g_{j} " in snapshots]
            addr, off, size, fit, eq, dvd, normal = _access(rows[i], widths[i], field, v, win, defs)
            addr = re.sub(r"\b\w+\b", lambda m: subst.get(m[0], m[0]), addr)
            if bind.initial:
                addr = re.sub(r"\b(g|sp|fl|V)\b", initial + r".\1", addr)
            text += f"""  have addr{i} : {addr} = ({win.pointer}) + BitVec.ofNat 64 ({off}) := {eq}
"""
            guard = " (by assumption)" if win.guard else ""
            src = f"(w.{v.window}{guard})" if guard else f"w.{v.window}"
            terms.append(f"{src}.subspan ({off}) (m := {size}) (d := {widths[i]}) ({fit}) addr{i} (by decide) ({dvd})")
            if normal:
                require(win.writable, f"missing store grant for {v.window}")
                terms.append(f"by rw [addr{i}]; exact w.write_{v.window}{guard} ({off}) {size} ({fit})")
        require(regs == set(bind.registers), "unused register binding")
        text += "  exact ⟨" + ",\n    ".join(terms) + "⟩\n"
    require(used == set(bindings), "unused block binding")
    return text + f"\nend RegionWindows\nend {owner}\nend\n"
