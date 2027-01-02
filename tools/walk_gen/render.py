# SPDX-License-Identifier: Apache-2.0
"""Generic Lean listing, facts, image, and loop-path emitters for walk_gen."""

from dataclasses import dataclass, field
from pathlib import Path
from typing import Dict, Tuple

from .encodings import POST_LOADS, require
from .paths import exit_parts, follow, loop_parts


@dataclass(frozen=True)
class Span:
    name: str
    symbol: str
    extent: int
    count: int
    module: str
    prefix: str
    reference: str


@dataclass(frozen=True)
class EmitConfig:
    ns: str
    import_prefix: str
    program_import: str = ""
    cut_import: str = ""
    references: Dict[str, Tuple[str, str]] = field(default_factory=dict)
    open_image_ns: Tuple[str, ...] = ()
    listing_import: str = "CertiFFI.Card.Walk.Listing"
    static_import: str = ""
    static_open: str = ""
    tworun_import: str = "CertiFFI.Card.Walk.TwoRunTable"


def module(ns: str, name: str, imports, body: str) -> str:
    return "\n".join([
        "/- SPDX-License-Identifier: Apache-2.0 -/", "module",
        *("public import " + m for m in imports), "",
        "@[expose] public noncomputable section", f"namespace {ns}.{name}",
        "open CertiFFI.Card.Walk.Listing",
        "set_option autoImplicit false", "set_option maxRecDepth 40000",
        "set_option maxHeartbeats 4000000", "", body.rstrip(), "",
        f"end {ns}.{name}", "end", "",
    ])


def cases(name: str, typ: str, values) -> str:
    if len(values) > 128:
        elems = ",\n  ".join(values)
        return (
            f"def {name}Arr : Array ({typ}) := #[\n  {elems}\n]\n\n"
            f"def {name} (i : Nat) : {typ} :=\n"
            f"  if h : i < {name}Arr.size then {name}Arr[i] else {values[-1]}\n"
        )
    return "\n".join([f"def {name} : Nat → {typ}",
                      *(f"  | {i} => {val}" for i, val in enumerate(values[:-1])),
                      f"  | _ => {values[-1]}", ""])


def operand(row) -> str:
    if row.tag == "brk":
        return f".more (.brk ⟨{row.fields[0]}⟩)"
    if not row.fields:
        return f".{row.tag}"
    args = ", ".join(map(str, row.fields))
    if row.tag not in ("jump", "bl"):
        args = "⟨" + args + "⟩"
    return f".{row.tag} {args}"


def flow(row) -> str:
    if row.flow == "jumpReg":
        return f".jumpReg {row.fields[0]}"
    if row.flow == "callReg":
        return f".callReg {row.fields[0]} {row.link}"
    if row.flow == "indirect":
        return f".indirect {row.fields[0]}"
    return "." + row.flow + "".join(f" ({i})" if i < 0 else f" {i}" for i in row.targets)


def render_data(cfg: EmitConfig, span: Span, pc: int, rows) -> str:
    body = [
        f"def entry : BitVec 64 := {pc:#x}#64",
        f"abbrev count : Nat := {len(rows)}", "",
        cases("words", "BitVec 32", [f"{r.word:#010x}#32" for r in rows]),
        cases("operands", "Op", [operand(r) for r in rows]),
        cases("successors", "Flow Int", [flow(r) for r in rows]),
        "def listing : Text := ⟨entry, count, words, operands, successors⟩",
    ]
    return module(cfg.ns, span.name, [cfg.listing_import], "\n".join(body))


def render_facts(cfg: EmitConfig, span: Span, rows) -> str:
    static_imp = cfg.static_import or (cfg.import_prefix + ".Static")
    imports = [cfg.import_prefix + "." + span.name, static_imp]
    body = (
        ([f"open {cfg.static_open}", ""] if cfg.static_open else []) + [
        "theorem checked : (List.range count).all (checks listing) = true := by decide +kernel",
        "",
        "theorem facts {i : Nat} (h : i < count) : StaticAt listing i := staticAt checked h",
    ])
    back = [i for i, row in enumerate(rows)
            if row.flow in ("jump", "branch") and 0 <= row.targets[0] <= i]
    body.extend(["", f"def backEdges : List Nat := {back}",
                 "theorem backEdges_eq : (List.range count).filter",
                 "    (fun i => (successors i).backEdge i) = backEdges := by decide +kernel"])
    if span.reference:
        ns, mod = cfg.references[span.name]
        imports.append(ns + "." + mod)
        ref = ns + "." + span.reference.split(".")[-1]
        body.extend(["", f"theorem agrees : ∀ i : Fin count, words i = {ref} i := by",
                     "  decide +kernel"])
    return module(cfg.ns, span.name, imports, "\n".join(body))


def render_image(cfg: EmitConfig, span: Span) -> str:
    size = span.count * 4
    imports = [cfg.import_prefix + "." + span.name, cfg.cut_import, cfg.program_import + "." + span.module]
    body = [
        *cfg.open_image_ns, "",
        "theorem image {r : LaunchRecord} {s : State} (h : ImageAt r s) :",
        "    Step.CodeImg (seeReset s) (r.base + entry) (4 * count) listing.byte := by",
        "  apply cutText (start := entry.toNat - Facts.load1Vaddr) h rfl (by decide)",
    ]
    for start in range(0, size, 64):
        piece = f"extractEq {span.prefix}{start} (by decide +kernel)"
        if size - start > 64:
            body.append(f"  refine joinExtract (m := 64) (n := {size-start-64}) ({piece}) ?_")
        else:
            body.append(f"  exact {piece}")
    return module(cfg.ns, span.name, imports, "\n".join(body))


def loop_text(name: str, front, body, tail, skip: bool = False) -> str:
    start, width, head = len(front), len(body), body[0]
    last, extra = tail[-1], len(tail) - 1
    end = start + len(tail)
    # A one-word tail keeps the original text. A longer tail adds the
    # rows after the loop, their case in the edge argument and three lemmas.
    # A tail that is not one run of rows is given by a table.
    table = tail != list(range(tail[0], tail[0] + len(tail)))
    after = str(last)
    over = final = tails = ""
    prefix = cases("initial", "Nat", [str(i) for i in front])
    if extra:
        offset = f"k - ({start} + {width} * n)"
        after = f"final ({offset})" if table else f"{tail[0]} + ({offset})"
        row = "final r" if table else f"{tail[0]} + r"
        close = "congr 1 <;> omega" if table else "omega"
        if table:
            prefix += "\n" + cases("final", "Nat", [str(i) for i in tail])
            arrive = f"""      rw [ite_eq_right (by omega),ite_eq_right (by omega),
        show 0 + ({start+extra} + {width} * n) - ({start} + {width} * n) = {extra} by omega]
      rfl"""
            reach = f"""  rw [ite_eq_right (by omega), ite_eq_right (by omega),
    show {start} + {width} * n + r - ({start} + {width} * n) = r by omega]"""
        else:
            arrive = """      rw [ite_eq_right (by omega),ite_eq_right (by omega)]
      omega"""
            reach = """  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  omega"""
        over = f"""      by_cases over : {start} + {width} * n ≤ i
      · refine ⟨i + {width} * 2 - {width} * n,by omega,?_,?_⟩ <;> unfold sidx <;>
          rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
            ite_eq_right (by omega)] <;> {close}
"""
        final = f"""    have stop : sidx n (0 + ({start+extra} + {width} * n)) = {last} := by
      unfold sidx
{arrive}
    unfold site
    rw [stop]
    exact done"""
        tails = f"""

theorem sidx_tail {{n r : Nat}} (hr : r < {extra+1}) :
    sidx n ({start} + {width} * n + r) = {row} := by
  unfold sidx
{reach}

theorem word_tail {{n r : Nat}} (hr : r < {extra+1}) :
    words (sidx n ({start} + {width} * n + r)) = words ({row}) := by
  rw [sidx_tail hr]

theorem pc_tail (base ret : BitVec 64) {{n r : Nat}} (hr : r < {extra+1}) :
    pcAt base ret n ({start} + {width} * n + r) = base + BitVec.ofNat 64 (4 * ({row})) := by
  unfold pcAt
  rw [ite_eq_left (by omega), sidx_tail hr]"""
    else:
        require(not skip, "a scan needs more than one word after the loop")
        final = f"""    simp only [Nat.zero_add,site,sidx,ite_eq_right (show ¬ {start} + {width} * n < {start} by omega),
      Nat.lt_irrefl,↓reduceIte]
    exact done"""
    if skip:
        tails += """

theorem skip : pathCheck (sites 0) = true := by decide +kernel

theorem every (n : Nat) : pathCheck (sites n) = true := by
  cases n with
  | zero => exact skip
  | succ m => exact follows (Nat.succ_pos m)"""
    return f"""namespace {name}

{prefix}
def sidx (n k : Nat) : Nat :=
  if k < {start} then initial k
  else if k < {start} + {width} * n then {head} + (k - {start}) % {width} else {after}

def pcAt (base ret : BitVec 64) (n k : Nat) :=
  if k < {width} * n + {end} then base + BitVec.ofNat 64 (4 * sidx n k) else ret

def site (n k : Nat) : Site := ⟨listing, sidx n k⟩

def sites (n : Nat) := chain (site n) 0 ({start+extra} + {width} * n)

theorem once : pathCheck (sites 1) = true := by decide +kernel

theorem twice : pathCheck (sites 2) = true := by decide +kernel

/-- The first two iterations exhibit every adjacent pair that can occur
for positive trip counts, including both choices at the latch. -/
theorem follows {{n : Nat}} (pos : 0 < n) : pathCheck (sites n) = true := by
  have edges : ∀ i : Fin {start+2*width+extra},
      (site 2 i.val).reaches (site 2 (i.val+1)) = true := by decide +kernel
  apply chain_checked
  · intro i _ hi
    have pick : ∃ j < {start+2*width+extra}, sidx n i = sidx 2 j ∧ sidx n (i+1) = sidx 2 (j+1) := by
      by_cases pre : i < {start}
      · refine ⟨i,by omega,?_,?_⟩
        · simp [sidx,pre]
        · by_cases a : i + 1 < {start}
          · simp [sidx,a]
          · simp only [sidx,ite_eq_right a,ite_eq_left (show i+1 < {start} + {width} * n by omega),
              ite_eq_left (show i+1 < {start} + {width} * 2 by omega)]
{over}      by_cases exit : i + 1 = {start} + {width} * n
      · refine ⟨{start+2*width-1},by omega,?_,?_⟩
        · unfold sidx
          rw [ite_eq_right pre, ite_eq_left (by omega), ite_eq_right (by decide), ite_eq_left (by decide)]
          omega
        · rw [exit]
          simp [sidx, show ¬ {start} + {width} * n < {start} by omega]
      let j := {start} + (i - {start}) % {width}
      have bounds : {start} ≤ j ∧ j + 1 < {start} + {width} * 2 := by unfold j; omega
      refine ⟨j,by omega,?_,?_⟩ <;> unfold sidx <;>
        rw [ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_right (by omega),ite_eq_left (by omega)] <;>
        unfold j <;> omega
    obtain ⟨j,hj,a,b⟩ := pick
    unfold site
    rw [a,b]
    exact edges ⟨j,hj⟩
  · have done : returnsViaLR ⟨listing,{last}⟩ = true := by decide +kernel
{final}

theorem back : Site.reaches ⟨listing, {body[-1]}⟩ ⟨listing, {head}⟩ = true := by decide +kernel

theorem sidx_body {{n j r : Nat}} (hj : j < n) (hr : r < {width}) :
    sidx n ({start} + {width} * j + r) = {head} + r := by
  unfold sidx
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  omega

theorem word_body {{n j r : Nat}} (hj : j < n) (hr : r < {width}) :
    words (sidx n ({start} + {width} * j + r)) = words ({head} + r) := by
  rw [sidx_body hj hr]

theorem pc_body (base ret : BitVec 64) {{n j r : Nat}} (hj : j < n) (hr : r < {width}) :
    pcAt base ret n ({start} + {width} * j + r) = base + BitVec.ofNat 64 (4 * ({head} + r)) := by
  unfold pcAt
  rw [ite_eq_left (by omega), sidx_body hj hr]{tails}

end {name}"""


def render_loop(data, choices, name: str) -> str:
    return loop_text(name, *loop_parts(data, choices))


def render_byte_loop(cfg: EmitConfig, name: str, data) -> str:
    """Every positive trip count and the writeback checks. A leading
    cbz is a length guard and also gets its zero-length exit."""
    guarded = data[1][0].tag == "cbz"
    post = [i for i, row in enumerate(data[1]) if row.tag in (*POST_LOADS, "strbPost")]
    require(post, f"no post-index access in {name}")
    parts = []
    if guarded:
        zero = follow({name: data}, data[0], (True,))
        seq = ", ".join(f"⟨listing, {i}⟩" for _, i in zero)
        parts.append(f"theorem zero : pathCheck [{seq}] = true := by decide +kernel")
    parts += [
        render_loop(data, (False,) if guarded else (), "Loop"),
        f"def postIndexed : List Nat := {post}\n"
        "theorem postIndexed_eq : (List.range count).filter\n"
        "    (fun i => (operands i).postIndexed) = postIndexed := by decide +kernel",
        "theorem separate {i : Nat} (h : i < count) : (operands i).writebackSeparate = true :=\n"
        "  (by decide +kernel : ∀ i : Fin count, (operands i).writebackSeparate = true) ⟨i, h⟩",
    ]
    return module(cfg.ns, name, [cfg.import_prefix + f".{name}Facts"], "\n\n".join(parts))


def render_scan(cfg: EmitConfig, name: str, data, choices, cycle, exits) -> str:
    """The exit before the loop and, for each way out, every number of passes."""
    rows = data[1]
    early = follow({name: data}, data[0], tuple(not c for c in choices))
    seq = ", ".join(f"⟨listing, {i}⟩" for _, i in early)
    parts = [f"theorem empty : pathCheck [{seq}] = true := by decide +kernel"]
    for label, leave in exits.items():
        front, body, tail = exit_parts(data, choices, cycle, leave)
        path = front + tail
        deciding = [i for i in path if rows[i].flow == "branch"]
        require(label == f"Exit{deciding[-1]}", f"misnamed exit {label}")
        parts.append(loop_text(label, front, body, tail, skip=True))
    return module(cfg.ns, name, [cfg.import_prefix + f".{name}Facts"], "\n\n".join(parts))
