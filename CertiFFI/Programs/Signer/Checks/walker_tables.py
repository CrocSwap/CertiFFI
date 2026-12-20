# SPDX-License-Identifier: Apache-2.0
"""Static walker listings from verified ELF bytes. Lean checks every row and edge."""

from dataclasses import dataclass
from pathlib import Path

from seal_program import selection
from seal_steps import IMM, INDEXED, MASK, PAIR, REL, SHIFT, UNSIGNED, WIDE
from sites import ALLOC, FREE, ISC, LTB, function, require

# Architectural encodings only. The field order is that of the matching
# IsaWitness Fields constructor. No image words enter this registry.
SF, RN, RT = (31, 1), (5, 5), (0, 5)
SMALL = [(10, 12), RN, RT]
COMPARE = [SF, (5, 19), RT]
INDEX = [(12, 9), RN, RT]
RULES = (
    ("ldp", 0x29400000, PAIR),
    ("ldpPost", 0x28C00000, PAIR),
    ("stp", 0x29000000, PAIR),
    ("stpPre", 0x29800000, PAIR),
    ("orn", 0x2A200000, SHIFT),
    ("bic", 0x0A200000, SHIFT),
    ("andShift", 0x0A000000, SHIFT),
    ("orr", 0x2A000000, SHIFT),
    ("subShift", 0x4B000000, SHIFT),
    ("subsShift", 0x6B000000, SHIFT),
    ("addShift", 0x0B000000, SHIFT),
    ("ubfm", 0x53000000, MASK),
    ("andsImm", 0x72000000, MASK),
    ("andImm", 0x12000000, MASK),
    ("ret", 0xD65F0000, [RN]),
    ("condBranch", 0x54000000, [(5, 19), (0, 4)]),
    ("strU", 0xB9000000, UNSIGNED),
    ("ldrU", 0xB9400000, UNSIGNED),
    ("ldrhU", 0x79400000, SMALL),
    ("strhU", 0x79000000, SMALL),
    ("ldrbU", 0x39400000, SMALL),
    ("strbU", 0x39000000, SMALL),
    ("ldrbPost", 0x38400400, INDEX),
    ("strbPost", 0x38000400, INDEX),
    ("ldrReg", 0xB8600800, INDEXED),
    ("addImm", 0x11000000, IMM),
    ("subsImm", 0x71000000, IMM),
    ("subImm", 0x51000000, IMM),
    ("movz", 0x52800000, WIDE),
    ("bl", 0x94000000, [(0, 26)]),
    ("jump", 0x14000000, [(0, 26)]),
    ("adrp", 0x90000000, REL),
    ("csinc", 0x1A800400, [SF, (16, 5), (12, 4), RN, RT]),
    ("cbz", 0x34000000, COMPARE),
    ("cbnz", 0x35000000, COMPARE),
    ("mrs", 0xD5300000, [(19, 1), (16, 3), (12, 4), (8, 4), (5, 3), RT]),
)


def opcode_mask(layout):
    mask = (1 << 32) - 1
    for start, size in layout:
        bits = ((1 << size) - 1) << start
        require(size > 0 and mask & bits == bits, "overlapping or invalid field")
        mask ^= bits
    return mask


ENCODINGS = tuple((name, base, opcode_mask(layout), layout)
                  for name, base, layout in RULES)


@dataclass(frozen=True)
class Row:
    word: int
    tag: str
    fields: tuple
    flow: str
    # Word indices relative to this listing. Out-of-range edges remain
    # signed, including branches into another function or a cold suffix.
    targets: tuple


def signed(x, bits):
    return x - (1 << bits) if x >> (bits - 1) else x


def edges(i, tag, fields):
    if tag == "ret":
        return "indirect", ()
    if tag in ("jump", "bl"):
        target = i + signed(fields[0], 26)
        return ("call", (target, i + 1)) if tag == "bl" else ("jump", (target,))
    if tag in ("cbz", "cbnz", "condBranch"):
        disp = fields[0 if tag == "condBranch" else 1]
        return "branch", (i + signed(disp, 19), i + 1)
    return "next", (i + 1,)


def decode(symbol, i, word):
    where = f"{symbol}[{i}] {word:#010x}"
    hits = [(tag, base, layout) for tag, base, mask, layout in ENCODINGS
            if word & mask == base]
    require(0 <= word < 1 << 32 and len(hits) == 1,
            f"unsupported or ambiguous walker form at {where}")
    tag, base, layout = hits[0]
    fields = tuple((word >> start) % (1 << width) for start, width in layout)
    require(base + sum(x << start for x, (start, _) in zip(fields, layout)) == word,
            f"encoder mismatch at {where}")
    if tag == "mrs":
        require(fields[:-1] == (1, 3, 13, 0, 2) and fields[-1] < 31,
                f"unsupported system register at {where}")
    if tag in ("ldrbPost", "strbPost"):
        # The writeback must not target the transfer register.
        require(fields[1] != fields[2] or fields[1] == 31,
                f"writeback overlap at {where}")
    flow, targets = edges(i, tag, fields)
    return Row(word, tag, fields, flow, targets)


@dataclass(frozen=True)
class Span:
    name: str
    symbol: str
    extent: int
    count: int
    module: str
    prefix: str
    reference: str


# The caller and comparator use complete symbols. The allocator and the
# two free listings use exactly the prefixes consumed by their cards.
SPANS = (
    Span("LessThanBit", LTB, 35, 35, "ComparatorText", "comparator", "LessThanBit.words"),
    Span("IsCanonical", ISC, 57, 57, "IscText", "iscBody", "IsCanonical.word"),
    Span("Alloc", ALLOC, 33, 27, "WarmText", "warmBody", "Alloc.warmWord"),
    Span("FreeObj", FREE, 41, 29, "FreeObjText", "freeObject", "FreeObj.foWord"),
    Span("LocalFree", "mi_free", 33, 21, "FreeObjText", "miFree", "FreeObj.mfWord"),
    Span("Memmove", "__wrap_memmove", 21, 21, "MemmoveText", "moveBody", ""),
    Span("Memcpy", "__wrap_memcpy", 7, 7, "MemcpyText", "copyBody", ""),
    Span("Memset", "__wrap_memset", 6, 6, "MemsetText", "setBody", ""),
    Span("Strlen", "__wrap_strlen", 6, 6, "StrlenText", "lenBody", ""),
)
# Complete loop wrappers. Each has its own text selection and path module.
LOOPS = ("Memmove", "Memcpy", "Memset", "Strlen")


def listing(img, span):
    pc, words = function(img, span.symbol, span.extent)
    require(0 < span.count <= len(words), f"invalid span {span.name}")
    return pc, tuple(decode(span.symbol, i, w) for i, w in enumerate(words[:span.count]))

ROOT = Path("CertiFFI/Programs/Signer/Function")
OUT = ROOT / "Runtime/Listings"
NS = "CertiFFI.Programs.Signer.Runtime.Listings"
IMPORT = ".".join(OUT.parts)
PROGRAM = ".".join((ROOT / "Runtime/SealWitness/Program").parts)
CUT = ".".join((ROOT / "Runtime/Entry/Canonical/Walk/Cut").parts)
EVIDENCE = ".".join((ROOT / "Evidence/Release").parts)
CALLEES = EVIDENCE + ".TwoRun.CalleeSummary"
REFERENCES = {
    "LessThanBit": ("CertiFFI.Programs.Signer.Function.Card.LessThanBit", "Defs"),
    "IsCanonical": (EVIDENCE + ".Function.IsCanonical", "Code"),
    "Alloc": (CALLEES + ".Alloc", "Code"),
    "FreeObj": (CALLEES + ".FreeObj", "Code"),
    "LocalFree": (CALLEES + ".FreeObj", "Code"),
}


def module(name, imports, body):
    return "\n".join([
        "/- SPDX-License-Identifier: Apache-2.0 -/", "module",
        *("public import " + m for m in imports), "",
        "@[expose] public noncomputable section", f"namespace {NS}.{name}",
        "open CertiFFI.Card.Walk.Listing",
        "set_option autoImplicit false", "set_option maxRecDepth 40000",
        "set_option maxHeartbeats 4000000", "", body.rstrip(), "",
        f"end {NS}.{name}", "end", "",
    ])


def cases(name, typ, values):
    return "\n".join([f"def {name} : Nat → {typ}",
                      *(f"  | {i} => {val}" for i, val in enumerate(values[:-1])),
                      f"  | _ => {values[-1]}", ""])


def operand(row):
    args = ", ".join(map(str, row.fields))
    if row.tag not in ("jump", "bl"):
        args = "⟨" + args + "⟩"
    return f".{row.tag} {args}"


def flow(row):
    if row.flow == "indirect":
        return f".indirect {row.fields[0]}"
    return "." + row.flow + "".join(f" ({i})" if i < 0 else f" {i}" for i in row.targets)


def render_data(span, pc, rows):
    body = [
        f"def entry : BitVec 64 := {pc:#x}#64",
        f"abbrev count : Nat := {len(rows)}", "",
        cases("words", "BitVec 32", [f"{r.word:#010x}#32" for r in rows]),
        cases("operands", "Op", [operand(r) for r in rows]),
        cases("successors", "Flow Int", [flow(r) for r in rows]),
        "def listing : Text := ⟨entry, count, words, operands, successors⟩",
    ]
    return module(span.name, ["CertiFFI.Card.Walk.Listing"], "\n".join(body))


def render_facts(span, rows):
    imports = [IMPORT + "." + span.name, IMPORT + ".Static"]
    body = [
        "theorem checked : (List.range count).all (checks listing) = true := by decide +kernel",
        "",
        "theorem facts {i : Nat} (h : i < count) : StaticAt listing i := staticAt checked h",
    ]
    back = [i for i, row in enumerate(rows)
            if row.flow in ("jump", "branch") and 0 <= row.targets[0] <= i]
    body.extend(["", f"def backEdges : List Nat := {back}",
                 "theorem backEdges_eq : (List.range count).filter",
                 "    (fun i => (successors i).backEdge i) = backEdges := by decide +kernel"])
    if span.reference:
        ns, mod = REFERENCES[span.name]
        imports.append(ns + "." + mod)
        ref = ns + "." + span.reference.split(".")[-1]
        body.extend(["", f"theorem agrees : ∀ i : Fin count, words i = {ref} i := by",
                     "  decide +kernel"])
    return module(span.name, imports, "\n".join(body))


def render_image(span):
    size = span.count * 4
    imports = [IMPORT + "." + span.name, CUT, PROGRAM + "." + span.module]
    body = [
        "open CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk",
        "open CertiFFI.Programs.Signer.Runtime.EntryCard",
        "open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness",
        "open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary",
        "open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Contract", "",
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
    return module(span.name, imports, "\n".join(body))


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


FREE_DECISIONS = (True, False, True, False, False, False)


def free_path(blocks):
    # Tag-zero constructor, locally owned allocation and nonempty remaining page.
    selected = {name: blocks[name] for name in ("FreeObj", "LocalFree")}
    path = follow(selected, selected["FreeObj"][0], FREE_DECISIONS)
    require(path[-1][0] == "LocalFree", "direct free did not reach mi_free")
    return path


def free_indices(img):
    blocks = {s.name: listing(img, s) for s in SPANS if s.name in ("FreeObj", "LocalFree")}
    # The existing FreeObj.word interface reserves the second hundred for mi_free.
    path = free_path(blocks)
    return "\n".join(f"  | {i} => {j if name == 'FreeObj' else 100+j}"
                     for i, (name, j) in enumerate(path))

def render_free(blocks):
    path = free_path(blocks)
    ns = CALLEES + ".FreeObj"
    imports = [IMPORT + ".FreeObjFacts", IMPORT + ".LocalFreeFacts", ns + ".Inv"]
    body = [
        "def path : List Site := [",
        ",\n".join(f"  ⟨{name}.listing, {i}⟩" for name, i in path) + "]", "",
        "theorem follows : pathCheck path = true := by decide +kernel", "",
        f"theorem length_eq : path.length = {ns}.fastLen := by decide +kernel", "",
        f"open {ns} in",
        "theorem agrees : ∀ i : Fin fastLen,",
        "    let s := path[i.val]'(by rw [length_eq]; exact i.isLt)",
        "    s.pc = pcOf (idx i) ∧",
        "    s.text.words s.index = word (idx i) := by decide +kernel",
    ]
    return module("DirectFree", imports, "\n".join(body))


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


def render_loop(data, choices, name):
    front, body, tail = loop_parts(data, choices)
    start, width, head = len(front), len(body), body[0]
    last, extra = tail[-1], len(tail) - 1
    end = start + len(tail)
    # A one-word tail keeps the original text. A longer tail adds the
    # rows after the loop, their case in the edge argument and two lemmas.
    after = str(last)
    over = final = tails = ""
    if extra:
        after = f"{tail[0]} + (k - ({start} + {width} * n))"
        over = f"""      by_cases over : {start} + {width} * n ≤ i
      · refine ⟨i + {width} * 2 - {width} * n,by omega,?_,?_⟩ <;> unfold sidx <;>
          rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
            ite_eq_right (by omega)] <;> omega
"""
        final = f"""    have stop : sidx n (0 + ({start+extra} + {width} * n)) = {last} := by
      unfold sidx
      rw [ite_eq_right (by omega),ite_eq_right (by omega)]
      omega
    unfold site
    rw [stop]
    exact done"""
        tails = f"""

theorem sidx_tail {{n r : Nat}} (hr : r < {extra+1}) :
    sidx n ({start} + {width} * n + r) = {tail[0]} + r := by
  unfold sidx
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  omega

theorem word_tail {{n r : Nat}} (hr : r < {extra+1}) :
    words (sidx n ({start} + {width} * n + r)) = words ({tail[0]} + r) := by
  rw [sidx_tail hr]

theorem pc_tail (base ret : BitVec 64) {{n r : Nat}} (hr : r < {extra+1}) :
    pcAt base ret n ({start} + {width} * n + r) = base + BitVec.ofNat 64 (4 * ({tail[0]} + r)) := by
  unfold pcAt
  rw [ite_eq_left (by omega), sidx_tail hr]"""
    else:
        final = f"""    simp only [Nat.zero_add,site,sidx,ite_eq_right (show ¬ {start} + {width} * n < {start} by omega),
      Nat.lt_irrefl,↓reduceIte]
    exact done"""
    prefix = cases("initial", "Nat", [str(i) for i in front])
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


def render_move(data):
    blocks = {"Memmove": data}
    paths = []
    for name, choices in (("zero", (True,)), ("equal", (False, True))):
        path = follow(blocks, data[0], choices)
        seq = ", ".join(f"⟨listing, {i}⟩" for _, i in path)
        paths.append(f"theorem {name} : pathCheck [{seq}] = true := by decide +kernel")
    for name, forward in (("Forward", True), ("Backward", False)):
        paths.append(render_loop(data, (False, False, forward), name))
    return module("Memmove", [IMPORT + ".MemmoveFacts"], "\n\n".join(paths))


def render_byte_loop(name, data):
    """Every positive trip count and the writeback checks. A leading
    cbz is a length guard and also gets its zero-length exit."""
    guarded = data[1][0].tag == "cbz"
    post = [i for i, row in enumerate(data[1]) if row.tag in ("ldrbPost", "strbPost")]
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
    return module(name, [IMPORT + f".{name}Facts"], "\n\n".join(parts))


def render_routes(blocks):
    # Only branch outcomes are supplied. Calls push the decoded link,
    # returns pop it, and tail branches retain it.
    plans = [
        ("comparator", "LessThanBit", (), 35),
        ("warmAlloc", "Alloc", (False,), 27),
        ("reject", "IsCanonical", (False,), 15),
        ("warm", "IsCanonical", (True, False, False, *FREE_DECISIONS), 140),
    ]
    body = []
    for name, start, choices, expected in plans:
        path = follow(blocks, blocks[start][0], choices)
        require(len(path) == expected, f"unexpected {name} trajectory length")
        body.extend([
            f"def {name} : List Site := [",
            ",\n".join(f"  ⟨{t}.listing, {i}⟩" for t, i in path) + "]", "",
            f"theorem {name}_checked : {name}.length = {expected} ∧",
            f"    ({name}.head?).map Site.pc = some {start}.entry ∧",
            f"    nestedPath [] {name} = true := by decide +kernel", "",
        ])
    imports = [IMPORT + "." + s.name + "Facts" for s in SPANS if s.name not in LOOPS]
    return module("Routes", imports, "\n".join(body))


def generate(img, stage):
    blocks = {s.name: listing(img, s) for s in SPANS}
    files = {"DirectFree": render_free(blocks), "MemmovePaths": render_move(blocks["Memmove"])}
    files["Routes"] = render_routes(blocks)
    for name in LOOPS[1:]:
        files[name + "Paths"] = render_byte_loop(name, blocks[name])
    for span in SPANS:
        pc, rows = blocks[span.name]
        files[span.name] = render_data(span, pc, rows)
        files[span.name + "Facts"] = render_facts(span, rows)
        files[span.name + "Image"] = render_image(span)
    # All input and path checks precede output. generate.py publishes the
    # whole stage atomically after verification against the recipe.
    for span in SPANS:
        if span.name in LOOPS:
            start, rows = blocks[span.name]
            selection(img, stage, span.module,
                      [(f"{span.prefix}{i}", start+i, min(len(rows)*4-i, 64))
                       for i in range(0, len(rows)*4, 64)])
    dest = stage / OUT
    dest.mkdir(parents=True, exist_ok=True)
    for stem, body in files.items():
        with (dest / (stem + ".lean")).open("x", encoding="utf-8") as out:
            out.write(body)
