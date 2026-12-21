# SPDX-License-Identifier: Apache-2.0
"""Signer-specific walker listing adapter over generic tools/walk_gen/ (D2907)."""

from pathlib import Path
import sys

_REPO_ROOT = Path(__file__).resolve().parents[4]
_TOOLS_DIR = _REPO_ROOT / "tools"
if str(_TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(_TOOLS_DIR))

from seal_program import selection
from sites import ALLOC, FREE, ISC, LTB, function, require
from walk_gen import (
    ENCODINGS,
    EmitConfig,
    RULES,
    Row,
    Span,
    cases,
    decode,
    edges,
    exit_parts,
    flow,
    follow,
    loop_parts,
    loop_text,
    module as _generic_module,
    opcode_mask,
    operand,
    render_byte_loop as _render_byte_loop,
    render_data as _render_data,
    render_facts as _render_facts,
    render_image as _render_image,
    render_loop,
    render_scan as _render_scan,
    signed,
)

# Verify generic walk_gen shifted opcode bases match Signer's pinned A64 bases.
_SIGNER_OPCODE_BASES = {
    "andShift": 0x0A000000,
    "bic": 0x0A200000,
    "addShift": 0x0B000000,
    "addImm": 0x11000000,
    "andImm": 0x12000000,
    "jump": 0x14000000,
}
_RULE_BASES = {tag: base for tag, base, _ in RULES}
for _tag, _expected in _SIGNER_OPCODE_BASES.items():
    require(_RULE_BASES.get(_tag) == _expected, f"walk_gen base mismatch for {_tag}")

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
    Span("Wcslen", "__wcslen", 30, 30, "WcslenText", "wideBody", ""),
)
# Complete loop wrappers. Each has its own text selection and path module.
BYTE_LOOPS = ("Memcpy", "Memset", "Strlen")
# A scan decides its latch before each pass, so zero passes is a path too.
# Decisions at the conditional rows: before the loop, one full pass, and
# each way out, named after the row that leaves.
SCANS = {"Wcslen": ((False,), (True, False, False, False),
                    {"Exit18": (False,), "Exit11": (True, True),
                     "Exit13": (True, False, True), "Exit16": (True, False, False, True)})}
LOOPS = ("Memmove", *BYTE_LOOPS, *SCANS)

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

CFG = EmitConfig(
    ns=NS,
    import_prefix=IMPORT,
    program_import=PROGRAM,
    cut_import=CUT,
    references=REFERENCES,
    open_image_ns=(
        "open CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk",
        "open CertiFFI.Programs.Signer.Runtime.EntryCard",
        "open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness",
        "open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary",
        "open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Contract",
    ),
)


def listing(img, span):
    pc, words = function(img, span.symbol, span.extent)
    require(0 < span.count <= len(words), f"invalid span {span.name}")
    return pc, tuple(decode(span.symbol, i, w) for i, w in enumerate(words[:span.count]))


def module(name, imports, body):
    return _generic_module(NS, name, imports, body)


def render_data(span, pc, rows):
    return _render_data(CFG, span, pc, rows)


def render_facts(span, rows):
    return _render_facts(CFG, span, rows)


def render_image(span):
    return _render_image(CFG, span)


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
    return _render_byte_loop(CFG, name, data)


def render_scan(name, data):
    choices, cycle, exits = SCANS[name]
    return _render_scan(CFG, name, data, choices, cycle, exits)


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
    for name in BYTE_LOOPS:
        files[name + "Paths"] = render_byte_loop(name, blocks[name])
    for name in SCANS:
        files[name + "Paths"] = render_scan(name, blocks[name])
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
