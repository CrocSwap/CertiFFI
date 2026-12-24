#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Build the signer sources in a fresh directory. Only the five explicit inputs are used."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import stat
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
INPUTS = HERE.parent / "Inputs"
ROOT = HERE.parents[3]
TOOLS = ROOT / "tools"
GOLD = INPUTS / "golden"
RUNTIME = Path("CertiFFI/Programs/Signer/Function/Runtime/Defs")
sys.dont_write_bytecode = True
sys.path[:0] = [str(HERE), str(HERE / "card-gen"), str(TOOLS)]
from owner_records import table
from walk_gen.program import Program

WALK_INPUTS = HERE / "walk_inputs.json"
PROGRAM = Program.read(WALK_INPUTS)
FAMILY_ROOTS = PROGRAM.roots
FUNCTION = Path(*PROGRAM.function.split("."))


def require(condition, why):
    if not condition:
        raise ValueError(why)


def read_verified(path, digest):
    require(re.fullmatch("[0-9a-f]{64}", digest), "invalid input digest")
    with os.fdopen(os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK), "rb") as f:
        require(stat.S_ISREG(os.fstat(f.fileno()).st_mode), "need a regular input file")
        raw = f.read()
    require(raw and hashlib.sha256(raw).hexdigest() == digest, "wrong input SHA-256")
    return raw


def unique(pairs):
    require(len(dict(pairs)) == len(pairs), "duplicate recipe key")
    return dict(pairs)


def inputs(args):
    pins = json.loads((INPUTS / "recipe.json").read_text(), object_pairs_hook=unique)
    roles = ("sha256", "sha256_v1", "launch_sha256", "rseq_sha256", "waypoint_sha256")
    require(set(pins) == {*roles, "outputs"}, "unexpected recipe fields")
    outputs = pins["outputs"]
    require(isinstance(outputs, list) and outputs and outputs == sorted(set(outputs)),
            "expected a sorted unique output list")
    for item in outputs:
        require(item == "CertiFFI/Programs/Signer/Inputs/facts/signer.tsv" or re.fullmatch(
            r"CertiFFI/Programs/Signer/(?:[A-Za-z]\w*/)*[A-Za-z]\w*\.lean", item),
            "invalid output path")
    require(len(set(pins[k] for k in roles)) == len(roles), "duplicate input role")
    paths = (args.elf, args.elf_v1, args.launch, args.rseq, args.waypoint)
    return set(outputs), [read_verified(p, pins[k]) for p, k in zip(paths, roles)]


def filters(img, version):
    import factsloc
    symbol = f"v{version}_filter"
    va, size, _ = img.sym(symbol)
    require(size >= 24 and size % 8 == 0, "invalid filter length")
    raw = img.read(va, size)
    info = factsloc.decode_filter(list(struct.iter_unpack("<HBBI", raw)), symbol)
    words = [w for w, in struct.iter_unpack("<Q", raw)]
    require(info["insns"] == len(words) and info["allow"], "missing filter instructions")
    require(b"".join(w.to_bytes(8, "little") for w in words) == raw, "filter round trip")
    name = f"SignerV{version}Filter.lean"
    template = (INPUTS / (name + ".in")).read_text()
    require(template.count("@@words@@") == 1, "bad filter template")
    rows = ["  " + ", ".join(map(str, words[i:i+4])) for i in range(0, len(words), 4)]
    (RUNTIME / name).write_text(template.replace("@@words@@", ",\n".join(rows)))


def linked_kernel(img, path):
    """Bind object-relative offsets to the verified signer, before any walk generation."""
    data = json.loads(path.read_text(), object_pairs_hook=unique)
    functions = data["functions"]
    names = {fn["name"] for fn in functions}
    require(len(names) == len(functions) == 40, "expected 40 distinct kernel functions")
    # Both pairs address read-only tables. The selection loop starts at row 1.
    tables = {"ct_table_select": (".rodata+0x48", "CT_G_TABLE", 72),
              "ct_sha256_compress": (".rodata", "SHA256_K", 0)}
    bases = {}
    for fn in functions:
        name, unit = fn["name"], fn["unit"]
        va, size, _ = img.sym(name, func=True)
        base = va - fn["start_addr"]
        require(bases.setdefault(unit, base) == base, f"inconsistent object base: {unit}")
        words = fn["words"]
        require(size == 4 * len(words) > 0, f"symbol length mismatch: {name}")
        raw = img.read(va, size)
        for i, row in enumerate(words):
            pc = va + 4 * i
            where = f"{name}[{i}]"
            require(row["addr"] + base == pc, f"wrong address: {where}")
            expected = row["word"]
            if row["relocs"]:
                reloc, = row["relocs"]
                kind, target = reloc["type"], reloc["target"]
                require(reloc["addr"] == row["addr"], f"wrong relocation site: {where}")
                if kind == "R_AARCH64_CALL26":
                    require(target in names and expected == 0x94000000, f"unexpected BL: {where}")
                    delta = img.sym(target, func=True)[0] - pc
                    require(delta % 4 == 0 and -(1 << 27) <= delta < 1 << 27,
                            f"invalid BL displacement: {where}")
                    expected |= (delta // 4) & 0x3ffffff
                else:
                    require(name in tables, f"unexpected data reference: {where}")
                    section, symbol, offset = tables[name]
                    require(target == section, f"unexpected table addend: {where}")
                    addr = img.sym(symbol, func=False)[0] + offset
                    if kind == "R_AARCH64_ADR_PREL_PG_HI21":
                        pages = (addr >> 12) - (pc >> 12)
                        require(expected & ~31 == 0x90000000 and -(1 << 20) <= pages < 1 << 20,
                                f"invalid ADRP: {where}")
                        expected |= ((pages & 3) << 29) | (((pages >> 2) & ((1 << 19) - 1)) << 5)
                    elif kind == "R_AARCH64_ADD_ABS_LO12_NC":
                        require(expected & ~1023 == 0x91000000, f"invalid ADD: {where}")
                        expected |= (addr & 0xfff) << 10
                    else:
                        raise ValueError(f"unsupported relocation {kind}: {where}")
            linked, = struct.unpack_from("<I", raw, 4 * i)
            require(linked == expected, f"kernel image mismatch: {where}")
            row["word"], row["hex"] = linked, f"0x{linked:08x}"
    path.write_text(json.dumps(data) + "\n")


def render(raw, stage):
    with PROGRAM.rendering():
        _render(raw, stage)


def _render(raw, stage):
    import check_image_repr
    import factsloc
    import fixtures
    import gen_witness_state
    import launch
    import programfacts
    import seal_program
    import kernel_symbols
    import sites
    live, historical, record, rseq, waypoint = raw
    img, v1 = factsloc.Img(live), factsloc.Img(historical)
    for image in (img, v1):
        require(image.loads and struct.unpack_from("<H", image.d, 18)[0] == 183,
                "expected AArch64 PT_LOADs")
        for seg in image.loads:
            require(0 < seg["filesz"] <= seg["memsz"]
                    and seg["off"] + seg["filesz"] <= len(image.d), "invalid file extent")
    spec = GOLD / "signer_facts_v2_spec.py"
    runpy.run_path(str(GOLD / "lessThanBit_spec.py"))["bind"](historical)
    programfacts.main(spec, image=live, reference=v1)
    filters(v1, 1)
    filters(img, 2)
    generator = HERE / "evidence" / "cc-image" / "gen-signer-image.py"
    runpy.run_path(str(generator))["generate"](
        live, "CertiFFI/Programs/Signer/Inputs/facts/signer.tsv", table(ROOT, "programs"), RUNTIME / "SignerImage.lean")
    check_image_repr.check(live, RUNTIME / "SignerImage.lean", RUNTIME / "SignerFacts.lean")
    launch.generate(img, record, rseq, stage)
    sites.generate(img, stage, v1)
    gen_witness_state.check(stage, historical, live)
    base = int(launch.fields(img, record, rseq)["base"], 16)
    fixtures.generate(img, waypoint, base, stage)
    seal_program.generate(img, stage)
    with tempfile.TemporaryDirectory() as ct_tmp:
        subprocess.run(
            [sys.executable, "-I", "-B", str(TOOLS / "ct_kernel" / "ct_kernel_build.py"),
             "--src-dir", str(ROOT / "CertiFFI/Programs/Signer/ct_kernel"),
             "--out-dir", ct_tmp],
            check=True, stdout=subprocess.DEVNULL,
        )
        from walk_gen.cli import generate_from_listings
        from walk_gen.ct0 import generate_ct0_from_listings
        from walk_gen.decoded import Listings
        from walk_gen.ct0_route import render_routes

        path = Path(ct_tmp) / "listings.json"
        linked_kernel(img, path)
        data = json.loads(path.read_text(encoding="utf-8"))
        kernel_symbols.generate(img, stage, data["functions"])
        source = Listings(data)
        out = stage / FUNCTION / "CTKernel/Gen"
        generate_from_listings(
            source, out, PROGRAM.gen, PROGRAM.gen, skip_unknown=True, emit_facts=False,
            dit_table=TOOLS / "ct_kernel" / "dit-narrow-signed-d2892.tsv",
            emit_blocks=True, table_segments=True, record_symbols=(PROGRAM.entry,),
        )
        generate_ct0_from_listings(source, out, PROGRAM.gen, PROGRAM.gen)
        routes = render_routes(source, inputs=PROGRAM)
        for stem, src in routes.items():
            (out / (stem + ".lean")).write_text(src, encoding="utf-8")
        from joint import emit_families
        emit_families(data, img, stage)
        from call_safety import emit_family
        emit_family(img, stage)


def place(stage, under=""):
    """Give the listed modules their load address: every address, or the one of the signed statement.

    `under` limits this to the modules whose path starts with it."""
    load = PROGRAM.card + ".Load"
    lines = {"every": f"variable [{load}]", "signed": f"attribute [local instance] {load}.signed"}
    header = re.compile(r"^((?:@\[expose\] )?public (?:noncomputable )?section\n)", re.M)
    rows = [row.split("\t") for row in (INPUTS / "load.tsv").read_text(encoding="utf-8").splitlines()]
    require(rows[0] == ["path", "load"] and rows[1:] == sorted(rows[1:]) and
            len({row[0] for row in rows}) == len(rows), "bad list of load addresses")
    for name, kind in rows[1:]:
        if not name.startswith(under):
            continue
        path = stage / name
        require(kind in lines and path.is_file(), f"bad load address: {name}")
        text, count = header.subn(lambda m: m[1] + lines[kind] + "\n", path.read_text(encoding="utf-8"))
        require(count, f"no section for the load address: {name}")
        path.write_text(text, encoding="utf-8")


def check(stage, expected):
    dirs = {d for f in expected for d in Path(f).parents}
    seen = set()
    for p in stage.rglob("*"):
        rel = p.relative_to(stage)
        require(not p.is_symlink(), "link in generated tree")
        if p.is_dir():
            require(rel in dirs, "unexpected output directory")
            continue
        require(p.is_file() and p.stat().st_nlink == 1 and p.stat().st_size,
                "bad generated file")
        require(str(rel) in expected, f"unexpected generated file: {rel}")
        require(b"@@" not in p.read_bytes(), "unexpanded substitution")
        seen.add(str(rel))
    require(seen == expected, f"missing outputs: {sorted(expected - seen)}")


def main():
    cli = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for name in ("elf", "elf-v1", "launch", "rseq", "waypoint", "out"):
        cli.add_argument("--" + name, type=Path, required=True)
    args = cli.parse_args()
    out = args.out.absolute()
    require(out.resolve() == out and not out.is_symlink(), "linked output path")
    require(not out.exists() or (out.is_dir() and not any(out.iterdir())), "need empty output")
    expected, raw = inputs(args)
    for root in (HERE, INPUTS, GOLD):
        require(not root.is_symlink() and all(not p.is_symlink() for p in root.rglob("*")),
                "linked template or recipe")
    launch = INPUTS / "launch"
    templates = [p for p in launch.rglob("*") if p.is_file()]
    require(len(templates) == 18 and all(
        p.name.endswith(".lean.in") and str(p.relative_to(launch).with_suffix("")) in expected
        for p in templates), "incomplete or unexpected launch templates")
    cwd = Path.cwd()
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        stage = Path(tmp) / "tree"
        stage.mkdir()
        try:
            os.chdir(stage)
            render(raw, stage)
            place(stage)
        finally:
            os.chdir(cwd)
        check(stage, expected)
        os.replace(stage, out)


if __name__ == "__main__":
    main()
