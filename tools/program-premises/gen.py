#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Generate SHA-scoped program premises and their reviewed evidence edges (D2461)."""
import argparse
import hashlib
from collections import defaultdict
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import render_premises as renderer
import owner_records

BASE = "id kind constant statement owner evidence verdict"
NAME = re.compile(r"[a-z][a-z0-9]*(?:-[a-z0-9]+)*")
STEM = re.compile(r"D-[A-Z0-9]+(?:-[A-Z0-9]+)*")
RELATIONS = {"direct", "support", "external", "GAP"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read(path, header):
    columns = header.split()
    lines = path.read_text(encoding="utf-8").splitlines()
    require(lines and lines[0].split("\t") == columns, f"{path}: expected {header}")
    for number, line in enumerate(lines[1:], 2):
        fields = line.split("\t")
        require(len(fields) == len(columns) and all(x.strip() for x in fields),
                f"{path}:{number}: expected {len(columns)} nonempty fields")
        yield fields


def encode(header, rows):
    return "".join("\t".join(row) + "\n" for row in [header.split(), *rows]).encode()


def sets(tools):
    pins = {}
    for program, sha, _ in read(tools / "programs.tsv", "program elf_sha256 symbol_prefix"):
        require(program not in pins and re.fullmatch("[0-9a-f]{64}", sha),
                f"bad or duplicate pin for {program}")
        pins[program] = sha
    selected = {}
    for program, sha, facts, family in read(tools / "program-premises/sets.tsv",
                                            "program elf_sha256 facts family"):
        require(NAME.fullmatch(program) and NAME.fullmatch(family) and
                re.fullmatch("[a-z][a-z0-9]*", facts), f"invalid set name for {program}")
        require(program not in selected and pins.get(program) == sha,
                f"duplicate or unpinned program {program}")
        selected[program] = (sha, facts, family)
    require(selected, "no program sets")
    return selected


def sources(tools, families):
    folder = tools / "program-premises"
    rows = defaultdict(dict)
    required = (tools / "evidence/check/required.txt").read_text().splitlines()
    for family, stem, *fields, check in read(folder / "templates.tsv", "family " + BASE + " check"):
        require(family in families and STEM.fullmatch(stem) and stem not in rows[family],
                f"unknown family or bad template id {family}/{stem}")
        expected = stem + ".py" if stem in required else "OPEN"
        require(check == expected and
                (check == "OPEN" or (tools / "evidence/check" / check).is_file()),
                f"{stem}: expected registered check {expected}")
        rows[family][stem] = (fields, check)
    pending = set()
    for family, stem in read(folder / "pending.tsv", "family id"):
        require(family in families and STEM.fullmatch(stem) and stem not in rows[family]
                and (family, stem) not in pending, f"unexpected pending row {family}/{stem}")
        pending.add((family, stem))
    edges = defaultdict(list)
    for family, stem, field, relation, consumer, note in read(
            folder / "edges.tsv", "family row field relation consumer note"):
        key = family, stem
        require(relation in RELATIONS and (field == "NONE") == (relation == "external"),
                f"{stem}: inconsistent field/relation")
        target = "outside:" + consumer if relation == "external" else field
        require("|" not in target and all(edge[0] != target for edge in edges[key]),
                f"{stem}: duplicate or ambiguous tie {target}")
        edges[key].append((target, relation, consumer, note))
    expected = {(f, stem) for f in families for stem in rows[f]} | pending
    require(set(edges) == expected, f"unmatched ties {sorted(set(edges) ^ expected)}")
    return rows, edges, required


HOST = re.compile(r"osw:hosts/gb10/premises\.tsv#(D-[A-Z0-9]+(?:-[A-Z0-9]+)*)")


def tie_check(relation, consumer, check, required):
    """The check a consumers.tsv row cites. An external tie to a host row (osw:hosts/gb10/premises.tsv#ID) stands for the
    host dependency, which the program row's own check does not evidence (reviewer-2 MED-1): it cites the host
    row's registered check, or OPEN. Every other tie cites the program row's check."""
    if relation != "external" or not consumer.startswith("osw:hosts/gb10/premises.tsv#"):
        return check
    m = HOST.fullmatch(consumer)
    require(m, f"malformed host tie {consumer!r}")   # splice: fail closed, never fall back to the program check
    return m[1] + ".py" if m[1] in required else "OPEN"


def pinned_facts(path):
    """Check the generated four-column table, allowing an empty derivation."""
    header, *lines = Path(path).read_text(encoding="utf-8").splitlines()
    require(header == "name\tvalue\tkind\tderivation", f"{path}: unexpected facts header")
    values = {}
    for line in lines:
        name, value, kind, _ = line.split("\t")
        require(name and name not in values and kind, f"{path}: bad or repeated fact {name}")
        values[name] = value, kind
    return values


def coverage(manifest, pending=()):
    """Include pending ties only where no active row names the field."""
    fields = defaultdict(list)
    for program, sha, stem, _, target, relation, *_ in manifest:
        if relation != "external":
            fields[program, sha, target].append((stem, relation))
    active = set(fields)
    for key, stem, relation in pending:
        if key not in active and relation != "external":
            fields[key].append((stem, relation))
    for key, ties in sorted(fields.items()):
        stems, relations = zip(*ties)
        status = ("pending-only" if key not in active else
                  "GAP" if "GAP" in relations else
                  "direct-covered" if "direct" in relations else "support-only")
        yield [*key, status, "|".join(stems), "|".join(relations)]


def generate(tools, *, expand=False):
    selected = sets(tools)
    templates, edges, required = sources(tools, {f for _, _, f in selected.values()})
    result = {}
    for program, (sha, facts, family) in selected.items():
        path = str(tools / "facts" / (facts + ".tsv"))
        values = pinned_facts(path)
        require(values.get("sha") == (sha, "SHA"), f"{program}: facts SHA differs from pin")
        require(templates[family], f"{program}: no active templates")
        out, manifest = [], []
        for stem, (fields, check) in templates[family].items():
            ties = edges[family, stem]
            text = "\t".join(fields)
            for m in renderer.REF.finditer(text):
                require(m[1] == renderer.program(path), f"{stem}: cross-program reference {m[0]}")
            rendered = renderer.render(text, values)
            require("@facts:" not in rendered and rendered.count("\t") == len(fields) - 1,
                    f"{stem}: malformed fact reference or expansion")
            output = rendered.split("\t") if expand else fields
            out.append([stem, *output, "program",
                        "|".join(e[0] for e in ties), "|".join(e[1] for e in ties)])
            for target, relation, consumer, note in ties:
                manifest.append([program, sha, stem, "program", target, relation,
                                 tie_check(relation, consumer, check, required), consumer, note])
        dest = tools / "programs" / program
        result[dest / "premises.tsv"] = encode(BASE + " level tie relation", out)
        result[dest / "consumers.tsv"] = encode(
            "program elf_sha256 id level target relation check consumer note", manifest)
        pending = (((program, sha, target), stem, relation)
                   for (f, stem), ties in edges.items()
                   if f == family and stem not in templates[f]
                   for target, relation, _, _ in ties)
        result[dest / "coverage.tsv"] = encode(
            "program elf_sha256 target status stems relations", coverage(manifest, pending))
    return result


def reviewed(tools):
    """Check reviewed inputs even if someone edited and regenerated all outputs.
    G-lock and the externally pinned lock digest protect the lock itself.
    """
    hashes = {name: digest for kind, name, digest in
              read(tools / "lock.tsv", "kind path sha256") if kind == "file"}
    paths = [tools / "program-premises" / name for name in
             ("sets.tsv", "templates.tsv", "edges.tsv", "pending.tsv")]
    paths += [tools / "facts" / (facts + ".tsv") for _, facts, _ in sets(tools).values()]
    for path in paths:
        key = path.relative_to(tools.parent).as_posix()
        require(hashes.get(key) == hashlib.sha256(path.read_bytes()).hexdigest(),
                f"unreviewed generator input: {key}")


def run(tools, check):
    if check:
        reviewed(tools)
    result = generate(tools)
    existing = {p for name in ("premises.tsv", "consumers.tsv", "coverage.tsv")
                for p in (tools / "programs").glob("*/" + name)}
    stale = existing - result.keys()
    require(not stale, f"unregistered generated outputs: {sorted(stale)}")
    for path, data in result.items():
        require(not any(p.is_symlink() for p in (path, path.parent, path.parent.parent)),
                f"unexpected symlink: {path}")
        if check:
            require(path.is_file() and path.read_bytes() == data, f"{path}: missing or stale output")
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        print(path.relative_to(tools), data.count(b"\n") - 1, "rows")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--render", metavar="PROGRAM", help="expand facts on stdout only")
    mode.add_argument("--check", action="store_true", help="compare without writing")
    try:
        args = parser.parse_args()
        if args.render is None:
            root = HERE.parents[1]
            tools = owner_records.view(root) / "tools"
            run(tools, args.check)
            if not args.check:
                # Only refresh already registered entries under their owning program.
                writes = []
                for path in generate(tools):
                    rel = path.relative_to(tools)
                    targets = list((root / "CertiFFI/Programs").glob("*/Evidence/" + rel.as_posix()))
                    require(len(targets) == 1, f"expected one owner for {rel}")
                    writes.append((targets[0], path.read_bytes()))
                for dst, data in writes:
                    dst.write_bytes(data)
        else:
            tools = owner_records.view(HERE.parents[1]) / "tools"
            require(args.render in sets(tools), f"unknown program {args.render}")
            path = tools / "programs" / args.render / "premises.tsv"
            sys.stdout.buffer.write(generate(tools, expand=True)[path])
    except (OSError, ValueError) as error:
        sys.exit(f"gen: {error}")
