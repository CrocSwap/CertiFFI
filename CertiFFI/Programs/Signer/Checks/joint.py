#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Stage untracked joint components in a prebuilt checkout for targeted Lake."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from generate import FUNCTION, INPUTS, PROGRAM, ROOT, TOOLS, linked_kernel, read_verified, require
from factsloc import Img
from ec_descriptions import ADD, ADD_GE, AFFINE, ATTEMPT, DOUBLE, EC_SPECS, GE_CMOV, GEJ_CMOV
from ec_direct import direct_sources, limb_sources
from ecdsa_descriptions import ECDSA, ENVELOPE, INNER, VERIFY
from ecdsa_accept import accept_sources
from ecdsa_children import child_sources
from ecdsa_attempt import attempt_sources
from ecdsa_verify import verify_sources
from ecdsa_scalars import scalar_sources
from ecdsa_points import point_sources
from ecdsa_flow import flow_sources
from field_descriptions import ADD as FIELD_ADD, SUB as FIELD_SUB, FIELD_CHAINS, FIELD_ALL, FIELD, FIELD_CALLERS, FIELD_LEAVES
from functional_descriptions import sources
from scalar_descriptions import INV as SCALAR_INV, SCALAR, SCALAR_LEAVES, SCALAR_COUNTED_CALLERS
from sha_caller import caller_sources
from sha_descriptions import COMPRESS, OPTIONAL_COPIES, SHA
from sha_nested import nested_sources
from sha_grants import SOURCES as GRANTS, SUBCALL
from sha_windows import BINDINGS, WINDOWS
from walk_gen.ct0_alignments import alignments
from walk_gen.function_components import render_components
from walk_gen.function_pilot import PilotKernel
from walk_gen.indexed_image import emit_stopped_image
from walk_gen.indexed_mixed import emit_linked_result, emit_mixed_plan

BASE = FUNCTION
WORK = ROOT / ".lake/joint"


def linked(elf):
    pins = json.loads((INPUTS / "recipe.json").read_text())
    img = Img(read_verified(elf, pins["sha256"]))
    with tempfile.TemporaryDirectory() as tmp:
        subprocess.run([sys.executable, "-I", "-B", str(TOOLS / "ct_kernel/ct_kernel_build.py"),
                        "--src-dir", str(INPUTS.parent / "ct_kernel"), "--out-dir", tmp],
                       check=True, stdout=subprocess.DEVNULL)
        path = Path(tmp) / "listings.json"
        linked_kernel(img, path)
        data = json.loads(path.read_text())
    specs = FIELD_ALL + EC_SPECS + ECDSA + SCALAR + SHA
    starts = {s.symbol: img.sym(s.symbol, func=True)[0] for s in specs}
    return PilotKernel(data, specs), starts, specs, set(pins["outputs"])


def signing_path(kernel):
    require(ENVELOPE.symbol == PROGRAM.entry, "wrong envelope for program")
    return PROGRAM.reachable(kernel)


def region_sources(refs, roots, descriptions):
    regions = {}
    for symbol in roots:
        if symbol not in descriptions:
            continue
        module, _ = refs[symbol]
        parts = module.split(".")
        require(all(p.isidentifier() for p in parts), "invalid region module")
        src = (ROOT / BASE / "CTKernel").joinpath(*parts).with_suffix(".lean")
        require(src.is_file() and src == src.resolve(), "missing region contract")
        ret = src.with_name("Return.lean")
        require(ret.is_file() and ret == ret.resolve(), "missing region return")
        regions[symbol] = (src.read_text(), ret.read_text(), *descriptions[symbol])
    return regions


def render(kernel, starts, specs, roots, *, incoming=False):
    with PROGRAM.rendering():
        return _render(kernel, starts, specs, roots, incoming=incoming)


def _render(kernel, starts, specs, roots, *, incoming):
    reachable = signing_path(kernel)
    ordinary = tuple(s for s in specs if s != ENVELOPE and s.symbol in reachable)
    other = tuple(s for s in ordinary if s not in FIELD_ALL)
    overrides = {(s, i): n for (s, i), n in alignments(kernel).items() if s in reachable}
    refs = sources(other)
    families = {spec.symbol: name for name, group in (
        ("FE", FIELD_ALL), ("Scalar", SCALAR), ("EC", EC_SPECS), ("SHA", SHA), ("ECDSA", ECDSA))
        for spec in group if spec in ordinary}
    bodies = (ATTEMPT.symbol, VERIFY.symbol)
    if incoming:
        # Include direct body children, nested hash callers and children of EC loops.
        # No parent may depend on files left by a previous rendering.
        roots = list(roots)
        selected = set(roots)
        loops = {s.symbol for s in ordinary if s.loops}
        for caller in roots:
            for (parent, _), child in kernel.edges.items():
                if parent != caller or child in selected:
                    continue
                family = families.get(child)
                if (parent in bodies or child in bodies or family == "SHA" or
                        (parent in loops and family == families.get(parent) == "EC")):
                    roots.append(child)
                    selected.add(child)
    root = ROOT / BASE / "CTKernel"
    workers = (point_sources, scalar_sources, attempt_sources, verify_sources) if incoming else ()
    recorded = (direct_sources(root, roots, incoming), limb_sources(root, roots, incoming),
                *(provider(root, roots) for provider in workers),
                accept_sources(root, roots), flow_sources(root, roots), child_sources(root, roots, incoming),
                caller_sources(root, roots, incoming), nested_sources(root, roots, incoming))
    files = render_components(kernel, starts, ordinary, roots=roots, common_plan=True, live=True, incoming=incoming,
                             field=[s.symbol for s in FIELD_ALL if s.symbol in reachable], sources=refs,
                             families=families, point_moves={GE_CMOV.symbol: ("Ge", PROGRAM.role("replay")),
                                                              GEJ_CMOV.symbol: ("Gej", PROGRAM.role("replay"))},
                             record_sources=recorded, scope_families=("EC", "SHA", "ECDSA"),
                             scope_callers=bodies,
                             point_chains=(DOUBLE.symbol, AFFINE.symbol, ADD.symbol, ADD_GE.symbol),
                             raw_frames=(FIELD_ADD.symbol, FIELD_SUB.symbol),
                             regions=region_sources(refs, roots, {COMPRESS.symbol: (WINDOWS, BINDINGS, GRANTS, SUBCALL)}),
                             field_links=[s.symbol for s in FIELD], alignments=overrides,
                             pilot=[s.symbol for s in FIELD],
                             field_leaves=FIELD_LEAVES, field_callers=FIELD_CALLERS, field_chains=FIELD_CHAINS,
                             scalar_leaves=SCALAR_LEAVES, counted_callers=SCALAR_COUNTED_CALLERS,
                             scalar_chains=(SCALAR_INV.symbol,),
                             optional_copies={s: v for s, v in OPTIONAL_COPIES.items() if s in roots})
    for module, text in emit_mixed_plan(kernel, ENVELOPE, ordinary, overrides).items():
        files[f"Card/CTKernel/{module}.lean"] = text
    linked_source = ROOT / BASE / "CTKernel/ECDSA/Linked.lean"
    files["Card/CTKernel/EnvelopeStopped.lean"] = emit_stopped_image(ENVELOPE, ordinary, linked_source.read_text())
    if incoming and INNER.symbol in roots:
        files["Card/CTKernel/EnvelopeResult.lean"] = emit_linked_result(kernel, ENVELOPE, INNER, files)
    return files


def bundled(files, pilot=()):
    """Keep the original pilot bindings when incoming sites share their names."""
    result = {}
    for name, src in files.items():
        rel = BASE / name
        require(BASE in rel.parents and ".." not in rel.parts, f"invalid joint path {rel}")
        require(str(rel) not in pilot or "Bind" not in rel.stem, f"redeclared pilot binding {rel}")
        require(rel not in result, f"duplicate joint path {rel}")
        result[rel] = src
    return result


def emit_families(data, img, stage, standalone, roots):
    """Render from the linked image and the same kernel used by the pilot."""
    specs = FIELD_ALL + EC_SPECS + ECDSA + SCALAR + SHA
    starts = {s.symbol: img.sym(s.symbol, func=True)[0] for s in specs}
    files = render(PilotKernel(data, specs), starts, specs, roots, incoming=True)
    pilot = {str(BASE / "Card/CTKernel/Standalone" / name) for name in standalone}
    for rel, src in bundled(files, pilot).items():
        dest = stage / rel
        if dest.exists():
            require(dest.read_bytes() == src.encode(), f"pilot mismatch {rel}")
        else:
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(src.encode())


def install(files, baseline):
    ledger = WORK / "staged.json"
    known = json.loads(ledger.read_text()) if ledger.exists() else {}
    target = {}
    tracked = set(subprocess.check_output(["git", "ls-files"], cwd=ROOT, text=True).splitlines())
    for rel, src in bundled(files).items():
        path = ROOT / rel
        require(str(rel) not in tracked and path.resolve() == path and rel not in target,
                f"unsafe destination {rel}")
        if str(rel) in baseline:
            require(path.is_file() and path.read_text() == src, f"prebuild mismatch {rel}")
        elif path.exists() and path.read_text() != src:
            require(hashlib.sha256(path.read_bytes()).hexdigest() == known.get(str(rel)),
                    f"refusing to overwrite local change {rel}")
        target[rel] = src
    WORK.mkdir(parents=True, exist_ok=True)
    for rel, src in target.items():
        path = ROOT / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        if not path.exists() or path.read_text() != src:
            path.write_text(src)
        known[str(rel)] = hashlib.sha256(src.encode()).hexdigest()
    ledger.write_text(json.dumps(known, sort_keys=True) + "\n")
    mods = [".".join(p.with_suffix("").parts) for p in target]
    (WORK / "modules").write_text("\n".join(mods) + "\n")
    print(len(mods), "modules,", sum(len(t.splitlines()) for t in files.values()), "lines")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--elf", type=Path, default=Path.home()/".cache/certiffi-inputs/images/signer-v3.elf")
    cli.add_argument("--plan-only", action="store_true")
    cli.add_argument("--incoming", action="store_true", help="also render incoming ordinary BL bindings for each root")
    cli.add_argument("roots", nargs="*")
    opt = cli.parse_args()
    require(bool(opt.roots) != opt.plan_only, "supply roots or --plan-only")
    kernel, starts, specs, baseline = linked(opt.elf)
    files = render(kernel, starts, specs, opt.roots, incoming=opt.incoming)
    if opt.roots and not opt.incoming:
        # Plain projections may omit caller evidence inside a registered module.
        # Select the registered definition without expanding the requested file set.
        from generate import FAMILY_ROOTS
        registered = render(kernel, starts, specs, FAMILY_ROOTS, incoming=True)
        for name in sorted(files.keys() & registered.keys()):
            if str(BASE / name) in baseline and files[name] != registered[name]:
                print(f"using registered incoming definition for {name}", file=sys.stderr)
                files[name] = registered[name]
    install(files, baseline)


if __name__ == "__main__":
    main()
