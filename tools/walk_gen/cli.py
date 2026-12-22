#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Generic ELF / listings.json -> never-tracked Lean walk generator CLI (D2907)."""

import argparse
import json
import sys
from pathlib import Path

_TOOLS_DIR = Path(__file__).resolve().parents[1]
if str(_TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(_TOOLS_DIR))

from walk_gen.ct1 import (
    DIT_TABLE_SHA256,
    load_dit_table,
    render_ct1,
    render_ct1_bundle,
)
from walk_gen.emit_block import can_emit_blocks, render_blocks
from walk_gen.emit_walk import detect_back_edges, render_region_skeleton, render_straight_walk
from walk_gen.encodings import decode
from walk_gen.kernel_encodings import ALL_ENCODINGS
from walk_gen.program import Program, program
from walk_gen.render import EmitConfig, Span, render_data, render_facts


def camel_name(sym: str) -> str:
    return "".join(part.capitalize() for part in sym.split("_") if part)


def generate_from_listings(
    listings_path: Path,
    out_dir: Path,
    ns: str,
    import_prefix: str,
    only_symbols=None,
    skip_unknown: bool = False,
    static_import: str = "",
    dit_table=None,
    bundle_name: str = "AllCT1",
    emit_blocks: bool = False,
    static_open: str = "",
    emit_facts: bool = True,
    recorded: bool = False,
    recorded_pilot: bool = False,
    table_segments: bool = False,
    record_symbols=(),
):
    data = json.loads(listings_path.read_text(encoding="utf-8"))
    if not static_open and static_import.endswith(".Runtime.Listings.Static"):
        static_open = static_import.removesuffix(".Static")
    cfg = EmitConfig(ns=ns, import_prefix=import_prefix, static_import=static_import, static_open=static_open)
    out_dir.mkdir(parents=True, exist_ok=True)
    table = (
        load_dit_table(dit_table, expected_sha256=DIT_TABLE_SHA256)
        if isinstance(dit_table, (str, Path)) and str(dit_table)
        else (dit_table if dit_table else None)
    )
    generated = []
    skipped = []
    ct1_spans = []

    for fn in data["functions"]:
        sym = fn["name"]
        if only_symbols and sym not in only_symbols:
            continue
        words = fn["words"]
        pc = fn["start_addr"]
        name = camel_name(sym)
        try:
            rows = tuple(
                decode(sym, i, w["word"], encodings=ALL_ENCODINGS, allow_dit_sys=True)
                for i, w in enumerate(words)
            )
        except ValueError as e:
            if skip_unknown:
                skipped.append((sym, str(e)))
                continue
            raise
        span = Span(name, sym, len(rows), len(rows), name + "Text", sym, "")
        files = {
            name + ".lean": render_data(cfg, span, pc, rows),
        }
        if emit_facts:
            files[name + "Facts.lean"] = render_facts(cfg, span, rows)
        if table is not None:
            files[name + "CT1.lean"] = render_ct1(
                cfg, span, rows, table, use_facts=bool(static_import)
            )
            ct1_spans.append(span)
        loops = detect_back_edges(rows)
        has_ctrl = any(r.flow in ("branch", "jump") for r in rows)
        if not loops and not has_ctrl:
            files[name + "Walk.lean"] = render_straight_walk(cfg, span, pc, rows)
            kind = "straight-line"
        else:
            files[name + "Region.lean"] = render_region_skeleton(cfg, span, pc, rows)
            kind = "public-loop"
        blocks_emitted = False
        if emit_blocks:
            if can_emit_blocks(rows):
                table_pilot = (table_segments or recorded_pilot) and sym in program().segments
                files[name + "Blocks.lean"] = render_blocks(
                    cfg, span, pc, rows, segments=files if table_pilot else None,
                    records=files if recorded or sym in record_symbols else None,
                )
                if recorded_pilot and sym == program().role("replay"):
                    from walk_gen.replay import emit_pilot
                    emit_pilot(rows, out_dir)
                if recorded_pilot and sym in program().pairs:
                    from walk_gen.record_pairs import render_pairs
                    files[name + "Visit.lean"] = render_pairs(name, rows)
                blocks_emitted = True
            elif not skip_unknown:
                raise ValueError(f"{sym}: contains ops not yet supported by emit_block")
        for fname, content in files.items():
            (out_dir / fname).write_text(content, encoding="utf-8")
        generated.append({"symbol": sym, "module": name, "kind": kind, "words": len(rows), "loops": len(loops), "blocks": blocks_emitted})

    if table is not None and ct1_spans:
        (out_dir / f"{bundle_name}.lean").write_text(
            render_ct1_bundle(cfg, bundle_name, ct1_spans), encoding="utf-8"
        )

    return generated, skipped


def main():
    ap = argparse.ArgumentParser(description="D2907 generic listing->walk Lean generator")
    ap.add_argument("--listings", required=True, help="Input listings.json from ct_kernel_build.py")
    ap.add_argument("--out-dir", required=True, help="Output directory for never-tracked generated .lean files")
    ap.add_argument("--program-inputs", type=Path, help="Program profile for Lean imports, entry and symbols")
    ap.add_argument("--ns", help="Target Lean namespace")
    ap.add_argument("--import-prefix", help="Target Lean import prefix")
    ap.add_argument("--only", default="", help="Optional comma-separated subset of symbols")
    ap.add_argument("--static-import", default="", help="Optional Lean module providing StaticAt/checks for <Fn>Facts.lean")
    ap.add_argument("--dit-table", default="", help="Optional signed narrow DIT TSV (emits <Fn>CT1.lean + <bundle>.lean)")
    ap.add_argument("--bundle-name", default="AllCT1", help="Aggregate CT1 bundle module name when --dit-table is set")
    ap.add_argument("--skip-unknown", action="store_true", help="Skip functions containing non-DIT words (for incremental kernel bring-up)")
    ap.add_argument("--emit-blocks", action="store_true", help="Also emit <Fn>Blocks.lean per-basic-block Region.Contract proofs (D2936)")
    ap.add_argument("--no-facts", action="store_true", help="Omit <Fn>Facts.lean (for standalone CTKernel/Gen without Gen.Static)")
    ap.add_argument("--table-segments", action="store_true",
                    help="Emit the table scan and its two callees with recorded block segments")
    ap.add_argument("--recorded-pilot", action="store_true",
                    help="Emit retirement pilots with the block proofs")
    ap.add_argument("--record-symbol", action="append", default=[],
                    help="Emit recorded prefixes for one named symbol (repeatable)")
    ap.add_argument("--recorded", action="store_true",
                    help="Emit plan-indexed ordinary prefix proofs alongside Blocks")
    args = ap.parse_args()
    if (args.recorded or args.record_symbol) and not args.emit_blocks:
        ap.error("--recorded and --record-symbol require --emit-blocks")
    if args.recorded_pilot and not args.emit_blocks:
        ap.error("--recorded-pilot requires --emit-blocks")

    only = {s.strip() for s in args.only.split(",") if s.strip()} if args.only else None
    inputs = Program.read(args.program_inputs) if args.program_inputs else program()
    with inputs.rendering():
        generated, skipped = generate_from_listings(
            Path(args.listings),
            Path(args.out_dir),
            args.ns or inputs.gen,
            args.import_prefix or args.ns or inputs.gen,
            only_symbols=only,
            skip_unknown=args.skip_unknown,
            static_import=args.static_import,
            dit_table=Path(args.dit_table) if args.dit_table else None,
            bundle_name=args.bundle_name,
            emit_blocks=args.emit_blocks,
            recorded=args.recorded,
            recorded_pilot=args.recorded_pilot,
            table_segments=args.table_segments,
            record_symbols=args.record_symbol,
            emit_facts=not args.no_facts,
        )
    print(json.dumps({
        "status": "OK",
        "generated_count": len(generated),
        "skipped_count": len(skipped),
        "straight_line": sum(1 for g in generated if g["kind"] == "straight-line"),
        "public_loop": sum(1 for g in generated if g["kind"] == "public-loop"),
        "ct1_bundle": args.bundle_name if args.dit_table and generated else None,
        "blocks_emitted": sum(1 for g in generated if g.get("blocks")),
        "skipped": skipped,
    }, indent=2))


if __name__ == "__main__":
    main()
