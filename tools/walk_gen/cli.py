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

from walk_gen.emit_walk import detect_back_edges, render_region_skeleton, render_straight_walk
from walk_gen.encodings import decode
from walk_gen.kernel_encodings import ALL_ENCODINGS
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
):
    data = json.loads(listings_path.read_text(encoding="utf-8"))
    cfg = EmitConfig(ns=ns, import_prefix=import_prefix, static_import=static_import)
    out_dir.mkdir(parents=True, exist_ok=True)
    generated = []
    skipped = []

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
            name + "Facts.lean": render_facts(cfg, span, rows),
        }
        loops = detect_back_edges(rows)
        has_ctrl = any(r.flow in ("branch", "jump") for r in rows)
        if not loops and not has_ctrl:
            files[name + "Walk.lean"] = render_straight_walk(cfg, span, pc, rows)
            kind = "straight-line"
        else:
            files[name + "Region.lean"] = render_region_skeleton(cfg, span, pc, rows)
            kind = "public-loop"
        for fname, content in files.items():
            (out_dir / fname).write_text(content, encoding="utf-8")
        generated.append({"symbol": sym, "module": name, "kind": kind, "words": len(rows), "loops": len(loops)})

    return generated, skipped


def main():
    ap = argparse.ArgumentParser(description="D2907 generic listing->walk Lean generator")
    ap.add_argument("--listings", required=True, help="Input listings.json from ct_kernel_build.py")
    ap.add_argument("--out-dir", required=True, help="Output directory for never-tracked generated .lean files")
    ap.add_argument("--ns", default="CertiFFI.Programs.CTKernel.Generated", help="Target Lean namespace")
    ap.add_argument("--import-prefix", default="CertiFFI.Programs.CTKernel.Generated", help="Target Lean import prefix")
    ap.add_argument("--only", default="", help="Optional comma-separated subset of symbols")
    ap.add_argument("--static-import", default="", help="Optional Lean module providing StaticAt/checks for <Fn>Facts.lean")
    ap.add_argument("--skip-unknown", action="store_true", help="Skip functions containing non-DIT words (for incremental kernel bring-up)")
    args = ap.parse_args()

    only = {s.strip() for s in args.only.split(",") if s.strip()} if args.only else None
    generated, skipped = generate_from_listings(
        Path(args.listings),
        Path(args.out_dir),
        args.ns,
        args.import_prefix,
        only_symbols=only,
        skip_unknown=args.skip_unknown,
        static_import=args.static_import,
    )
    print(json.dumps({
        "status": "OK",
        "generated_count": len(generated),
        "skipped_count": len(skipped),
        "straight_line": sum(1 for g in generated if g["kind"] == "straight-line"),
        "public_loop": sum(1 for g in generated if g["kind"] == "public-loop"),
        "skipped": skipped,
    }, indent=2))


if __name__ == "__main__":
    main()
