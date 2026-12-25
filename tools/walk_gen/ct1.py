# SPDX-License-Identifier: Apache-2.0
"""Narrow DIT (D2892) + segregated CT1 (D2909) classifier and Lean emitter (D2907 Stage C)."""

from dataclasses import dataclass
import argparse
import hashlib
import json
from pathlib import Path
from typing import Dict, Optional, Sequence, Tuple, Union

from .encodings import Row, require
from .render import EmitConfig, Span, cases, module

# Pinned sha256 of the 66-row signed narrow DIT table (D2892).
DIT_TABLE_SHA256 = "9d59dd6802844a3da98c66c946504372a78c1f33659df5ee3def99c206fde4e3"

# Segregated non-DIT architectural rules (D2909 + public control + DIT/SSBS/SB envelope).
# Bit-for-bit identical to CertiFFI.Card.Walk.TwoRunTable.segregatedRules.
# Opcodes below 0x15000000 use shifted constants to stay clear of A6-PINMAP address literals.
SEGREGATED_RULES: Tuple[Tuple[str, str, int, int], ...] = (
    # publicConst (D2909): split 64-bit / 32-bit so 32-bit hw>=2 (UNDEF) is excluded at mask level
    ("publicConst", "MOVZ 64-bit", 0xFF800000, 0xD2800000),
    ("publicConst", "MOVZ 32-bit", 0xFFC00000, 0x52800000),
    ("publicConst", "MOVN 64-bit", 0xFF800000, 0x92800000),
    ("publicConst", "MOVN 32-bit", 0xFFC00000, (0x128 << 20)),
    ("publicConst", "MOVK 64-bit", 0xFF800000, 0xF2800000),
    ("publicConst", "MOVK 32-bit", 0xFFC00000, 0x72800000),
    # publicAddr (D2909): PC-relative public address calculation
    ("publicAddr", "ADRP", 0x9F000000, 0x90000000),
    ("publicAddr", "ADR", 0x9F000000, (0x10 << 24)),
    # control: public-only branches and exact RET X30 (CT0 enforces public targets/conditions)
    ("control", "B", 0xFC000000, (0x14 << 24)),
    ("control", "BL", 0xFC000000, 0x94000000),
    ("control", "B.cond", 0xFF000010, 0x54000000),
    ("control", "CBZ", 0x7F000000, 0x34000000),
    ("control", "CBNZ", 0x7F000000, 0x35000000),
    ("control", "TBZ", 0x7F000000, 0x36000000),
    ("control", "TBNZ", 0x7F000000, 0x37000000),
    ("control", "RET X30", 0xFFFFFFFF, 0xD65F03C0),
    # envelope: DIT/SSBS state read/write (imm1 in {0,1}) and speculation barrier
    ("envelope", "MRS DIT", 0xFFFFFFE0, 0xD53B42A0),
    ("envelope", "MSR DIT", 0xFFFFFFE0, 0xD51B42A0),
    ("envelope", "MSR DIT #imm", 0xFFFFFEFF, 0xD503405F),
    ("envelope", "MRS SSBS", 0xFFFFFFE0, 0xD53B42C0),
    ("envelope", "MSR SSBS", 0xFFFFFFE0, 0xD51B42C0),
    ("envelope", "MSR SSBS #imm", 0xFFFFFEFF, 0xD503403F),
    ("envelope", "SB", 0xFFFFFFFF, 0xD50330FF),
)


def decode_bitmasks_valid(n_bit: int, imms: int, is_64: bool) -> bool:
    """Exact Arm ARM DecodeBitMasks validity check (rejects reserved UNDEF encodings)."""
    if not is_64 and n_bit != 0:
        return False
    combined = (n_bit << 6) | ((~imms) & 0x3F)
    if combined == 0:
        return False
    highest = combined.bit_length() - 1
    if highest < 1:
        return False
    levels = (1 << highest) - 1
    return (imms & levels) != levels


def dit_row_guard_ok(word: int, form: str) -> bool:
    """Reject UNDEF and CONSTRAINED-UNPREDICTABLE sub-encodings within a signed DIT mask row.
    Matches CertiFFI.Card.Walk.TwoRunTable.SubGuard.ok and ct_listing_check.py bit-for-bit."""
    sf = (word >> 31) & 1
    imm6_hi = (word >> 15) & 1
    shift = (word >> 22) & 3

    if form in (
        "ORN (shifted register)", "BIC (shifted register)", "AND (shifted register)",
        "ORR (shifted register)", "ANDS (shifted register)", "EOR (shifted register)",
    ):
        return not (sf == 0 and imm6_hi == 1)

    if form in (
        "SUB (shifted register)", "ADD (shifted register)",
        "SUBS (shifted register)", "ADDS (shifted register)",
    ):
        return shift != 3 and not (sf == 0 and imm6_hi == 1)

    if form == "ADD (extended register)":
        return ((word >> 10) & 7) <= 4

    if form in ("AND (immediate, 64-bit)", "ORR (immediate, 64-bit)", "EOR (immediate, 64-bit)"):
        return decode_bitmasks_valid((word >> 22) & 1, (word >> 10) & 0x3F, is_64=True)

    if form in ("AND (immediate, 32-bit)", "ORR (immediate, 32-bit)", "EOR (immediate, 32-bit)"):
        return decode_bitmasks_valid((word >> 22) & 1, (word >> 10) & 0x3F, is_64=False)

    if form.startswith("LDP"):
        rt = word & 0x1F
        rt2 = (word >> 10) & 0x1F
        if rt == rt2:
            return False

    if (form.startswith("LDP") or form.startswith("STP")) and (
        "pre-index" in form or "post-index" in form
    ):
        rt = word & 0x1F
        rn = (word >> 5) & 0x1F
        rt2 = (word >> 10) & 0x1F
        if rn != 31 and (rt == rn or rt2 == rn):
            return False

    if form.startswith(("LDR ", "STR ", "LDRB ", "STRB ")) and (
        "pre-index" in form or "post-index" in form
    ):
        rt = word & 0x1F
        rn = (word >> 5) & 0x1F
        if rn != 31 and rt == rn:
            return False

    return True


@dataclass(frozen=True)
class DitRow:
    id: int
    form: str
    mask: int
    value: int
    verdict: str = "ACCEPT"

    def matches(self, word: int) -> bool:
        return (word & self.mask) == self.value and dit_row_guard_ok(word, self.form)


@dataclass(frozen=True)
class CT1Classification:
    category: str  # "dit" | "publicConst" | "publicAddr" | "control" | "envelope"
    dit_row_id: Optional[int]
    rule_index: int  # 0-based index into CertiFFI.Card.Walk.TwoRunTable.allClassRules
    form_name: str
    tag: str

    def lean_expr(self) -> str:
        if self.category == "dit":
            require(self.dit_row_id is not None, "dit classification missing row id")
            return f"some (.dit {self.dit_row_id})"
        return f"some .{self.category}"


def is_sve_sme_word(word: int) -> bool:
    """Matches CertiFFI.Grades.isSveSmeWordV2 (SVE, SME data-proc op0=0/bit31=1, MSR SVCR)."""
    op0 = (word >> 25) & 0xF
    return (
        (op0 == 0x2)
        or (((word >> 31) == 1) and (op0 == 0x0))
        or ((word & 0xFFFFF0FF) == 0xD503407F)
    )


def is_div_word(word: int) -> bool:
    """UDIV and SDIV, 32 and 64 bits (bit 10 tells them apart and is not in the mask)."""
    return (word & 0x7FE0F800) == 0x1AC00800


def load_dit_table(
    path: Union[str, Path],
    expected_sha256: Optional[str] = DIT_TABLE_SHA256,
) -> Tuple[DitRow, ...]:
    """Load and validate the signed narrow DIT TSV (fail-closed on digest or verdict mismatch)."""
    p = Path(path)
    raw = p.read_bytes()
    actual = hashlib.sha256(raw).hexdigest()
    if expected_sha256 is not None:
        require(
            actual == expected_sha256,
            f"signed DIT table sha256 mismatch for {p}: got {actual}, expected {expected_sha256}",
        )
    lines = raw.decode("utf-8").splitlines()
    require(len(lines) >= 2, f"signed DIT table {p} has no data rows")
    rows = []
    for idx, line in enumerate(lines[1:], 1):
        if not line.strip():
            continue
        parts = line.split("\t")
        require(len(parts) >= 6, f"signed DIT table {p} row {idx}: expected >= 6 columns")
        form, mask_s, val_s, verdict = parts[0], parts[1], parts[2], parts[5]
        require(verdict == "ACCEPT", f"signed DIT table {p} row {idx} ({form}): verdict={verdict!r}")
        mask = int(mask_s, 16)
        val = int(val_s, 16)
        require(0 <= mask < (1 << 32) and 0 <= val < (1 << 32), f"row {idx}: non-32-bit mask/val")
        require((val & mask) == val, f"row {idx} ({form}): value has bits outside mask")
        rows.append(DitRow(id=idx, form=form, mask=mask, value=val, verdict=verdict))
    require(len(rows) > 0, f"signed DIT table {p} yielded 0 rows")
    return tuple(rows)


def _coerce_dit_table(
    dit_table: Union[Sequence[DitRow], str, Path],
) -> Tuple[DitRow, ...]:
    if isinstance(dit_table, (str, Path)):
        return load_dit_table(dit_table)
    rows = tuple(dit_table)
    require(len(rows) > 0, "dit_table must be non-empty")
    return rows


def classify_word(
    word: int,
    dit_table: Union[Sequence[DitRow], str, Path],
    tag: str = "",
    where: str = "",
) -> CT1Classification:
    """Fail-closed narrow CT1 word classifier matching CertiFFI.Card.Walk.TwoRunTable.classifyWord."""
    loc = f" at {where}" if where else ""
    require(0 <= word < (1 << 32), f"word out of 32-bit range{loc}: {word:#x}")
    if is_sve_sme_word(word):
        raise ValueError(f"CT1 fail-closed: SVE/SME instruction {word:#010x}{loc}")
    if is_div_word(word):
        raise ValueError(f"CT1 fail-closed: variable-latency UDIV/SDIV {word:#010x}{loc}")

    table = _coerce_dit_table(dit_table)
    dit_hits = [(idx, r) for idx, r in enumerate(table) if r.matches(word)]
    seg_hits = [
        (len(table) + idx, cat, name)
        for idx, (cat, name, mask, val) in enumerate(SEGREGATED_RULES)
        if (word & mask) == val
    ]
    total_hits = len(dit_hits) + len(seg_hits)
    if total_hits == 0:
        raise ValueError(
            f"CT1 fail-closed: instruction {word:#010x} (tag={tag or '?'}) is not in the "
            f"signed narrow DIT table (non-UNDEF/CU) or segregated public/control/envelope classes{loc}"
        )
    require(
        total_hits == 1,
        f"CT1 fail-closed: ambiguous classification for {word:#010x}{loc}: "
        f"dit={dit_hits}, seg={seg_hits}",
    )
    if dit_hits:
        ridx, r = dit_hits[0]
        return CT1Classification(
            category="dit", dit_row_id=r.id, rule_index=ridx, form_name=r.form, tag=tag
        )
    ridx, cat, name = seg_hits[0]
    return CT1Classification(
        category=cat, dit_row_id=None, rule_index=ridx, form_name=name, tag=tag
    )


def classify_row(
    row: Row,
    dit_table: Union[Sequence[DitRow], str, Path],
    where: str = "",
) -> CT1Classification:
    """Classify a decoded walk_gen Row against the signed narrow DIT table (fail-closed)."""
    return classify_word(row.word, dit_table, tag=row.tag, where=where)


def summarize_classes(classes: Sequence[CT1Classification]) -> Dict[str, int]:
    counts: Dict[str, int] = {
        "dit": 0,
        "publicConst": 0,
        "publicAddr": 0,
        "control": 0,
        "envelope": 0,
    }
    for c in classes:
        counts[c.category] += 1
    return counts


def _render_ct1_classified(
    cfg: EmitConfig,
    span: Span,
    classified: Tuple[CT1Classification, ...],
    table_len: int,
    use_facts: bool = True,
) -> str:
    counts = summarize_classes(classified)
    tworun_imp = getattr(cfg, "tworun_import", "") or "CertiFFI.Card.Walk.TwoRunTable"
    imports = [cfg.import_prefix + "." + span.name]
    if use_facts:
        imports.append(cfg.import_prefix + "." + span.name + "Facts")
    imports.append(tworun_imp)
    summary = ", ".join(
        f"{k}={counts[k]}" for k in ("dit", "publicConst", "publicAddr", "control", "envelope")
    )
    body = [
        f"/-! Narrow CT1 static classification for `{span.symbol}` ({len(classified)} words: {summary}).",
        f"Signed DIT table sha256: `{DIT_TABLE_SHA256}` ({table_len} ACCEPT rows). -/",
        "",
        cases("ct1RuleIdx", "Nat", [str(c.rule_index) for c in classified]),
        cases(
            "ct1Classes",
            "Option CertiFFI.Card.Walk.TwoRunTable.CT1Class",
            [c.lean_expr() for c in classified],
        ),
        "theorem ct1_rules_ok :",
        "    (List.range count).all",
        "      (fun i => CertiFFI.Card.Walk.TwoRunTable.ruleMatchesAt (ct1RuleIdx i) (words i)) = true := by",
        "  decide +kernel",
        "",
        "theorem ct1_classes_align :",
        "    (List.range count).all",
        "      (fun i => CertiFFI.Card.Walk.TwoRunTable.ruleClassAt (ct1RuleIdx i) == ct1Classes i) = true := by",
        "  decide +kernel",
        "",
    ]
    if use_facts:
        body.extend([
            "theorem ct1_spec : CertiFFI.Card.Walk.TwoRunTable.CT1ListingSpec listing :=",
            "  CertiFFI.Card.Walk.TwoRunTable.ct1ListingSpec_of_valid_and_ruleIndices",
            "    (fun _ hi => (facts hi).toValidAt) ct1_rules_ok",
        ])
    else:
        body.extend([
            "theorem ct1_text_ok :",
            "    (List.range count).all listing.check = true := by",
            "  decide +kernel",
            "",
            "theorem ct1_spec : CertiFFI.Card.Walk.TwoRunTable.CT1ListingSpec listing :=",
            "  CertiFFI.Card.Walk.TwoRunTable.ct1ListingSpec_of_valid_and_ruleIndices",
            "    (fun _ hi => CertiFFI.Card.Walk.Listing.Text.valid ct1_text_ok hi) ct1_rules_ok",
        ])
    body.extend([
        "",
        "theorem ct1_classes_eq {i : Nat} (hi : i < count) :",
        "    CertiFFI.Card.Walk.TwoRunTable.classifyWord (words i) = ct1Classes i := by",
        "  have h1 := CertiFFI.Card.Walk.TwoRunTable.classifyWord_eq_of_ruleIndices (t := listing) ct1_rules_ok hi",
        "  have h2 := beq_iff_eq.mp (List.all_eq_true.mp ct1_classes_align i (List.mem_range.mpr hi))",
        "  exact h1.trans h2",
        "",
        "theorem ct1_no_svesme {i : Nat} (hi : i < count) :",
        "    CertiFFI.Grades.isSveSmeWord (words i) = false :=",
        "  ct1_spec.noSveSme hi",
        "",
        "theorem ct1_no_svesme_v2 {i : Nat} (hi : i < count) :",
        "    CertiFFI.Grades.isSveSmeWordV2 (words i) = false :=",
        "  ct1_spec.noSveSmeV2 hi",
        "",
        "theorem ct1_no_fpsimd {i : Nat} (hi : i < count) :",
        "    CertiFFI.Grades.isFpSimdWord (words i) = false :=",
        "  ct1_spec.noFpSimd hi",
        "",
        "theorem ct1_not_div {i : Nat} (hi : i < count) :",
        "    (words i &&& 0x7fe0f800#32) ≠ 0x1ac00800#32 :=",
        "  ct1_spec.notDiv hi",
        "",
        "theorem ct1_is_dit_word {i : Nat} (hi : i < count) :",
        "    CertiFFI.Grades.isDitWord (words i) = true :=",
        "  ct1_spec.isDitWord hi",
        "",
        "theorem ct1_ct0V_of_stepPairs",
        "    {real : Type} [Sail.SailReal real]",
        "    {inv : IsaWitness.Std.Cycle.InventoryWitnesses}",
        "    {er : Sail.ConcurrencyInterfaceV1.Event → Sail.ConcurrencyInterfaceV1.Event}",
        "    {L : Nat → IsaWitness.Std.TwoRun.SLab} {N : Nat}",
        "    (hlock : CertiFFI.Card.Rules.Release.TwoRun.LockstepV real inv L N)",
        "    (hst : ∀ i, i < N →",
        "      CertiFFI.Card.Rules.Release.TwoRun.StepPair er",
        "        (IsaWitness.Std.Cycle.UserCycle real inv) (L i) (L (i + 1))) :",
        "    CertiFFI.Card.Walk.TwoRunTable.CT1ListingSpec listing ∧",
        "      CertiFFI.Card.Rules.Release.TwoRun.CT0ClaimV real inv er L N :=",
        "  CertiFFI.Card.Walk.TwoRunTable.ct1_and_ct0V_of_stepPairs ct1_spec hlock hst",
    ])
    return module(cfg.ns, span.name, imports, "\n".join(body))


def render_ct1(
    cfg: EmitConfig,
    span: Span,
    rows: Tuple[Row, ...],
    dit_table: Union[Sequence[DitRow], str, Path],
    use_facts: bool = True,
) -> str:
    """Emit `<Fn>CT1.lean` via `walk_gen.render.module`, failing closed on any inadmissible word."""
    require(len(rows) > 0, f"render_ct1: empty listing for {span.symbol}")
    table = _coerce_dit_table(dit_table)
    classified = tuple(
        classify_row(r, table, where=f"{span.symbol}[{i}]")
        for i, r in enumerate(rows)
    )
    return _render_ct1_classified(cfg, span, classified, len(table), use_facts=use_facts)


def render_ct1_from_words(
    cfg: EmitConfig,
    span: Span,
    words: Sequence[int],
    dit_table: Union[Sequence[DitRow], str, Path],
    use_facts: bool = True,
) -> str:
    """Emit `<Fn>CT1.lean` directly from raw 32-bit instruction words (fail-closed)."""
    require(len(words) > 0, f"render_ct1_from_words: empty listing for {span.symbol}")
    table = _coerce_dit_table(dit_table)
    classified = tuple(
        classify_word(w, table, where=f"{span.symbol}[{i}]")
        for i, w in enumerate(words)
    )
    return _render_ct1_classified(cfg, span, classified, len(table), use_facts=use_facts)


def render_ct1_bundle(
    cfg: EmitConfig,
    bundle_name: str,
    spans: Sequence[Span],
) -> str:
    """Emit `<BundleName>.lean` aggregating per-function `<Fn>CT1.lean` cards into a single
    `CT1Lift.CT1KernelCert allListings` via O(N) linear `ct1KernelCert_cons`."""
    require(len(spans) > 0, f"render_ct1_bundle: empty span list for {bundle_name}")
    imports = [cfg.import_prefix + "." + s.name + "CT1" for s in spans] + [
        "CertiFFI.Card.Walk.CT1Lift",
    ]
    listings_items = ",\n  ".join(f"{cfg.ns}.{s.name}.listing" for s in spans)
    cert_expr = "CertiFFI.Card.Walk.CT1Lift.ct1KernelCert_nil"
    for s in reversed(spans):
        cert_expr = (
            f"CertiFFI.Card.Walk.CT1Lift.ct1KernelCert_cons\n"
            f"    {cfg.ns}.{s.name}.ct1_spec\n"
            f"    ({cert_expr})"
        )
    body = [
        f"/-! Aggregate CT1 call-graph certificate across {len(spans)} functions.",
        f"Signed DIT table sha256: `{DIT_TABLE_SHA256}`. -/",
        "",
        "def allListings : List CertiFFI.Card.Walk.Listing.Text := [",
        f"  {listings_items}",
        "]",
        "",
        "def kernelImage : List (BitVec 64 × BitVec 32) :=",
        "  CertiFFI.Card.Walk.CT1Lift.kernelImagePairs allListings",
        "",
        "theorem all_ct1_cert : CertiFFI.Card.Walk.CT1Lift.CT1KernelCert allListings :=",
        f"  {cert_expr}",
        "",
        "theorem all_no_svesme_v2 {pc : BitVec 64} {w : BitVec 32}",
        "    (hl : CertiFFI.Grades.lookupWord kernelImage pc = some w) :",
        "    CertiFFI.Grades.isSveSmeWordV2 w = false :=",
        "  all_ct1_cert.lookup_noSveSmeV2 hl",
        "",
        "theorem all_no_fpsimd {pc : BitVec 64} {w : BitVec 32}",
        "    (hl : CertiFFI.Grades.lookupWord kernelImage pc = some w) :",
        "    CertiFFI.Grades.isFpSimdWord w = false :=",
        "  all_ct1_cert.lookup_noFpSimd hl",
        "",
        "theorem all_not_div {pc : BitVec 64} {w : BitVec 32}",
        "    (hl : CertiFFI.Grades.lookupWord kernelImage pc = some w) :",
        "    (w &&& 0x7fe0f800#32) ≠ 0x1ac00800#32 :=",
        "  all_ct1_cert.lookup_notDiv hl",
        "",
        "theorem all_is_dit_word {pc : BitVec 64} {w : BitVec 32}",
        "    (hl : CertiFFI.Grades.lookupWord kernelImage pc = some w) :",
        "    CertiFFI.Grades.isDitWord w = true :=",
        "  all_ct1_cert.lookup_isDitWord hl",
        "",
        "theorem all_not_runUsesFpSimd {obs : CertiFFI.Grades.TraceObs} :",
        "    ¬ CertiFFI.Grades.runUsesFpSimd kernelImage obs :=",
        "  all_ct1_cert.not_runUsesFpSimd",
    ]
    return module(cfg.ns, bundle_name, imports, "\n".join(body))


def camel_name(sym: str) -> str:
    return "".join(part.capitalize() for part in sym.split("_") if part)


def generate_ct1_bundle(
    listings_path: Path,
    out_dir: Path,
    ns: str,
    import_prefix: str,
    dit_table: Union[Sequence[DitRow], str, Path],
    bundle_name: str = "AllCT1",
    only_symbols: Optional[Sequence[str]] = None,
    use_facts: bool = True,
) -> Dict[str, object]:
    """Generate `<Fn>CT1.lean` for every function in a `listings.json` file plus an aggregate
    `<BundleName>.lean` certificate (`CT1KernelCert`). Fails closed on any inadmissible word."""
    data = json.loads(Path(listings_path).read_text(encoding="utf-8"))
    table = _coerce_dit_table(dit_table)
    cfg = EmitConfig(ns=ns, import_prefix=import_prefix)
    out_dir = Path(out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    only_set = set(only_symbols) if only_symbols else None

    spans = []
    totals: Dict[str, int] = {
        "dit": 0,
        "publicConst": 0,
        "publicAddr": 0,
        "control": 0,
        "envelope": 0,
    }
    fn_summaries = []
    for fn in data["functions"]:
        sym = fn["name"]
        if only_set is not None and sym not in only_set:
            continue
        words = [w["word"] for w in fn["words"]]
        name = camel_name(sym)
        span = Span(name, sym, len(words), len(words), name + "Text", sym, "")
        classified = tuple(
            classify_word(w, table, where=f"{sym}[{i}]")
            for i, w in enumerate(words)
        )
        counts = summarize_classes(classified)
        for k, v in counts.items():
            totals[k] += v
        lean_src = _render_ct1_classified(
            cfg, span, classified, len(table), use_facts=use_facts
        )
        (out_dir / f"{name}CT1.lean").write_text(lean_src, encoding="utf-8")
        spans.append(span)
        fn_summaries.append({"symbol": sym, "module": name, "words": len(words), "counts": counts})

    require(len(spans) > 0, f"generate_ct1_bundle: no matching functions in {listings_path}")
    bundle_src = render_ct1_bundle(cfg, bundle_name, spans)
    (out_dir / f"{bundle_name}.lean").write_text(bundle_src, encoding="utf-8")
    return {
        "status": "OK",
        "dit_table_sha256": DIT_TABLE_SHA256,
        "function_count": len(spans),
        "total_words": sum(totals.values()),
        "counts": totals,
        "bundle_module": f"{import_prefix}.{bundle_name}",
        "functions": fn_summaries,
    }


def main() -> None:
    ap = argparse.ArgumentParser(description="Generate per-function CT1 cards + CT1KernelCert bundle")
    ap.add_argument("--listings", required=True, help="Input listings.json")
    ap.add_argument("--dit-table", required=True, help="Signed narrow DIT TSV (sha256-verified)")
    ap.add_argument("--out-dir", required=True, help="Output directory for never-tracked .lean files")
    ap.add_argument("--ns", required=True, help="Target Lean namespace")
    ap.add_argument("--import-prefix", required=True, help="Target Lean import prefix")
    ap.add_argument("--bundle-name", default="AllCT1", help="Aggregate bundle module name")
    ap.add_argument("--only", default="", help="Optional comma-separated symbol subset")
    args = ap.parse_args()
    only = [s.strip() for s in args.only.split(",") if s.strip()] if args.only else None
    result = generate_ct1_bundle(
        Path(args.listings),
        Path(args.out_dir),
        args.ns,
        args.import_prefix,
        Path(args.dit_table),
        bundle_name=args.bundle_name,
        only_symbols=only,
    )
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
