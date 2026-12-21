# SPDX-License-Identifier: Apache-2.0
"""Generic relational CT0 (RelContract + LockstepCert -> CT0ClaimV) emitter (D2934)."""

import argparse
import json
import sys
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

if __package__ in (None, ""):
    _TOOLS_DIR = Path(__file__).resolve().parents[1]
    if str(_TOOLS_DIR) not in sys.path:
        sys.path.insert(0, str(_TOOLS_DIR))
    from walk_gen.emit_walk import (
        detect_back_edges,
        detect_calls,
        is_serial_loops,
        is_serial_sese_loops,
    )
    from walk_gen.encodings import Row, decode, require
    from walk_gen.kernel_encodings import ALL_ENCODINGS
    from walk_gen.render import EmitConfig, Span, module
else:
    from .emit_walk import (
        detect_back_edges,
        detect_calls,
        is_serial_loops,
        is_serial_sese_loops,
    )
    from .encodings import Row, decode, require
    from .kernel_encodings import ALL_ENCODINGS
    from .render import EmitConfig, Span, module


def _camel_name(sym: str) -> str:
    return "".join(part.capitalize() for part in sym.split("_") if part)


def render_ct0_straight(cfg: EmitConfig, span: Span, pc: int, rows: Tuple[Row, ...]) -> str:
    """Emit `<Fn>CT0.lean` for a straight-line function (zero local branches/loops):
    provides `ct0_rel_walk` (`Region.RelContract`), `ct0_lockstep_walk` (`LockstepCert`),
    and `ct0_claimV_walk` (canonical `CT0ClaimV`)."""
    require(len(rows) > 0, f"render_ct0_straight: empty listing for {span.symbol}")
    calls = detect_calls(rows)
    imports = [
        cfg.import_prefix + "." + span.name,
        "CertiFFI.Card.Walk.RegionRelLoop",
    ]
    body = [
        f"open {cfg.ns}.{span.name}",
        "open Sail Sail.ConcurrencyInterfaceV1",
        "open CertiFFI.Card.Walk.Region",
        "open CertiFFI.Card.Walk.RegionRelLoop",
        "open CertiFFI.Card.Rules.Release.TwoRun",
        "open IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Cycle IsaWitness.Std.UserView",
        "",
        f"/-! Straight-line relational CT0 composition for `{span.symbol}` ({len(rows)} words). -/",
        "",
        "def pcAt (base : BitVec 64) (i : Nat) : BitVec 64 :=",
        "  base + entry + BitVec.ofNat 64 (4 * i)",
        f"def callIndices : List Nat := {calls}",
        "",
        "/-- Straight-line `Region.RelContract` composition across all `count - 1` steps. -/",
        "theorem ct0_rel_walk (E : Env) (base : BitVec 64)",
        "    (Inv : Nat → State → Prop) (Rel : Nat → State → State → Prop)",
        "    (Obs : State → State → State → State → Prop)",
        "    (obsRefl : ∀ s₁ s₂, Rel 0 s₁ s₂ → Obs s₁ s₁ s₂ s₂)",
        "    (obsTrans : ∀ s₁ m₁ t₁ s₂ m₂ t₂,",
        "      Obs s₁ m₁ s₂ m₂ → Obs m₁ t₁ m₂ t₂ → Obs s₁ t₁ s₂ t₂)",
        "    (steps : ∀ i : Nat, i + 1 < count →",
        "      RelContract E (pcAt base i) (pcAt base (i + 1))",
        "        (Inv i) (Inv (i + 1)) (Rel i) (Rel (i + 1)) Obs) :",
        "    RelContract E (pcAt base 0) (pcAt base (count - 1))",
        "      (Inv 0) (Inv (count - 1)) (Rel 0) (Rel (count - 1)) Obs :=",
        "  relContract_chain E (pcAt base) Inv Rel Obs obsRefl obsTrans (count - 1)",
        "    (by intro i hi; exact steps i (by omega))",
        "",
        "/-- Straight-line `LockstepCert` composition across all `count - 1` steps. -/",
        "def ct0_lockstep_walk {real : Type} [SailReal real]",
        "    {inv : InventoryWitnesses} {er : Event → Event}",
        "    (S : Nat → SLab)",
        "    (steps : ∀ i : Nat, i + 1 < count →",
        "      LockstepCert real inv er (S i) (S (i + 1))) :",
        "    LockstepCert real inv er (S 0) (S (count - 1)) :=",
        "  LockstepCert.chain S (count - 1) (by intro i hi; exact steps i (by omega))",
        "",
        "/-- Direct canonical `CT0ClaimV` extraction for straight-line lockstep execution. -/",
        "theorem ct0_claimV_walk {real : Type} [SailReal real]",
        "    {inv : InventoryWitnesses} {er : Event → Event}",
        "    (S : Nat → SLab)",
        "    (steps : ∀ i : Nat, i + 1 < count →",
        "      LockstepCert real inv er (S i) (S (i + 1))) :",
        "    CT0ClaimV real inv er",
        "      (ct0_lockstep_walk S steps).sched (ct0_lockstep_walk S steps).steps :=",
        "  (ct0_lockstep_walk S steps).toCT0ClaimV",
    ]
    return module(cfg.ns, span.name + "CT0", imports, "\n".join(body))


def render_ct0_region(cfg: EmitConfig, span: Span, pc: int, rows: Tuple[Row, ...]) -> str:
    """Emit `<Fn>CT0.lean` for a public-loop function: auto-detects serial SESE loops and
    public-determined forward guards, emitting `ct0_rel_region` (`Region.RelContract`) plus
    `LockstepCert` loop/region combinators yielding `CT0ClaimV`."""
    require(len(rows) > 0, f"render_ct0_region: empty listing for {span.symbol}")
    loops = detect_back_edges(rows)
    calls = detect_calls(rows)
    count = len(rows)
    imports = [
        cfg.import_prefix + "." + span.name,
        "CertiFFI.Card.Walk.RegionRelLoop",
    ]
    spans_lit = "[" + ", ".join(f"({h}, {l})" for h, l in loops) + "]"
    body = [
        f"open {cfg.ns}.{span.name}",
        "open Sail Sail.ConcurrencyInterfaceV1",
        "open CertiFFI.Card.Walk.Region",
        "open CertiFFI.Card.Walk.RegionRelLoop",
        "open CertiFFI.Card.Rules.Release.TwoRun",
        "open IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Cycle IsaWitness.Std.UserView",
        "",
        f"/-! Public-loop relational CT0 composition for `{span.symbol}` ({count} words). -/",
        "",
        "def pcAt (base : BitVec 64) (i : Nat) : BitVec 64 :=",
        "  base + entry + BitVec.ofNat 64 (4 * i)",
        f"def loopSpans : List (Nat × Nat) := {spans_lit}",
        f"def callIndices : List Nat := {calls}",
        "",
    ]

    serial_ok = False
    guards: List[Optional[Tuple[int, int]]] = []
    if is_serial_loops(loops, count):
        k_loops = len(loops)
        prev_merge = 0
        for idx, (head, latch) in enumerate(loops):
            next_head = loops[idx + 1][0] if idx + 1 < k_loops else count - 1
            gd = None
            for g in range(prev_merge, head):
                row = rows[g]
                if row.flow == "branch" and row.targets:
                    tgt = row.targets[0]
                    if latch < tgt <= next_head:
                        gd = (g, tgt)
                        break
            guards.append(gd)
            prev_merge = gd[1] if gd is not None else latch + 1
        serial_ok = is_serial_sese_loops(rows, loops, guards, count)

    if serial_ok:
        k_loops = len(loops)
        for idx, (head, latch) in enumerate(loops):
            gd = guards[idx]
            body.extend([
                f"abbrev loop{idx}Head : Nat := {head}",
                f"abbrev loop{idx}Latch : Nat := {latch}",
                f"abbrev loop{idx}Exit : Nat := {latch + 1}",
            ])
            if gd is not None:
                body.extend([
                    f"abbrev loop{idx}Guard : Nat := {gd[0]}",
                    f"abbrev loop{idx}Merge : Nat := {gd[1]}",
                ])
        body.append("")

        n_params = " ".join(f"N{i}" for i in range(k_loops))
        inv_params = " ".join(f"Inv{i}" for i in range(k_loops))
        rel_params = " ".join(f"Rel{i}" for i in range(k_loops))
        state_preds = ["Pre", "Post"]
        rel_preds = ["PreRel", "PostRel"]
        for i in range(k_loops):
            if guards[i] is not None:
                state_preds.extend([f"GuardPre{i}", f"SkipCond{i}"])
                rel_preds.append(f"GuardRel{i}")
                if guards[i][1] > loops[i][1] + 1:
                    state_preds.append(f"InnerPost{i}")
                    rel_preds.append(f"InnerRel{i}")
            state_preds.append(f"Post{i}")
            rel_preds.append(f"PostRel{i}")

        body.extend([
            f"/-- Serial {k_loops}-loop relational CT0 `Region.RelContract` composition. -/",
            "theorem ct0_rel_region (E : Env) (base : BitVec 64)",
            f"    ({n_params} : Nat)",
            f"    ({' '.join(state_preds)} : State → Prop)",
            f"    ({' '.join(rel_preds)} : State → State → Prop)",
            f"    ({inv_params} : Nat → State → Prop)",
            f"    ({rel_params} : Nat → State → State → Prop)",
            "    (Obs : State → State → State → State → Prop)",
            "    (obsRefl : ∀ s₁ s₂, Obs s₁ s₁ s₂ s₂)",
            "    (obsTrans : ∀ s₁ m₁ t₁ s₂ m₂ t₂,",
            "      Obs s₁ m₁ s₂ m₂ → Obs m₁ t₁ m₂ t₂ → Obs s₁ t₁ s₂ t₂)",
        ])

        first_entry = "loop0Guard" if guards[0] is not None else "loop0Head"
        first_pre = "GuardPre0" if guards[0] is not None else "(Inv0 N0)"
        first_rel = "GuardRel0" if guards[0] is not None else "(Rel0 N0)"
        body.append(
            f"    (hFront : RelContract E (pcAt base 0) (pcAt base {first_entry})"
            f" Pre {first_pre} PreRel {first_rel} Obs)"
        )

        for idx in range(k_loops):
            gd = guards[idx]
            latch = loops[idx][1]
            if gd is not None:
                merge = gd[1]
                exit_post = f"InnerPost{idx}" if merge > latch + 1 else f"Post{idx}"
                exit_rel = f"InnerRel{idx}" if merge > latch + 1 else f"PostRel{idx}"
                body.extend([
                    f"    (hPubSkip{idx} : ∀ s₁ s₂, GuardPre{idx} s₁ → GuardPre{idx} s₂ →"
                    f" GuardRel{idx} s₁ s₂ → (SkipCond{idx} s₁ ↔ SkipCond{idx} s₂))",
                    f"    (hSkip{idx} : RelContract E (pcAt base loop{idx}Guard)"
                    f" (pcAt base loop{idx}Merge)"
                    f" (fun s => GuardPre{idx} s ∧ SkipCond{idx} s) Post{idx}"
                    f" GuardRel{idx} PostRel{idx} Obs)",
                    f"    (hEnter{idx} : RelContract E (pcAt base loop{idx}Guard)"
                    f" (pcAt base loop{idx}Head)"
                    f" (fun s => GuardPre{idx} s ∧ ¬ SkipCond{idx} s) (Inv{idx} N{idx})"
                    f" GuardRel{idx} (Rel{idx} N{idx}) Obs)",
                    f"    (hBack{idx} : ∀ k, k < N{idx} →"
                    f" RelContract E (pcAt base loop{idx}Head) (pcAt base loop{idx}Head)"
                    f" (Inv{idx} (k + 1)) (Inv{idx} k) (Rel{idx} (k + 1)) (Rel{idx} k) Obs)",
                    f"    (hExit{idx} : RelContract E (pcAt base loop{idx}Head)"
                    f" (pcAt base loop{idx}Exit)"
                    f" (Inv{idx} 0) {exit_post} (Rel{idx} 0) {exit_rel} Obs)",
                ])
                if merge > latch + 1:
                    body.append(
                        f"    (hAfter{idx} : RelContract E (pcAt base loop{idx}Exit)"
                        f" (pcAt base loop{idx}Merge)"
                        f" InnerPost{idx} Post{idx} InnerRel{idx} PostRel{idx} Obs)"
                    )
                cur_end = f"loop{idx}Merge"
            else:
                body.extend([
                    f"    (hBack{idx} : ∀ k, k < N{idx} →"
                    f" RelContract E (pcAt base loop{idx}Head) (pcAt base loop{idx}Head)"
                    f" (Inv{idx} (k + 1)) (Inv{idx} k) (Rel{idx} (k + 1)) (Rel{idx} k) Obs)",
                    f"    (hExit{idx} : RelContract E (pcAt base loop{idx}Head)"
                    f" (pcAt base loop{idx}Exit)"
                    f" (Inv{idx} 0) Post{idx} (Rel{idx} 0) PostRel{idx} Obs)",
                ])
                cur_end = f"loop{idx}Exit"

            if idx + 1 < k_loops:
                nxt_entry = (
                    f"loop{idx+1}Guard" if guards[idx + 1] is not None else f"loop{idx+1}Head"
                )
                nxt_pre = (
                    f"GuardPre{idx+1}" if guards[idx + 1] is not None else f"(Inv{idx+1} N{idx+1})"
                )
                nxt_rel = (
                    f"GuardRel{idx+1}" if guards[idx + 1] is not None else f"(Rel{idx+1} N{idx+1})"
                )
                body.append(
                    f"    (hGap{idx}_{idx+1} : RelContract E (pcAt base {cur_end})"
                    f" (pcAt base {nxt_entry}) Post{idx} {nxt_pre} PostRel{idx} {nxt_rel} Obs)"
                )

        last_end = (
            f"loop{k_loops-1}Merge" if guards[k_loops - 1] is not None else f"loop{k_loops-1}Exit"
        )
        body.extend([
            f"    (hTail : RelContract E (pcAt base {last_end}) (pcAt base (count - 1))"
            f" Post{k_loops-1} Post PostRel{k_loops-1} PostRel Obs) :",
            "    RelContract E (pcAt base 0) (pcAt base (count - 1)) Pre Post PreRel PostRel Obs := by",
            "  refine RelContract.seq obsTrans hFront ?_",
        ])
        for idx in range(k_loops):
            gd = guards[idx]
            latch = loops[idx][1]
            if gd is not None:
                merge = gd[1]
                if merge == latch + 1:
                    step = (
                        f"(relContract_guarded_loop E (pcAt base loop{idx}Guard)"
                        f" (pcAt base loop{idx}Head) (pcAt base loop{idx}Merge)"
                        f" GuardPre{idx} Post{idx} GuardRel{idx} PostRel{idx}"
                        f" SkipCond{idx} hPubSkip{idx} Inv{idx} Rel{idx} Obs"
                        f" (fun s₁ s₂ _ => obsRefl s₁ s₂) obsTrans N{idx}"
                        f" hSkip{idx} hEnter{idx} hBack{idx} hExit{idx})"
                    )
                else:
                    dw = (
                        f"(relContract_dowhile E (pcAt base loop{idx}Head)"
                        f" (pcAt base loop{idx}Exit) Inv{idx} Rel{idx}"
                        f" InnerPost{idx} InnerRel{idx} Obs"
                        f" (fun s₁ s₂ _ => obsRefl s₁ s₂) obsTrans N{idx}"
                        f" hBack{idx} hExit{idx})"
                    )
                    step = (
                        f"(RelContract.branch SkipCond{idx} hPubSkip{idx} hSkip{idx}"
                        f" (RelContract.seq obsTrans hEnter{idx}"
                        f" (RelContract.seq obsTrans {dw} hAfter{idx})))"
                    )
            else:
                step = (
                    f"(relContract_dowhile E (pcAt base loop{idx}Head)"
                    f" (pcAt base loop{idx}Exit) Inv{idx} Rel{idx}"
                    f" Post{idx} PostRel{idx} Obs"
                    f" (fun s₁ s₂ _ => obsRefl s₁ s₂) obsTrans N{idx}"
                    f" hBack{idx} hExit{idx})"
                )
            body.append(f"  refine RelContract.seq obsTrans {step} ?_")
            if idx + 1 < k_loops:
                body.append(f"  refine RelContract.seq obsTrans hGap{idx}_{idx+1} ?_")
        body.append("  exact hTail")

        # Pure unguarded serial loops also get direct LockstepCert -> CT0ClaimV composition!
        if all(g is None for g in guards):
            s_params = " ".join(f"S{i}" for i in range(k_loops))
            post_s = " ".join(f"SPost{i}" for i in range(k_loops))
            body.extend([
                "",
                f"/-- Serial {k_loops}-loop `LockstepCert` composition yielding `CT0ClaimV`. -/",
                "def ct0_lockstep_region {real : Type} [SailReal real]",
                "    {inv : InventoryWitnesses} {er : Event → Event}",
                f"    ({n_params} : Nat) (SPre SPost {post_s} : SLab)",
                f"    ({s_params} : Nat → SLab)",
                "    (hFront : LockstepCert real inv er SPre (S0 N0))",
            ])
            for idx in range(k_loops):
                body.extend([
                    f"    (hBack{idx} : ∀ k, k < N{idx} →"
                    f" LockstepCert real inv er (S{idx} (k + 1)) (S{idx} k))",
                    f"    (hExit{idx} : LockstepCert real inv er (S{idx} 0) SPost{idx})",
                ])
                if idx + 1 < k_loops:
                    body.append(
                        f"    (hGap{idx}_{idx+1} : LockstepCert real inv er"
                        f" SPost{idx} (S{idx+1} N{idx+1}))"
                    )
            body.extend([
                f"    (hTail : LockstepCert real inv er SPost{k_loops-1} SPost) :",
                "    LockstepCert real inv er SPre SPost :=",
            ])
            expr = "hTail"
            for idx in range(k_loops - 1, -1, -1):
                if idx + 1 < k_loops:
                    expr = f"(hGap{idx}_{idx+1}.seq {expr})"
                dw = f"(LockstepCert.dowhile S{idx} SPost{idx} N{idx} hBack{idx} hExit{idx})"
                expr = f"({dw}.seq {expr})"
            body.append(f"  hFront.seq {expr}")
    else:
        for idx, (head, latch) in enumerate(loops):
            exit_idx = min(latch + 1, count - 1)
            body.extend([
                f"abbrev loop{idx}Head : Nat := {head}",
                f"abbrev loop{idx}Latch : Nat := {latch}",
                f"abbrev loop{idx}Exit : Nat := {exit_idx}",
                "",
                f"theorem loop{idx}_rel_dowhile (E : Env) (base : BitVec 64) (N : Nat)",
                "    (Inv : Nat → State → Prop) (Rel : Nat → State → State → Prop)",
                "    (ExitPost : State → Prop) (ExitRel : State → State → Prop)",
                "    (Obs : State → State → State → State → Prop)",
                "    (obsRefl : ∀ s₁ s₂, Rel 0 s₁ s₂ → Obs s₁ s₁ s₂ s₂)",
                "    (obsTrans : ∀ s₁ m₁ t₁ s₂ m₂ t₂,",
                "      Obs s₁ m₁ s₂ m₂ → Obs m₁ t₁ m₂ t₂ → Obs s₁ t₁ s₂ t₂)",
                f"    (hBack : ∀ k, k < N → RelContract E (pcAt base loop{idx}Head)"
                f" (pcAt base loop{idx}Head) (Inv (k + 1)) (Inv k) (Rel (k + 1)) (Rel k) Obs)",
                f"    (hExit : RelContract E (pcAt base loop{idx}Head) (pcAt base loop{idx}Exit)"
                " (Inv 0) ExitPost (Rel 0) ExitRel Obs) :",
                f"    RelContract E (pcAt base loop{idx}Head) (pcAt base loop{idx}Exit)"
                " (Inv N) ExitPost (Rel N) ExitRel Obs :=",
                f"  relContract_dowhile E (pcAt base loop{idx}Head) (pcAt base loop{idx}Exit)"
                " Inv Rel ExitPost ExitRel Obs obsRefl obsTrans N hBack hExit",
                "",
                f"def loop{idx}_lockstep_dowhile {{real : Type}} [SailReal real]",
                "    {inv : InventoryWitnesses} {er : Event → Event}",
                "    (N : Nat) (S : Nat → SLab) (SExit : SLab)",
                "    (hBack : ∀ k, k < N → LockstepCert real inv er (S (k + 1)) (S k))",
                "    (hExit : LockstepCert real inv er (S 0) SExit) :",
                "    LockstepCert real inv er (S N) SExit :=",
                "  LockstepCert.dowhile S SExit N hBack hExit",
                "",
            ])
        body.extend([
            "/-- Multi-exit / non-SESE relational CT0 skeleton: compose `loop{k}_rel_dowhile`",
            "and `RelContract.branch` over public branch conditions. -/",
            "theorem ct0_rel_region (E : Env) (base : BitVec 64)",
            "    (Pre Mid Post : State → Prop) (PreRel MidRel PostRel : State → State → Prop)",
            "    (Obs : State → State → State → State → Prop)",
            "    (obsTrans : ∀ s₁ m₁ t₁ s₂ m₂ t₂,",
            "      Obs s₁ m₁ s₂ m₂ → Obs m₁ t₁ m₂ t₂ → Obs s₁ t₁ s₂ t₂)",
            "    (mid : Nat)",
            "    (hFirst : RelContract E (pcAt base 0) (pcAt base mid) Pre Mid PreRel MidRel Obs)",
            "    (hRest : RelContract E (pcAt base mid) (pcAt base (count - 1))"
            " Mid Post MidRel PostRel Obs) :",
            "    RelContract E (pcAt base 0) (pcAt base (count - 1)) Pre Post PreRel PostRel Obs :=",
            "  RelContract.seq obsTrans hFirst hRest",
        ])

    return module(cfg.ns, span.name + "CT0", imports, "\n".join(body))


def render_ct0(cfg: EmitConfig, span: Span, pc: int, rows: Tuple[Row, ...]) -> str:
    """Dispatch between straight-line and public-loop relational CT0 emitters."""
    loops = detect_back_edges(rows)
    has_ctrl = any(r.flow in ("branch", "jump") for r in rows)
    if not loops and not has_ctrl:
        return render_ct0_straight(cfg, span, pc, rows)
    return render_ct0_region(cfg, span, pc, rows)


def render_ct0_bundle(
    cfg: EmitConfig,
    bundle_name: str,
    spans: Sequence[Span],
) -> str:
    """Emit `<BundleName>.lean` importing all per-function `<Fn>CT0.lean` modules."""
    require(len(spans) > 0, f"render_ct0_bundle: empty span list for {bundle_name}")
    imports = [cfg.import_prefix + "." + s.name + "CT0" for s in spans] + [
        "CertiFFI.Card.Walk.RegionRelLoop",
    ]
    body = [
        f"/-! Aggregate relational CT0 bundle importing all {len(spans)} generated `<Fn>CT0.lean` modules. -/",
        "",
        f"def ct0FunctionCount : Nat := {len(spans)}",
    ]
    return module(cfg.ns, bundle_name, imports, "\n".join(body))


def generate_ct0_from_listings(
    listings_path: Path,
    out_dir: Path,
    ns: str,
    import_prefix: str,
    only_symbols: Optional[Sequence[str]] = None,
    bundle_name: str = "AllCT0",
) -> Dict[str, object]:
    """Emit `<Fn>CT0.lean` for every function in `listings.json` plus `<BundleName>.lean`."""
    data = json.loads(Path(listings_path).read_text(encoding="utf-8"))
    cfg = EmitConfig(ns=ns, import_prefix=import_prefix)
    out_dir = Path(out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    only_set = set(only_symbols) if only_symbols else None

    straight = 0
    loop_fns = 0
    spans = []
    for fn in data["functions"]:
        sym = fn["name"]
        if only_set is not None and sym not in only_set:
            continue
        words = fn["words"]
        pc = fn["start_addr"]
        name = _camel_name(sym)
        rows = tuple(
            decode(sym, i, w["word"], encodings=ALL_ENCODINGS, allow_dit_sys=True)
            for i, w in enumerate(words)
        )
        span = Span(name, sym, len(rows), len(rows), name + "Text", sym, "")
        loops = detect_back_edges(rows)
        has_ctrl = any(r.flow in ("branch", "jump") for r in rows)
        if not loops and not has_ctrl:
            src = render_ct0_straight(cfg, span, pc, rows)
            straight += 1
        else:
            src = render_ct0_region(cfg, span, pc, rows)
            loop_fns += 1
        (out_dir / f"{name}CT0.lean").write_text(src, encoding="utf-8")
        spans.append(span)

    if spans and bundle_name:
        (out_dir / f"{bundle_name}.lean").write_text(
            render_ct0_bundle(cfg, bundle_name, spans), encoding="utf-8"
        )

    return {
        "status": "OK",
        "generated_count": straight + loop_fns,
        "straight_line": straight,
        "public_loop": loop_fns,
        "ct0_bundle": bundle_name if spans and bundle_name else None,
    }


def main() -> None:
    ap = argparse.ArgumentParser(description="D2934 generic relational CT0 Lean emitter")
    ap.add_argument("--listings", required=True, help="Input listings.json")
    ap.add_argument("--out-dir", required=True, help="Output directory for never-tracked .lean files")
    ap.add_argument("--ns", required=True, help="Target Lean namespace")
    ap.add_argument("--import-prefix", required=True, help="Target Lean import prefix")
    ap.add_argument("--only", default="", help="Optional comma-separated symbol subset")
    args = ap.parse_args()
    only = [s.strip() for s in args.only.split(",") if s.strip()] if args.only else None
    res = generate_ct0_from_listings(
        Path(args.listings), Path(args.out_dir), args.ns, args.import_prefix, only_symbols=only
    )
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
