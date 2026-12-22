# SPDX-License-Identifier: Apache-2.0
"""D2907 Stage B: Generic straight-line Walk & public-loop Region skeleton emitters."""

from typing import List, Optional, Sequence, Tuple

from .render import EmitConfig, Span, module


def detect_back_edges(rows) -> List[Tuple[int, int]]:
    """Return sorted list of (head_idx, latch_idx) for all local backward branches."""
    out = []
    for i, row in enumerate(rows):
        if row.flow in ("jump", "branch") and row.targets:
            tgt = row.targets[0]
            if 0 <= tgt <= i:
                out.append((tgt, i))
    return sorted(out)


def detect_calls(rows) -> List[int]:
    """Return indices of BL call instructions in the listing."""
    return [i for i, row in enumerate(rows) if row.flow == "call"]


def is_serial_loops(loops: Sequence[Tuple[int, int]], count: int) -> bool:
    """True iff all loops are non-empty, strictly disjoint, in ascending PC order, and latch + 1 < count."""
    if not loops:
        return False
    prev_end = -1
    for head, latch in loops:
        if head <= prev_end or latch < head or latch + 1 >= count:
            return False
        prev_end = latch
    return True


def is_serial_sese_loops(
    rows, loops: Sequence[Tuple[int, int]], guards: List[Optional[Tuple[int, int]]], count: int
) -> bool:
    """Verify strict SESE reachability for serial loop composition:
    - Every loop body [head, latch] has no branch/jump targeting outside [head, latch + 1]
      (rejects early-exit branches out of loop bodies).
    - Every guarded post-loop [latch + 1, merge) and every inter-loop gap [cur_end, nxt_entry)
      has no unconditional jump bypassing merge / nxt_entry (rejects unreachable merge/gap targets).
    """
    k_loops = len(loops)
    for idx, (head, latch) in enumerate(loops):
        for i in range(head, latch + 1):
            r = rows[i]
            if r.flow in ("branch", "jump"):
                for t in r.targets:
                    if not (head <= t <= latch + 1):
                        return False
        gd = guards[idx]
        if gd is not None:
            g, merge = gd
            # Check [g + 1, head) does not jump past head
            for i in range(g + 1, head):
                r = rows[i]
                if r.flow in ("branch", "jump") and any(t > head or t < g for t in r.targets):
                    return False
            # Check [latch + 1, merge) does not jump past merge (e.g. if/else bypass jump)
            for i in range(latch + 1, merge):
                r = rows[i]
                if r.flow in ("branch", "jump") and any(t > merge or t < latch + 1 for t in r.targets):
                    return False
        cur_end = gd[1] if gd is not None else latch + 1
        nxt_entry = (
            guards[idx + 1][0] if (idx + 1 < k_loops and guards[idx + 1] is not None)
            else (loops[idx + 1][0] if idx + 1 < k_loops else count - 1)
        )
        for i in range(cur_end, nxt_entry):
            r = rows[i]
            if r.flow in ("branch", "jump") and any(t > nxt_entry or t < cur_end for t in r.targets):
                return False
    # Check front [0, first_entry) does not jump past first_entry
    first_entry = guards[0][0] if guards[0] is not None else loops[0][0]
    for i in range(0, first_entry):
        r = rows[i]
        if r.flow in ("branch", "jump") and any(t > first_entry or t < 0 for t in r.targets):
            return False
    return True


def render_straight_walk(cfg: EmitConfig, span: Span, pc: int, rows) -> str:
    """Emit <Fn>Walk.lean: generic straight-line Region.Contract walk-run theorem."""
    calls = detect_calls(rows)
    imports = [
        cfg.import_prefix + "." + span.name,
        "CertiFFI.Card.Walk.RegionLoop",
    ]
    body = [
        f"open {cfg.ns}.{span.name}",
        "open CertiFFI.Card.Walk.Region",
        "open CertiFFI.Card.Walk.RegionLoop",
        "open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView",
        "",
        "def pcAt (base : BitVec 64) (i : Nat) : BitVec 64 := base + entry + BitVec.ofNat 64 (4 * i)",
        f"def callIndices : List Nat := {calls}",
        "",
        "/-- Straight-line walk-run composition theorem: given any state-indexed invariant `Inv`",
        "and a one-step `Region.Contract` for each instruction index `i < count - 1`,",
        "produces a single `Region.Contract` from entry (`0`) to the return site (`count - 1`).",
        "Function owners write only the math postcondition and step semantics. -/",
        "theorem walk_run (E : Env) (base : BitVec 64) (Inv : Nat → State → Prop)",
        "    (steps : ∀ i : Nat, i + 1 < count →",
        "      Contract E (pcAt base i) (pcAt base (i + 1)) (Inv i) (Inv (i + 1))) :",
        "    Contract E (pcAt base 0) (pcAt base (count - 1)) (Inv 0) (Inv (count - 1)) :=",
        "  contract_chain E (pcAt base) Inv (count - 1) (by intro i hi; exact steps i (by omega))",
    ]
    return module(cfg.ns, span.name + "Walk", imports, "\n".join(body))


def render_region_skeleton(cfg: EmitConfig, span: Span, pc: int, rows, *, loops=None) -> str:
    """Emit <Fn>Region.lean: generic public-loop Region contract skeleton.

    Auto-detects all backward-branch loop spans (head, latch) and any forward
    guard branches skipping a loop (e.g. `cbz` / `b.cond` -> merge >= latch + 1).
    For serial disjoint loops, generates the full `Contract.seq` + `contract_dowhile` /
    `contract_guarded_loop` composition chaining front -> loop_0 -> ... -> tail.
    """
    if loops is None:
        loops = detect_back_edges(rows)
    calls = detect_calls(rows)
    count = len(rows)
    imports = [
        cfg.import_prefix + "." + span.name,
        "CertiFFI.Card.Walk.RegionLoop",
    ]
    spans_lit = "[" + ", ".join(f"({h}, {l})" for h, l in loops) + "]"
    body = [
        f"open {cfg.ns}.{span.name}",
        "open CertiFFI.Card.Walk.Region",
        "open CertiFFI.Card.Walk.RegionLoop",
        "open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView",
        "",
        "def pcAt (base : BitVec 64) (i : Nat) : BitVec 64 := base + entry + BitVec.ofNat 64 (4 * i)",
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
        # State predicates: Pre, Post, and per-loop Pre{i} (for guarded) / Post{i} / skipCond{i}
        state_preds = ["Pre", "Post"]
        for i in range(k_loops):
            if guards[i] is not None:
                state_preds.append(f"GuardPre{i}")
                state_preds.append(f"SkipCond{i}")
                if guards[i][1] > loops[i][1] + 1:
                    state_preds.append(f"InnerPost{i}")
            state_preds.append(f"Post{i}")

        body.extend([
            f"/-- Serial {k_loops}-loop Region contract composition (with auto-detected guarded skips).",
            "Unguarded loops compose via `contract_dowhile`; guarded loops compose via `Contract.branch`",
            "over `SkipCond{i}` (`contract_guarded_loop`). Owners supply only math invariants & proofs. -/",
            "theorem region_contract (E : Env) (base : BitVec 64)",
            f"    ({n_params} : Nat)",
            f"    ({' '.join(state_preds)} : State → Prop)",
            f"    ({inv_params} : Nat → State → Prop)",
        ])

        # Entry point of loop 0
        first_entry = "loop0Guard" if guards[0] is not None else "loop0Head"
        first_pre = "GuardPre0" if guards[0] is not None else "(Inv0 N0)"
        body.append(f"    (hFront : Contract E (pcAt base 0) (pcAt base {first_entry}) Pre {first_pre})")

        for idx in range(k_loops):
            gd = guards[idx]
            latch = loops[idx][1]
            if gd is not None:
                merge = gd[1]
                exit_post = f"InnerPost{idx}" if merge > latch + 1 else f"Post{idx}"
                body.extend([
                    f"    (hSkip{idx} : Contract E (pcAt base loop{idx}Guard) (pcAt base loop{idx}Merge) (fun s => GuardPre{idx} s ∧ SkipCond{idx} s) Post{idx})",
                    f"    (hEnter{idx} : Contract E (pcAt base loop{idx}Guard) (pcAt base loop{idx}Head) (fun s => GuardPre{idx} s ∧ ¬ SkipCond{idx} s) (Inv{idx} N{idx}))",
                    f"    (hBack{idx} : ∀ k, k < N{idx} → Contract E (pcAt base loop{idx}Head) (pcAt base loop{idx}Head) (Inv{idx} (k + 1)) (Inv{idx} k))",
                    f"    (hExit{idx} : Contract E (pcAt base loop{idx}Head) (pcAt base loop{idx}Exit) (Inv{idx} 0) {exit_post})",
                ])
                if merge > latch + 1:
                    body.append(
                        f"    (hAfter{idx} : Contract E (pcAt base loop{idx}Exit) (pcAt base loop{idx}Merge) InnerPost{idx} Post{idx})"
                    )
                cur_end = f"loop{idx}Merge"
            else:
                body.extend([
                    f"    (hBack{idx} : ∀ k, k < N{idx} → Contract E (pcAt base loop{idx}Head) (pcAt base loop{idx}Head) (Inv{idx} (k + 1)) (Inv{idx} k))",
                    f"    (hExit{idx} : Contract E (pcAt base loop{idx}Head) (pcAt base loop{idx}Exit) (Inv{idx} 0) Post{idx})",
                ])
                cur_end = f"loop{idx}Exit"

            if idx + 1 < k_loops:
                nxt_entry = f"loop{idx+1}Guard" if guards[idx + 1] is not None else f"loop{idx+1}Head"
                nxt_pre = f"GuardPre{idx+1}" if guards[idx + 1] is not None else f"(Inv{idx+1} N{idx+1})"
                body.append(
                    f"    (hGap{idx}_{idx+1} : Contract E (pcAt base {cur_end}) (pcAt base {nxt_entry}) Post{idx} {nxt_pre})"
                )

        last_end = f"loop{k_loops-1}Merge" if guards[k_loops - 1] is not None else f"loop{k_loops-1}Exit"
        body.extend([
            f"    (hTail : Contract E (pcAt base {last_end}) (pcAt base (count - 1)) Post{k_loops-1} Post) :",
            "    Contract E (pcAt base 0) (pcAt base (count - 1)) Pre Post := by",
            "  refine Contract.seq hFront ?_",
        ])
        for idx in range(k_loops):
            gd = guards[idx]
            latch = loops[idx][1]
            if gd is not None:
                merge = gd[1]
                if merge == latch + 1:
                    step = (
                        f"(contract_guarded_loop E (pcAt base loop{idx}Guard) (pcAt base loop{idx}Head) "
                        f"(pcAt base loop{idx}Merge) GuardPre{idx} Post{idx} SkipCond{idx} Inv{idx} N{idx} "
                        f"hSkip{idx} hEnter{idx} hBack{idx} hExit{idx})"
                    )
                else:
                    dw = (
                        f"(contract_dowhile E (pcAt base loop{idx}Head) (pcAt base loop{idx}Exit) "
                        f"Inv{idx} InnerPost{idx} N{idx} hBack{idx} hExit{idx})"
                    )
                    step = (
                        f"(Contract.branch SkipCond{idx} hSkip{idx} "
                        f"(Contract.seq hEnter{idx} (Contract.seq {dw} hAfter{idx})))"
                    )
            else:
                step = (
                    f"(contract_dowhile E (pcAt base loop{idx}Head) (pcAt base loop{idx}Exit) "
                    f"Inv{idx} Post{idx} N{idx} hBack{idx} hExit{idx})"
                )
            body.append(f"  refine Contract.seq {step} ?_")
            if idx + 1 < k_loops:
                body.append(f"  refine Contract.seq hGap{idx}_{idx+1} ?_")
        body.append("  exact hTail")
    else:
        for idx, (head, latch) in enumerate(loops):
            exit_idx = min(latch + 1, count - 1)
            body.extend([
                f"abbrev loop{idx}Head : Nat := {head}",
                f"abbrev loop{idx}Latch : Nat := {latch}",
                f"abbrev loop{idx}Exit : Nat := {exit_idx}",
                "",
                f"theorem loop{idx}_dowhile (E : Env) (base : BitVec 64) (N : Nat)",
                "    (Inv : Nat → State → Prop) (ExitPost : State → Prop)",
                f"    (hBack : ∀ k, k < N → Contract E (pcAt base loop{idx}Head) (pcAt base loop{idx}Head) (Inv (k + 1)) (Inv k))",
                f"    (hExit : Contract E (pcAt base loop{idx}Head) (pcAt base loop{idx}Exit) (Inv 0) ExitPost) :",
                f"    Contract E (pcAt base loop{idx}Head) (pcAt base loop{idx}Exit) (Inv N) ExitPost :=",
                f"  contract_dowhile E (pcAt base loop{idx}Head) (pcAt base loop{idx}Exit) Inv ExitPost N hBack hExit",
                "",
            ])
        body.extend([
            "/-- Nested-loop Region contract skeleton: compose the emitted `loop{k}_dowhile`",
            "and `contract_guarded_loop` combinators with `Contract.seq` / `Contract.branch`. -/",
            "theorem region_contract (E : Env) (base : BitVec 64)",
            "    (Pre Mid Post : State → Prop) (mid : Nat)",
            "    (hFirst : Contract E (pcAt base 0) (pcAt base mid) Pre Mid)",
            "    (hRest : Contract E (pcAt base mid) (pcAt base (count - 1)) Mid Post) :",
            "    Contract E (pcAt base 0) (pcAt base (count - 1)) Pre Post :=",
            "  Contract.seq hFirst hRest",
        ])

    return module(cfg.ns, span.name + "Region", imports, "\n".join(body))
