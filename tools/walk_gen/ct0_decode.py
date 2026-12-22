# SPDX-License-Identifier: Apache-2.0
"""Generate checked CT0 decode spans alongside walk_gen block contracts.

Use the same linked rows as the block emitter. A span can include calls and
returns. The supplied points are indexed by listing position within one visit,
so a subsequent loop iteration can instantiate different predicates.
"""
from typing import Optional, Sequence, Tuple

from .emit_block import split_basic_blocks
from .encodings import Row, require
from .render import EmitConfig, Span, module


def decode_ranges(rows: Sequence[Row], loops_only: bool) -> Tuple[Tuple[int, int], ...]:
    """Select the whole listing or each single-block back edge."""
    require(bool(rows), "empty listing")
    if not loops_only:
        return ((0, len(rows)),)
    loops = tuple((b.start, b.end) for b in split_basic_blocks(rows)
                  if b.kind == "condBranch" and b.branch_target == b.start)
    require(bool(loops), "no self-loop ending in a conditional branch")
    return loops


def render_decode(cfg: EmitConfig, span: Span, rows: Sequence[Row],
                  kernel: str, *, loops_only: bool = False,
                  labels: Optional[Tuple[str, str]] = None) -> str:
    """Emit one induction application per span. labels = (module, mid function).

    When labels are generated separately, leave the boolean certificate as an
    argument. The same check is kernel-evaluated here when labels are provided.
    """
    require(len(rows) == span.count, "listing size mismatch")
    imports = [f"{cfg.import_prefix}.{span.name}", f"{kernel}.CT0DecodeVisit"]
    body = [f"open {kernel}", "open CT0Route CT0Decode", f"open {cfg.ns}.{span.name}",
            ""]
    if labels:
        imports.append(labels[0])
    for start, stop in decode_ranges(rows, loops_only):
        name = f"span{start}_{stop}"
        bounds = f"{start} ≤ i → i < {stop}"
        # Include the raw words so a stale listing cannot silently pass.
        body += [f"theorem {name}_encoded : ∀ i, {bounds} → (operands i).encode = words i := by",
                 f"  have h : (List.range {stop - start}).all (fun j =>",
                 f"      decide ((operands ({start} + j)).encode = words ({start} + j)))",
                 "      = true := by decide +kernel",
                 "  intro i lo hi",
                 f"  have a := of_decide_eq_true (List.all_eq_true.mp h (i - {start})",
                 "    (List.mem_range.mpr (by omega)))",
                 "  simpa only [Nat.add_sub_of_le lo] using a", ""]
        mid = labels[1] if labels else "mid"
        check = f"CT0Decode.checked {start} {stop} {mid} operands = true"
        if labels:
            body += [f"theorem {name}_ok : {check} := by decide +kernel", ""]
        body += [f"def {name} [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]",
                 "    (events : CT0Decode.Events) (c : Context)"]
        if not labels:
            body += ["    (mid : Nat → Mask)", f"    (ok : {check})"]
        ok = name + "_ok" if labels else "ok"
        body += ["    (pre post : Nat → Point)",
                 f"    (evidence : ∀ i, {bounds} →",
                 f"      CT0Decode.Evidence c listing i (pre i) (post i) ({mid} i)) :",
                 f"    ∀ i, {bounds} → Word c (words i) (pre i) (post i) := by",
                 "  intro i lo hi",
                 f"  rw [← {name}_encoded i lo hi]",
                 f"  exact CT0Decode.span events c operands {mid} pre post {start} {stop}",
                 f"    (CT0Decode.checkedAt {ok}) (fun j low high =>",
                 f"      (evidence j low high).input (Nat.lt_of_lt_of_le high (by decide))",
                 f"        ({name}_encoded j low high)) i lo hi", ""]
    return module(cfg.ns, span.name + "Decode", imports, "\n".join(body))
