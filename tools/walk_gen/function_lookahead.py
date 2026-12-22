# SPDX-License-Identifier: Apache-2.0
"""One real caller instruction beyond a placed return, without charging its step."""
from .emit_block import _fields_ctor
from .encodings import signed
from .function_entry import require, pointers, _camel_name


def lookahead_pre(row):
    """The returned state is the input to the very next instruction."""
    pred = {"ldp": "PairReady", "ldrU": "ScalarReady"}.get(row.tag)
    return f"{pred} {_fields_ctor(row)}" if pred else "fun _ => True"


def emit_lookahead(row, *, depth, parent=None, rows=None, pc=None):
    """Return extra site hypotheses, the Timed proof and the readiness proof."""
    require(row.flow == "next", "continuation must fall through")
    if parent is not None:
        require(rows is not None and pc is not None and 0 <= pc < len(rows)-1 and
                rows[pc].tag == "bl" and rows[pc+1] == row, "wrong continuation index")
    f = row.fields
    ctor = _fields_ctor(row)
    check = " (by decide +kernel)"
    def edge(rule, checks):
        return (f"  have look := Timed.{rule} good det {ctor} mem post (continues_of_ok{check})\n"
                f"   {check} rfl{check * checks}")
    if row.tag in ("addImm", "subImm"):
        require(f[1] < 31, "continuation writes SP")
        return "", edge(row.tag[:3] + "Gpr", 3), "(fun _ _ _ => trivial)"
    if row.tag in ("bic", "orr", "movz", "lsrv"):
        # Register steps already produce a timed proof for arbitrary snapshots.
        # Keep their form, encoding and reserved-operand checks at the site.
        checks = 2 if row.tag == "lsrv" else 3
        step = f"step{row.tag.capitalize()}Timed"
        look = (f"  have look := Timed.ofSnapshots (fun s g sp V => ⟨_,\n"
                f"    {step} (s₀ := s) (g := g) (sp := sp) (fl := none) (V := V)\n"
                f"      good det {ctor} mem post (continues_of_ok{check}){check} rfl{check * checks}⟩)")
        return "", look, "(fun _ _ _ => trivial)"
    pair = row.tag == "ldp"
    if pair:
        require(f[0] == 1 and f[2] != f[4] and max(f[2],f[4]) < 31,
                "need nonoverlapping LDP X destinations")
        rn, delta, width = f[3], 8 * signed(f[1], 7), 16
    else:
        require(row.tag == "ldrU" and f[0] == 1 and f[3] < 31, "need LDR X to a GPR")
        rn, delta, width = f[2], 8 * f[1], 8
    require(19 <= rn <= 29 or rn == 31, "continuation base must survive call")
    off = delta % (1 << 64)
    if rn == 31:
        require(depth % 16 == 0, "unaligned entry depth")
        base = "s.regs.SP_EL0"
        stack = f"intro _; rw [held.sp,h.sp]; exact h.budget.alignBits {depth//16} (by decide)"
        addr = "rw [held.sp]"
    else:
        base = f"s.regs.gpr[{rn}]"
        stack = "intro bad; exact False.elim ((by decide : ¬ ("+str(rn)+"#5).toNat = 31) bad)"
        addr = f"rw [held.reg{rn}]"
    extra = f"\n    (window : SpanAt P ({base} + {off}#64) {width} 8)"
    dest = "SP_EL0" if rn == 31 else f"gpr[{rn}]"
    vals = "lo,hi" if pair else "d"
    data = "pairBytes" if pair else "packedBytes"
    size = "" if pair else " 8"
    def read_at(b):
        al = "" if pair else f" ∧ IsaWitness.Std.Mem.Store.isAligned ({b}) 8 = true"
        return f"ReadOK t _ ({b}) {width} _{al}"
    project = ""
    if rn != 31:
        b = f"baseOf t.regs.gpr t.regs.SP_EL0 {rn}#5 + {off}#64"
        project = (f"change {read_at(b)}\n        "
                   f"rw [EC.baseOf_gpr _ _ {rn}#5 (by decide)]\n        ")
    reached = read_at(f"t.regs.{dest} + {off}#64")
    proof = "⟨bytes,fun i hi => mapped.normal _ (window.covers i hi),window.low⟩"
    if not pair:
        proof = f"⟨{proof},beq_iff_eq.mpr window.aligned⟩"
    ready = f"""(by
      intro t mapped held
      constructor
      · {stack}
      · obtain ⟨{vals},bytes⟩ := CT0Decode.{data}
          (f := fun i => el0ReadByte? (seeReset t) (({base} + {off}#64) + BitVec.ofNat 64 i)){size}
          (fun i hi => mapped.present _ (window.covers i hi))
        refine ⟨{vals},?_⟩
        {project}change {reached}
        {addr}
        exact {proof})"""
    look = edge("ldpX", 6) if pair else edge("ldrU", 3) + " (by unfold Table.Width; decide)"
    if parent is not None:
        regs = pointers(parent.spec, rows, pc, parent.depth)
        require(rn in regs, "unknown continuation base")
        root, rel = regs[rn]
        absolute = rel + delta
        require(absolute >= 0 and (root is None or isinstance(root, int)),
                "unsupported load window")
        name = _camel_name(parent.spec.symbol)
        origin = "caller.stack" if root is None else f"caller.p{root}"
        span = "frame" if root is None else f"span{root}"
        anchor = f"{origin} + {rel}#64" if rel else origin
        require(rel >= 0, "negative register offset")
        extra = f"""
    {{caller : Standalone.{name}.Args}} {{entryState : State}}
    (parentReady : Standalone.{name}.Ready E P caller entryState)
    (liveBase : {base} = {anchor})"""
        assoc = ", BitVec.add_assoc" if rel else ""
        look = f"""  have window : SpanAt P ({base} + {off}#64) {width} 8 := by
    rw [liveBase{assoc}]
    exact parentReady.{span}.subspan {absolute} (by decide) rfl (by decide) (by decide)
{look}"""
    return extra, look, ready
