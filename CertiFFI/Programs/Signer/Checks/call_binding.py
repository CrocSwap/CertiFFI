# SPDX-License-Identifier: Apache-2.0
"""Bind typed child arguments to the actual post-link state."""
from generate import require
from walk_gen.function_entry import pairs


def bind_child(row, callee, roots, *, index="i", dynamic_count="n"):
    """Project unconditional inputs at a reached call, including indexed reads."""
    require(row["guard"] == 0, "conditional call requires guard evidence")
    spec, depth = callee.spec, callee.depth
    ref = f"row{row['caller']}_{row['word']}"
    if row["count"] is None:
        ref = f"({ref} {dynamic_count})"

    def argument(pos):
        # A symbolic trip count does not affect the arity of the argument list.
        proof = f"change {pos} < {len(row['args'])}; decide" if row["count"] is None else "decide"
        return f"{ref}.args[{pos}]'(by {proof})"

    projected = {}
    require(len(row["windows"]) == len(spec.buffers) and
            len(row["args"]) == len(spec.buffers) + len(spec.scalars) and
            len({a["reg"] for a in row["args"]}) == len(row["args"]), "argument count")
    stack = roots[0]
    top = stack["size"] + row["sp"]
    bot = top - depth
    require(0 <= bot <= top <= stack["size"] and bot % 16 == 0, "child frame")
    data = [f"z.stack + {bot}#64", "pc + 4#64"]
    fields = ["by rw [bp.sp,stackEq,BitVec.add_assoc] <;> rfl",
              "Standalone.link bp p.cursor.1",
              f"(h.budget.carry path).slice {bot//16} {depth} (by decide)",
              f"h.frame.subspan {bot} (by decide) rfl (by decide) (by decide)",
              "mem.jump bp e.run"]
    steps = [f"  have stackEq := Assembly.atOffset {stack['size']} {top} ({row['sp']}) h.sp ready.args.2.2.1 (by decide)"]
    for b, window in zip(spec.buffers, row["windows"], strict=True):
        pos, = [j for j, a in enumerate(row["args"]) if a["reg"] == b.reg]
        a = row["args"][pos]
        origin = a["root"]
        require(a["source"] == "root" and a["width"] == 64
                and origin in roots and window["root"] == origin
                and b.active == "True" and isinstance(b.size, int)
                and window["span"] == dict(off=a["off"], stride=a["stride"], size=b.size),
                "requires a static register or frame root")
        src = roots[origin]
        bias = src["size"] if not origin else 0
        off = bias + a["off"]
        require(window["guard"] == 0, "guarded child buffer")
        if a["stride"]:
            stride, count = a["stride"], row["count"]
            require(origin >= 32 and src["reg"] is None and not b.writable
                    and count is not None and off == 0 and stride > 0
                    and count * stride <= src["size"] and b.size <= stride
                    and stride % b.align == 0, "unsupported indexed buffer")
            base = src["base"]
            delta = f"({stride} * {index})"
            data.append(f"{base} + BitVec.ofNat 64 {delta}")
            fit = f"fit{pos}"
            steps.extend([
                f"  have bound{pos} : {index} < {count} := ready.args.1",
                f"  have {fit} : {delta} + {b.size} ≤ {src['size']} := by omega",
                f"  have reg{pos} : u.regs.gpr[{b.reg}] = {data[-1]} := by",
                f"    obtain ⟨_,bind⟩ := ready.args.2.2.2 ({argument(pos)}) (List.getElem_mem ..)",
                f"    change u.regs.gpr[{b.reg}] = {base} + BitVec.ofInt 64 (0 + {stride} * ({index} : Int)) at bind",
                "    rw [← BitVec.ofInt_natCast, Int.natCast_mul]",
                "    rw [Int.zero_add] at bind",
                "    exact bind"])
            fields.extend([f"Standalone.arg bp {b.reg} (by decide) reg{pos}",
                           f"{src['span']}.subspan {delta} {fit} rfl (by decide) "
                           f"(Nat.dvd_trans (by decide : {b.align} ∣ {stride}) (Nat.dvd_mul_right _ _))",
                           f"{src['apart']}.subwindows h.frame {src['span']} {bot} {delta} "
                           f"(u := {depth}) (v := {b.size}) (by decide) {fit}"])
            projected[b.reg] = origin, delta, fit
            continue
        require(origin < 32, "static layout root requires a projection")
        require(0 <= off and off + b.size <= src["size"], "outside caller allocation")
        reg = src["reg"] if not origin else f"({src['reg']}.trans (BitVec.add_zero _).symm)"
        root = "s.regs.SP_EL0" if not origin else f"s.regs.gpr[{origin-1}]"
        data.append(f"{src['base']} + {off}#64")
        steps.extend([
            f"  have raw{pos} : u.regs.gpr[{b.reg}] = {root} + BitVec.ofInt 64 ({a['off']}) := by",
            f"    obtain ⟨_,bind⟩ := ready.args.2.2.2 ({argument(pos)}) (List.getElem_mem ..)",
            *([f"    change u.regs.gpr[{b.reg}] = {root} + BitVec.ofInt 64 ({a['off']} + 0 * ({index} : Int)) at bind",
               "    rw [Int.zero_mul, Int.add_zero] at bind"] if row["count"] != 1 else []),
            "    exact bind",
            f"  have reg{pos} := Assembly.atOffset {bias} {off} ({a['off']}) {reg} raw{pos} (by decide)"])
        fit = f"(by decide : {off} + {b.size} ≤ {src['size']})"
        projected[b.reg] = origin, off, fit
        apart = (f"Apart.localSlots h.frame {bot} {off} (u := {depth}) (v := {b.size}) (by decide) {fit} (by decide)"
                 if not origin else
                 f"{src['apart']}.subwindows h.frame {src['span']} {bot} {off} (u := {depth}) (v := {b.size}) (by decide) {fit}")
        fields.extend([f"Standalone.arg bp {b.reg} (by decide) reg{pos}",
                       f"{src['span']}.subspan {off} {fit} rfl (by decide) (by decide)", apart])
        if b.writable:
            require(src["write"], "no write grant")
            fields.append((f"Standalone.slices (h.budget.carry path) {off} {fit}" if not origin
                           else f"Standalone.forwardWrite {src['write']} path {off} {fit}"))
    for scalar in spec.scalars:
        j, bits = scalar.reg, scalar.bits
        pos, = [i for i, a in enumerate(row["args"]) if a["reg"] == j]
        arg = row["args"][pos]
        if arg["source"] == "value":
            require(0 <= j < 30 and bits in (32, 64) and arg["width"] == bits
                    and scalar.domain == "True", "unsupported computed scalar")
            data.append(f"u.regs.gpr[{j}].extractLsb' 0 {bits}")
            fields.append(f"Standalone.scalarAt bp {j} (by decide) rfl")
            continue
        require(0 <= j < 30 and scalar.domain == "True" and bits in (32, 64)
                and arg["width"] == bits and arg["source"] == "constant"
                and not arg["stride"], "requires a proved scalar binding")
        value = arg["off"] % (1 << bits)
        data.append(f"{value}#{bits}")
        project = ".extractLsb' 0 32" if bits == 32 else ""
        steps.extend([
            f"  have scalar{j} : v.regs.gpr[{j}]{project} = {value}#{bits} := by",
            f"    rw [Standalone.arg bp {j} (by decide) (p := u.regs.gpr[{j}]) rfl]",
            f"    obtain ⟨_,bind⟩ := ready.args.2.2.2 ({argument(pos)}) (List.getElem_mem ..)",
            "    exact bind"])
        fields.append(f"scalar{j}")
    for left, right, rule in pairs(spec):
        x, i, fi = projected[left.reg]
        y, j, fj = projected[right.reg]
        require(x == 0 and y != 0 and rule in ("apart", "disjoint_or_same"),
                "unsupported pair relation")
        proof = (f"{roots[y]['apart']}.subwindows h.frame {roots[y]['span']} {i} {j} "
                 f"(u := {left.size}) (v := {right.size}) {fi} {fj}")
        fields.append(f"Or.inr ({proof})" if rule == "disjoint_or_same" else proof)
    steps.append("  exact ⟨" + ",\n    ".join(fields) + "⟩")
    return "⟨" + ", ".join(data) + "⟩", "\n".join(steps)
