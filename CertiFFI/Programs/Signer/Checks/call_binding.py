# SPDX-License-Identifier: Apache-2.0
"""Bind typed child arguments to the actual post-link state."""
from generate import require
from walk_gen.function_entry import pairs


def bind_child(row, callee, roots):
    """Static allocation projections for unconditional pointer and immediate arguments."""
    require(row["guard"] == 0 and row["count"] == 1, "requires an indexed binding")
    spec, depth = callee.spec, callee.depth
    require(not list(pairs(spec)), "additional child predicates")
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
        require(a["source"] == "root" and a["width"] == 64 and not a["stride"]
                and origin in roots and origin < 32 and window["root"] == origin
                and b.active == "True" and isinstance(b.size, int)
                and window["span"] == dict(off=a["off"], stride=0, size=b.size),
                "requires a static register or frame root")
        src = roots[origin]
        bias = src["size"] if not origin else 0
        off = bias + a["off"]
        require(0 <= off and off + b.size <= src["size"], "outside caller allocation")
        reg = src["reg"] if not origin else f"({src['reg']}.trans (BitVec.add_zero _).symm)"
        root = "s.regs.SP_EL0" if not origin else f"s.regs.gpr[{origin-1}]"
        data.append(f"{src['base']} + {off}#64")
        steps.extend([
            f"  have raw{pos} : u.regs.gpr[{b.reg}] = {root} + BitVec.ofInt 64 ({a['off']}) := by",
            f"    obtain ⟨_,bind⟩ := ready.args.2.2.2 (row{row['caller']}_{row['word']}.args[{pos}]'(by decide)) (by decide)",
            "    exact bind",
            f"  have reg{pos} := Assembly.atOffset {bias} {off} ({a['off']}) {reg} raw{pos} (by decide)"])
        fit = f"(by decide : {off} + {b.size} ≤ {src['size']})"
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
        require(0 <= j < 30 and scalar.domain == "True" and bits in (32, 64)
                and arg["width"] == bits and arg["source"] == "constant"
                and not arg["stride"], "requires a proved scalar binding")
        value = arg["off"] % (1 << bits)
        data.append(f"{value}#{bits}")
        project = ".extractLsb' 0 32" if bits == 32 else ""
        steps.extend([
            f"  have scalar{j} : v.regs.gpr[{j}]{project} = {value}#{bits} := by",
            f"    rw [Standalone.arg bp {j} (by decide) (p := u.regs.gpr[{j}]) rfl]",
            f"    obtain ⟨_,bind⟩ := ready.args.2.2.2 (row{row['caller']}_{row['word']}.args[{pos}]'(by decide)) (by decide)",
            "    exact bind"])
        fields.append(f"scalar{j}")
    steps.append("  exact ⟨" + ",\n    ".join(fields) + "⟩")
    return "⟨" + ", ".join(data) + "⟩", "\n".join(steps)
