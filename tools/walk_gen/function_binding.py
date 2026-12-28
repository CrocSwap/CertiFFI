# SPDX-License-Identifier: Apache-2.0
"""Prove each pointer equation by following the generated snapshot backwards."""
from .active_buffers import active_premise
from .encodings import require


def block_loads(rows, block):
    """Ordered read binders from the generated snapshot, including dead loads."""
    from .emit_block import _emit_step_info
    result = []
    for i in range(block.start, block.end):
        if rows[i].tag.startswith("ld"):
            info = _emit_step_info(block.idx, i, rows[i], "g", "sp", "fl", False, "V")
            for name, ty in info["mem_params"]:
                result.append((name, ty.replace("LoadStore.", "IsaWitness.Forms.Impl.Forms.LoadStore.")))
    return result


def scalar_argument(caller, scalar, rows, pc, snap):
    """Extra child argument, omitted when child_<pc> already fixes its value."""
    from .function_entry import scalar_source
    if scalar_source(rows, pc, scalar.reg, scalar.bits, caller) is None:
        return f"(({snap}).g[{scalar.reg}].extractLsb' 0 {scalar.bits})"
    return None


def split_stack(rows, block, depth, frame):
    """Recognize a pre-indexed save followed by a second local allocation."""
    steps = [i for i in range(block.start, block.end)
             if (rows[i].tag in ("addImm", "subImm") and rows[i].fields[1] == 31)
             or rows[i].tag == "stpPre"]
    if not steps or steps == [0]:
        return None
    require(not block.start and len(steps) == 2 and steps[0] == 0 and
            rows[0].tag == "stpPre" and rows[steps[1]].tag == "subImm",
            "unsupported intermediate SP write")
    i = steps[1]
    sf, imm, _, rn, _ = rows[0].fields
    wide, _, src, amount, shift = rows[i].fields
    saved = 8 * (128 - imm)
    require(sf == wide == 1 and rn == src == 31 and shift == 0 and 64 <= imm < 128
            and saved % 16 == amount % 16 == 0 and amount > 0
            and saved + amount == frame <= depth, "invalid split stack allocation")
    return i, depth - saved


def _address(src, off):
    require(off >= 0, "negative live offset")
    if src is None:
        return f"a.stack + {off}#64"
    return f"a.p{src}" + (f" + {off}#64" if off else "")


def indexed_offsets(caller, callee, rows, pc, regs):
    """Collect live displacements shared by the call interface and its proof."""
    from .function_entry import active
    result = {}
    for buf in active(callee):
        if buf.reg is None or buf.reg not in regs:
            continue
        src, off = regs[buf.reg]
        if src is None:
            continue
        for loop in caller.loops:
            if loop.head > pc:
                continue
            ends = [i for i,row in enumerate(rows) if i >= pc and row.flow in ("branch","jump")
                    and loop.head in row.targets]
            if not ends:
                continue
            for row in rows[pc+1:min(ends)+1]:
                f = row.fields
                if row.tag == "addImm" and f[1] == f[2] and regs.get(f[2]) == (src,off) and f[3]:
                    stride = f[3] << (12*f[4])
                    require(stride % buf.align == 0, "misaligned stride")
                    j = f"idx{buf.reg}"
                    term = (j, f"({off} + {stride} * {j})")
                    require(result.setdefault(buf.reg, term) == term, "ambiguous iterator")
                    break
    return result


def pointer_proofs(caller, callee, rows, pc, depth, block, regs, *, required=None, fits=None):
    """Return extra live inputs, Lean equations, and arguments to bind_<pc>.

    At a block boundary require the actual register equation, even when a
    static origin survived the previous call. Never infer it from the listing.
    """
    from .function_entry import active, addr, key
    parent = {key(b): b for b in active(caller)}
    offsets = indexed_offsets(caller, callee, rows, pc, regs)
    require(block.end == pc and rows[pc].tag == "bl", "expected a call block")
    split = split_stack(rows, block, depth, caller.frame)
    live, lines, proofs = {}, [], []
    for buf in active(callee):
        reg = buf.reg
        if reg is None:
            # Global addresses have no register equality. bind_<pc> obtains
            # their actual SpanAt and separation from the caller's Ready.
            require(key(buf) in parent and parent[key(buf)].rodata_offset == buf.rodata_offset,
                    "global not forwarded")
            continue
        require(reg in regs, f"unknown pointer X{reg} at {caller.symbol}[{pc}]")
        src, off = regs[reg]
        indexed = reg in offsets
        if indexed:
            address = f"{addr(parent[src])} + BitVec.ofNat 64 {offsets[reg][1]}"
        elif isinstance(src, str):
            address = addr(parent[src]) + (f" + {off}#64" if off else "")
        else:
            address = _address(src, off)
        guards = active_premise((buf,), "True").count("→")
        proofs.append(f"(fun {' '.join(['_'] * guards)} => x{reg})" if guards else f"x{reg}")
        if fits and reg in fits:
            proofs.append(fits[reg])
        if indexed:
            proofs.append(f"fit{reg}")
        lines.append(f"  have x{reg} : snap.g[{reg}] = {address} := by")
        lines.append(f"    simp only [snap,block{block.idx}_out]")
        adds = []
        for i in reversed(range(block.start, pc)):
            row = rows[i]
            tag, f = row.tag, row.fields
            if tag in ("stp", "stpPre", "strU", "strbU"):
                continue
            if tag in ("subImm", "addImm") and f[1] == 31:
                continue
            lines.append(f"    unfold b{block.idx}_g_{i+1}")
            dests = (f[2], f[4]) if tag == "ldp" else (row.word & 31,)
            if tag == "strbPost":
                dests = (f[1],)
            for dst in dests:
                if dst != reg:
                    lines.append("    rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]")
                    continue
                lines.append("    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide)]")
                if tag == "orr" and f[:2] == (1, 0) and f[3:5] == (0, 31) and f[2] < 31:
                    lines.append("    rw [mov_orr_val _ _ _ (by decide)]")
                    reg = f[2]
                elif tag == "orrImm" and f[:4] == (1, 1, 0, 0) and f[4] < 31:
                    require(not adds and src is None and block.start, "expected low bit of stack address")
                    reg = f[4]
                    adds.append(("orOne", 1))
                    from .emit_block import _fields_ctor
                    mask = f"((LogicalImm.masks ({_fields_ctor(row)})).get (by decide +kernel)).1"
                    lines += [f"    have one : @Eq (BitVec 64) {mask} 1#64 := by",
                        "      apply BitVec.eq_of_toNat_eq",
                        "      decide +kernel",
                        "    have bit (g : Vector VA 31) :",
                        f"        Sail.BitVec.zeroExtend (IsaWitness.Release.Export.KitL1.logicalImmG (n := 64) .LogicalOp_ORR {reg}#5",
                        f"          {mask} g) 64 = g[{reg}] ||| 1#64 := by",
                        "      rw [one]",
                        "      simp (disch := decide) [IsaWitness.Release.Export.KitL1.logicalImmG, IsaWitness.Release.Export.KitL1.logicalOperandG,",
                        "        WordResult.read64, LogicalImm.applyOp, Sail.BitVec.zeroExtend]",
                        "    refine (bit _).trans ?_"]
                else:
                    require(tag in ("addImm", "subImm") and f[0] == 1 and f[4] == 0,
                            f"{caller.symbol}[{i}]: unsupported pointer definition")
                    reg = f[2]
                    adds.append((tag, f[3]))
                    lemma = tag + ("_sp_val" if reg == 31 else "_gpr_val _ _ _ _ _ _ (by decide)")
                    lines.append(f"    rw [{lemma}]")
                break
            if reg == 31:
                break
        if adds and adds[0][0] == "orOne":
            require(len(adds) == 2 and adds[1][0] == "addImm" and reg == 31 and
                    adds[1][1] % 2 == 0 and (depth - caller.frame) % 16 == 0 and
                    off == depth - caller.frame + adds[1][1] + 1, "need aligned SP plus even displacement")
            lines += ["    rw [sp, BitVec.add_assoc]",
                      f"    change (a.stack + {off-1}#64) ||| 1#64 = _",
                      "    rw [← BitVec.add_eq_or_of_and_eq_zero]",
                      "    · rw [BitVec.add_assoc]; rfl",
                      "    · apply BitVec.eq_of_toNat_eq",
                      "      rw [BitVec.toNat_and, BitVec.toNat_add]",
                      f"      change ((a.stack.toNat + {off-1}) % 2^64 &&& 1) = 0",
                      "      rw [Nat.and_one_is_mod]",
                      "      have aligned := h.frame.aligned",
                      "      omega"]
            continue
        base = off - sum(n if tag == "addImm" else -n for tag, n in adds)
        if reg == 31:
            # The address was formed at instruction i, possibly before the
            # final subtraction. Use the SP equality valid at that instruction.
            early = split and i < split[0]
            expected = split[1] if early else depth - caller.frame
            require(src is None and base == expected, "incorrect stack origin")
            proof = "savedSP" if early else "stack"
        elif block.start:
            if indexed:
                require(not adds, "arithmetic on indexed pointer")
                value = address
            elif isinstance(src, str):
                require(base >= 0, "negative rodata offset")
                value = addr(parent[src]) + (f" + {base}#64" if base else "")
            else:
                value = _address(src, base)
            require(live.setdefault(reg, value) == value, "conflicting live origins")
            proof = f"live{reg}"
        else:
            require(src == reg and base == 0, "incorrect entry origin")
            proof = f"h.reg{reg}"
        for tag, delta in reversed(adds):
            op = "+" if tag == "addImm" else "-"
            proof = f"congrArg (fun p : BitVec 64 => p {op} {delta}#64) ({proof})"
        if adds:
            lines.append(f"    refine ({proof}).trans ?_")
            for tag, _ in adds:
                if tag == "subImm":
                    lines.append("    rw [BitVec.sub_eq_add_neg]")
            count = len(adds) - int(src is not None and base == 0)
            if count:
                lines.append("    rw [" + ", ".join(["BitVec.add_assoc"] * count) + "]")
            lines.append("    rfl")
        else:
            lines.append(f"    exact {proof}")
    if required is not None:
        required.extend(live.items())
    params = "".join(f"\n    (live{i} : r.regs.gpr[{i}] = {v})" for i, v in live.items())
    return params, "\n".join(lines) + "\n", proofs


def forwarded_scalar(rows, block, scalar, value, *, required=None):
    """Transport a low word through unchanged registers and width-preserving MOV.

    Past a BL the source value must be supplied by the actual returned
    state's preserved register equation. Do not infer it from the listing.
    """
    reg, bits = scalar.reg, scalar.bits
    k = block.idx
    lines = [f"  have low{reg} : snap.g[{reg}].extractLsb' 0 {bits} = {value} := by",
             f"    simp only [snap,block{k}_out]"]
    for i in reversed(range(block.start, block.end)):
        row = rows[i]
        tag, f = row.tag, row.fields
        if tag in ("stp", "stpPre", "strU", "strbU") or (tag in ("addImm", "subImm") and f[1] == 31):
            continue
        lines.append(f"    unfold b{k}_g_{i+1}")
        for dst in ((f[2], f[4]) if tag == "ldp" else (row.word & 31,)):
            if reg != dst:
                lines.append("    rw [getElem_setIfInBounds_ne _ (by decide) (by decide)]")
                continue
            if bits == 32 and tag == "orr" and f[:2] == (0, 0) and f[3:5] == (0, 31) and f[2] < 31:
                reg = f[2]
                lines += ["    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide)]",
                          "    change WordResult.low _ = _",
                          f"    refine (WordResult.mov _ {dst}#5 {reg}#5).trans ?_",
                          "    rw [WordResult.read _ _ (by decide)]"]
                break
            require(tag == "orr" and f[:2] == (1, 0) and f[3:5] == (0, 31) and f[2] < 31,
                    "unsupported forwarded scalar instruction")
            reg = f[2]
            lines.append("    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide),"
                         " mov_orr_val _ _ _ (by decide)]")
            break
    if block.start:
        if required is not None:
            required.append((reg, value))
        label = f"savedScalar{scalar.reg}"
        param = f"\n    ({label} : r.regs.gpr[{reg}].extractLsb' 0 {bits} = {value})"
    else:
        require(value == f"a.x{reg}", "different scalar at entry")
        param, label = "", f"h.scalar{reg}"
    return param, "\n".join(lines) + f"\n    exact {label}\n"


def indexed_ready(parent, child, rows, pc):
    """Project loop-entry facts onto the actual pre-call snapshot for indexed slices."""
    from .function_entry import _camel_name, active, key, pointers, scalar_source
    caller, callee = parent.spec, child.spec
    name, target = _camel_name(caller.symbol), _camel_name(callee.symbol)
    regs = pointers(caller, rows, pc, parent.depth)
    offsets = indexed_offsets(caller, callee, rows, pc, regs)
    require(offsets and len(caller.loops) == 1 and isinstance(caller.loops[0].count, int),
            "expected one fixed-trip indexed loop")
    loop, = caller.loops
    block, = (b for b in parent.blocks if b.end == pc)
    require(0 < block.start == loop.head < pc and
            all(r.tag != "ldp" for r in rows[block.start:pc]), "expected a header without pair loads")
    required = []
    pointer_proofs(caller, callee, rows, pc, parent.depth, block, regs, required=required)
    snap = (f"{name}Blocks.block{block.idx}_out (base {name}.listing) "
            "r.regs.gpr r.regs.SP_EL0 none (el0ReadByte? (seeReset r))")
    arguments, indices = [], []
    for scalar in callee.scalars:
        require(scalar.domain == "True" and
                scalar_source(rows, pc, scalar.reg, scalar.bits, caller) is None,
                "expected a scalar from the live snapshot")
        arguments.append(f"(({snap}).g[{scalar.reg}].extractLsb' 0 {scalar.bits})")
    sources = {key(b): b for b in active(caller)}
    for b in active(callee):
        if b.reg in offsets:
            j, _ = offsets[b.reg]
            require(isinstance(sources[regs[b.reg][0]].size, int), "expected a fixed table span")
            indices.append(j)
            arguments.append("i")
    live, proofs = "", ""
    for reg, value in required:
        for j in indices:
            value = value.replace(f" * {j})", " * i)")
        value = value.replace("(0 + ", "(")
        live += f"\n    (x{reg} : EC.gprAt r {reg} = {value})"
        proofs += f"\n  · rw [← EC.gprAt_eq_getElem (i := {reg}) (by decide)]; simpa only [Nat.zero_add] using x{reg}"
    fits = "\n  · omega" * len(indices)
    imm, = rows[pc].fields
    return f"""
theorem fromLoop_{pc} {{E : Env}} {{P : VA → Prop}} {{a : Standalone.{name}.Args}} {{s₀ r u v : State}}
    (h : Standalone.{name}.Ready E P a s₀) (i : Nat) (hi : i < {loop.count})
    (walk : Walks (seeReset s₀) (seeReset r))
    (sp : r.regs.SP_EL0 = s₀.regs.SP_EL0 - {caller.frame}#64){live}
    (filled : Filled P (el0ReadByte? (seeReset r)))
    (atU : At E pc_{pc} u) (snap : atSnap r ({snap}) u)
    (bl : BlPost u v {imm}#26) (blRun : Run E 1 u v) :
    Standalone.{target}.Ready E P (child_{pc} a pc_{pc} {' '.join(arguments)}) v := by
  have mem : Mapped P r := ⟨fun q hq => walk.normal (h.memory.normal q hq),h.memory.low,filled⟩
  refine blockBind_{pc} h (base {name}.listing) r walk mem ?_{" i ?_" * len(indices)}{" ?_" * len(required)} u v atU snap bl blRun
  · rw [sp,h.sp]; bv_omega{fits}{proofs}
"""
