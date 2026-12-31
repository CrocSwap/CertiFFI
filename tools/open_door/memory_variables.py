# SPDX-License-Identifier: Apache-2.0
"""Program variables (`WorksVars` / `CertifiedVars`) for memory.py, memory_ways.py, memory_example.py and check.py.

A variable stands at a fixed address in `.data`, `.bss`, or (if `ro`) `.rodata` of a `-static -no-pie` program.
"""
import re

from tools.open_door import long_code, variables

VARS = "CertiFFI.Card.Entry.CallSafety.MemoryVars"


def parse_variables(text, layouts, taken):
    """Parse the comma-separated list behind `variables` into a list of `Thing`s with `var=True`."""
    from tools.open_door.memory import BITS, KEYWORDS, LEAN, NAME, OWN, TAKEN, Thing, stop, why_taken
    out, seen_names, seen_syms = [], set(), set()
    for raw in text.split(","):
        part = raw.strip()
        if not part:
            stop("variables: empty entry behind `variables`")
        m = re.fullmatch(
            rf"(ro|rw)\s+({NAME})(?:\s*=\s*([A-Za-z_][A-Za-z0-9_.$]*)(?:@(0x[0-9a-fA-F]+|0|[1-9][0-9]*))?|@(0x[0-9a-fA-F]+|0|[1-9][0-9]*))?\s*:\s*(.+)",
            part, re.A,
        )
        if not m:
            stop(f"variables: cannot read `{part}`. Write `rw` or `ro`, a name, `:` and a type, e.g. `rw count : U64` or `rw n = count.0 : U64`")
        mode, lean_name, eq_sym, eq_addr, direct_addr, type_str = m.groups()
        sym = eq_sym or lean_name
        addr_str = eq_addr or direct_addr
        addr = int(addr_str, 0) if addr_str else None
        if lean_name in seen_names:
            stop(f"variables: {lean_name} is named twice")
        if lean_name in taken or lean_name in KEYWORDS or lean_name in OWN or lean_name in LEAN or lean_name in TAKEN or re.fullmatch(r"From\d+", lean_name):
            stop(f"variables: the name {lean_name} is taken: {'an argument has it already' if lean_name in taken else why_taken(lean_name)}. Choose another one, e.g. `{mode} other = {sym} : {type_str}`")
        if (sym, addr) in seen_syms:
            stop(f"variables: {sym} is named twice")
        seen_names.add(lean_name)
        seen_syms.add((sym, addr))
        writes = mode == "rw"
        type_str = type_str.strip()
        if lm := re.fullmatch(r"([A-Za-z][A-Za-z0-9_]*)\s+length\s+(-?\d+|[A-Za-z_]\w*)", type_str, re.A):
            ty, raw_cnt = lm[1], lm[2]
            if ty not in BITS:
                if ty in layouts:
                    stop(f"variables: {lean_name}: array of struct {ty} is not supported; use a number type (U8..U64, I8..I64) with `length N`")
                stop(f"variables: {lean_name}: unknown type {ty} (expected U8..U64, I8..I64)")
            if not raw_cnt.isdigit() or int(raw_cnt) == 0:
                stop(f"variables: {lean_name}: length {raw_cnt} must be a positive integer")
            out.append(Thing(lean_name, writes, size=BITS[ty] // 8, length=(int(raw_cnt),),
                             var=True, var_symbol=sym, var_addr=addr, var_scalar=False))
        elif type_str in BITS:
            out.append(Thing(lean_name, writes, size=BITS[type_str] // 8,
                             var=True, var_symbol=sym, var_addr=addr, var_scalar=True))
        elif type_str in layouts:
            out.append(Thing(lean_name, writes, struct=layouts[type_str],
                             var=True, var_symbol=sym, var_addr=addr, var_scalar=False))
        else:
            stop(f"variables: {lean_name}: unknown type `{type_str}` (expected U8..U64, I8..I64, a declared struct, or a number type with `length N`)")
    return out


def var_size_align(t):
    """(byte_size, required_alignment) for a variable `Thing`."""
    if t.struct:
        return t.struct.size, t.struct.align
    if t.var_scalar:
        return t.size, t.size
    return t.size * t.length[0], t.size


def is_var_array(t):
    return bool(getattr(t, "var", False) and not t.struct and not t.var_scalar)


def from_file(elf_path, function, m, const_bytes):
    """Read and validate each variable in `m.variables` from ELF `elf_path` against types, sizes, alignment, code, and `const_bytes`."""
    from tools.open_door import check
    from tools.open_door.memory import stop
    if not m.variables:
        return {}
    if not elf_path:
        stop("a function with `variables` needs --elf: the claim holds the address and size of each variable from the program file")
    data = elf_path.read_bytes()
    try:
        variables.StaticFile(data)
    except ValueError as why:
        stop(f"variables: {why}")
    at_fn, words_fn = check.function(data, function)
    codes = [(str(function), at_fn, len(words_fn))]
    try:
        found = variables.read(data, [(t.var_symbol, t.writes, t.var_addr) for t in m.variables], codes)
    except ValueError as why:
        stop(f"variables: {why}")
    out = {}
    for t, v in zip(m.variables, found):
        want_size, want_align = var_size_align(t)
        if v.size != want_size:
            stop(f"variables: {t.name} ({v.name}) has {v.size} bytes in the program file, and the description says {want_size} bytes")
        if v.at % want_align != 0:
            stop(f"variables: {t.name} ({v.name}) at {v.at:#x} is not aligned to {want_align} bytes")
        for cname, (cat, craw) in const_bytes.items():
            if not (v.at + v.size <= cat or cat + len(craw) <= v.at):
                stop(f"variables: {t.name} ({v.at:#x}, {v.size} bytes) overlaps constant {cname} ({cat:#x}, {len(craw)} bytes)")
        out[t.name] = (v.name, v.at, v.size, t.writes)
    return out


def written_vars(text):
    """{lean_name: (sym_name, address, size, written)} read from `Memory.lean`."""
    return {
        n: (sym, int(at, 16), int(sz), wr == "true")
        for n, sym, at, sz, wr in re.findall(
            r'^def (\w+)_ : Variable := ⟨"([^"]*)", (0x[0-9a-f]+), (\d+), \[[^\n]*\], (true|false)⟩$',
            text,
            re.M,
        )
    }


def same_variables(data, files, name, found):
    """For `check`, which has compared the whole head with what `memory` writes (`memory.compared`) before: verify that the variables described in `Memory.lean` match `--variable` in order, name, address, size and writability."""
    from tools.open_door import memory
    file = next((f for f in files if f.name == "Memory.lean" and f.parent.name == name), None)
    if file is None:
        return
    text = file.read_text(encoding="utf-8")
    head = text.split(memory.THEN)[0]
    stop_pfx = f"NOT CHECKED: OpenDoor/{name}/Memory.lean: "
    if not text.startswith(memory.BEGIN):
        raise SystemExit(f"{stop_pfx}it does not begin with a description")
    m = memory.read(memory.source_in(text))
    written = written_vars(head)
    if len(written) != len(m.variables):
        raise SystemExit(f"{stop_pfx}the statement defines {len(written)} variable(s), and the description names {len(m.variables)}")
    said = []
    for t in m.variables:
        if t.name not in written:
            raise SystemExit(f"{stop_pfx}variable {t.name} is missing from the statement")
        said.append((t.name, t.var_symbol, t.var_addr, t.writes, var_size_align(t)[0], *written[t.name]))
    if len(said) != len(found):
        raise SystemExit(
            f"{stop_pfx}the description names {len(said)} variable{'s' if len(said) != 1 else ''} behind `variables`, "
            f"and --variable gives {len(found)}. Give --variable once for each of them, in the same order"
        )
    if not said:
        return
    try:
        sf = variables.StaticFile(data)
    except ValueError as why:
        raise SystemExit(f"{stop_pfx}{why}") from None
    for (lean_name, desc_sym, desc_addr, desc_rw, desc_sz, st_sym, st_at, st_size, st_rw), v in zip(said, found):
        if (st_sym, st_at, st_size) != (v.name, v.at, v.size):
            raise SystemExit(
                f"{stop_pfx}{lean_name} ({st_sym}) has {st_size} bytes at {st_at:#x} there, and --variable {v.name} gives "
                f"{v.size} bytes at {v.at:#x}. Give the variables in the same order as the description"
            )
        if desc_sym != st_sym:
            raise SystemExit(f"{stop_pfx}the description says that {lean_name} is {desc_sym}, and the statement uses {st_sym}")
        if desc_addr is not None and desc_addr != st_at:
            raise SystemExit(f"{stop_pfx}the description says that {lean_name} stands at {desc_addr:#x}, and the statement uses {st_at:#x}")
        if desc_rw != st_rw:
            raise SystemExit(f"{stop_pfx}the description says that {lean_name} is {'rw' if desc_rw else 'ro'}, and the statement uses {str(st_rw).lower()}")
        if desc_sz != st_size:
            raise SystemExit(f"{stop_pfx}the description gives {desc_sz} bytes for {lean_name}, and the statement uses {st_size}")
        if st_rw and not v.can_write:
            raise SystemExit(f"{stop_pfx}{lean_name} ({st_sym}) is marked rw, and in the program file it lies in memory that cannot be written")
        try:
            elf_v = variables.one(sf, desc_sym, st_rw, desc_addr)
        except ValueError as why:
            raise SystemExit(f"{stop_pfx}{lean_name}: {why}") from None
        if (elf_v.at, elf_v.size) != (st_at, st_size):
            raise SystemExit(
                f"{stop_pfx}in the program file {desc_sym} stands at {elf_v.at:#x} and has {elf_v.size} bytes, "
                f"and the statement takes {st_size} bytes at {st_at:#x} for {lean_name}"
            )


def cli_hint(w):
    """Command-line `--constant` and `--variable` hint printed after writing `Memory.lean`."""
    parts = []
    for t in w.m.constants:
        parts.append(f"--constant {t.name if t.source == t.name else f'{t.name}={w.bytes[t.name][0]:#x}:{t.size * t.count}'}")
    for t in w.m.variables:
        sym, at_, _, _ = w.var_places[t.name]
        parts.append(f"--variable {sym}{f'={at_:#x}' if t.var_addr is not None else ''}")
    return " ".join(parts)


# ---------------------------------------------------------------------------
# Memory.lean emission (sections 2, 3, 4, 5)
# ---------------------------------------------------------------------------

def emit_claim(w):
    """Emit section 2 of `Memory.lean` when `w.m.variables` is non-empty."""
    from tools.open_door.memory import find, name, req_numbers, stop
    m = w.m
    w.put("", "/-! ## 2. The claim -/")
    for t in m.structs:
        parts = ", ".join(f"⟨{o}, {b}, 1, []⟩" for _, b, o in t.struct.fields)
        use = ".fill" if t.fill else ".update" if t.writes else ".read"
        w.put(f"abbrev {t.name}Block : Block := ⟨{w.place(t)}, {t.struct.size}, {t.struct.align}, [{parts}], "
              f"{use}, {str(t.null).lower()}, false⟩")
    for t in m.arrays:
        if len(t.length) == 1:
            length = f".fixed {t.length[0]}"
        elif t.length[0] == "x":
            _, r, _, k, b, signed = t.length
            length = f".reg {r}" if k == 1 and b == 64 and not signed else f".computed (.reg {r} {b} {str(signed).lower()}) 0 1 {k}"
        else:
            k, s, f, signed = t.length
            src = w.thing(s)
            _, b, o = find({s: src}, (s, f), None, t.name)
            length = f".stored ({w.place(src)}) {o} {b}" if k == 1 and not signed else f".computed (.stored ({w.place(src)}) {o} {b} {str(signed).lower()}) 0 1 {k}"
        use = ".fill" if t.fill else ".update" if t.writes else ".read"
        w.put(f"abbrev {t.name}Array : ArrayArg := ⟨{t.size}, {w.place(t)}, {length}, {use}⟩")
    bs, as_ = ", ".join(f"{t.name}Block" for t in m.structs), ", ".join(f"{t.name}Array" for t in m.arrays)
    w.put(f"abbrev blocks : List Block := [{bs}]", f"abbrev arrays : List ArrayArg := [{as_}]")
    for t in m.structs:
        fs, y = t.struct.fields, t.struct.name
        w.put(f"/-- `{t.name}` as it stands in memory, and back. -/",
              f"def {t.name}Cells (y : {y}) : Contents {t.name}Block.parts :=",
              "  (" + ", ".join(f"#v[y.{name(f)}]" for f, *_ in fs) + ", ())",
              f"def {t.name}Of (c : Contents {t.name}Block.parts) : {y} :=",
              "  { " + ", ".join(f"{name(f)} := c{'.2' * i}.1[0]" for i, (f, *_) in enumerate(fs)) + " }")
    w.tables()
    for t in m.variables:
        if t.name not in w.var_places:
            stop(f"{w.name}: `variables` needs the program file (--elf): the claim holds the place of {t.name}")
        at_ = t.var_addr if t.var_addr is not None else w.var_places[t.name][1]
        sym, sz, wr = t.var_symbol, var_size_align(t)[0], t.writes
        wrs = str(wr).lower()
        mode_note = "written" if wr else "read only"
        if t.var_scalar:
            w.put(f"/-- `{t.name}` in the program's data: {sz} byte{'s' if sz != 1 else ''} at {at_:#x}, {mode_note}. -/",
                  f'def {t.name}_ : Variable := ⟨"{sym}", {at_:#x}, {sz}, [⟨0, {t.size}, 1, []⟩], {wrs}⟩',
                  f"abbrev {t.name}Block (s : State) : Block := {t.name}_.block s 0 {t.size}",
                  f"def {t.name}Cells (y : BitVec {8 * t.size}) : Contents {t.name}_.parts := (#v[y], ())",
                  f"def {t.name}Of (c : Contents {t.name}_.parts) : BitVec {8 * t.size} := c.1[0]")
        elif t.struct:
            fs, y = t.struct.fields, t.struct.name
            parts = ", ".join(f"⟨{o}, {b}, 1, []⟩" for _, b, o in fs)
            w.put(f"/-- `{t.name}` in the program's data: {sz} bytes at {at_:#x}, {mode_note}. -/",
                  f'def {t.name}_ : Variable := ⟨"{sym}", {at_:#x}, {sz}, [{parts}], {wrs}⟩',
                  f"abbrev {t.name}Block (s : State) : Block := {t.name}_.block s 0 {t.struct.align}",
                  f"def {t.name}Cells (y : {y}) : Contents {t.name}_.parts :=",
                  "  (" + ", ".join(f"#v[y.{name(f)}]" for f, *_ in fs) + ", ())",
                  f"def {t.name}Of (c : Contents {t.name}_.parts) : {y} :=",
                  "  { " + ", ".join(f"{name(f)} := c{'.2' * i}.1[0]" for i, (f, *_) in enumerate(fs)) + " }")
        else:
            cnt = t.length[0]
            w.put(f"/-- `{t.name}` in the program's data: {cnt} entries of {t.size} byte{'s' if t.size != 1 else ''} at {at_:#x}, {mode_note}. -/",
                  f'def {t.name}_ : Variable := ⟨"{sym}", {at_:#x}, {sz}, [⟨0, {t.size}, {cnt}, []⟩], {wrs}⟩',
                  f"abbrev {t.name}Array (s : State) : ArrayArg := {t.name}_.array s 0 {t.size} {cnt}")
    w.put(f"abbrev vars : List Variable := [{', '.join(t.name + '_' for t in m.variables)}]")

    xs = {t.name: "x" + ".2" * i + ".1" for i, t in enumerate(m.structs)}
    xs |= {t.name: "ys" + ".2" * i + ".1" for i, t in enumerate(m.arrays)}
    xs |= {t.name: "zs" + ".2" * i + ".1" for i, t in enumerate(m.variables)}
    w.xs = xs
    w.starts = []
    w.within = []

    get = []
    for t in m.structs:
        x = xs[t.name]
        get.append(f"{t.name} := " + (f"({x} : Option (Contents {t.name}Block.parts)).map ({t.name}Of)" if t.null else f"{t.name}Of {x}"))
    for t in m.arrays:
        get.append(f"{t.name} := {xs[t.name]}")
    for t in m.variables:
        z = xs[t.name]
        if t.var_scalar or t.struct:
            get.append(f"{t.name} := {t.name}Of {z}")
        else:
            get.append(f"{t.name} := {z}.1.toList")
    x_arg = "x" if m.structs else "_x"
    y_arg = "ys" if m.arrays else "_ys"
    w.put("/-- The values of what the caller and the program's variables hold. -/",
          f"def view (_a : Args) ({x_arg} : Ins blocks) ({y_arg} : Rows arrays) (zs : Before vars) : Mem :=",
          "  { " + ", ".join(get) + " }")

    w.result = {"all": "Mem", "some": "After", "none": "Unit"}[w.kind]

    def give_caller(t):
        if not t.writes:
            return "()"
        if not t.struct:
            return f"r.{t.name}"
        return f"r.{t.name}.map {t.name}Cells" if t.null else f"{t.name}Cells r.{t.name}"

    def give_var(t):
        if not t.writes:
            return "()"
        if t.var_scalar or t.struct:
            return f"{t.name}Cells r.{t.name}"
        return f"(toVector {t.length[0]} r.{t.name}, ())"

    r_arg = "r" if w.kind != "none" else "_r"
    b_s = "(" + ", ".join([give_caller(t) for t in m.structs] + ["()"]) + ")" if m.structs else "()"
    b_a = "(" + ", ".join([give_caller(t) for t in m.arrays] + ["()"]) + ")" if m.arrays else "()"
    b_v = "(" + ", ".join([give_var(t) for t in m.variables] + ["()"]) + ")"
    w.put("/-- What the model gives, as it stands in memory. -/",
          f"def back ({r_arg} : {w.result}) : Outs blocks × Results arrays × Claim.Memory.After vars :=",
          f"  ({b_s}, {b_a}, {b_v})")

    if m.requires:
        rnums = req_numbers(m)
        lets = "".join(f"let {nm} := {f'a {r}' if b == 64 else f'(a {r}).setWidth {b}'}; " for nm, b, r in rnums)
        a_nm = "a" if rnums else "_a"
        w.put("/-- The conditions on the call beside those of `WorksVars`. -/",
              f"def allowed ({a_nm} : Args) (x : Ins blocks) (ys : Rows arrays) (zs : Before vars) : Prop :=",
              f"  (let m := view {a_nm} x ys zs; {lets}{m.requires})")
    else:
        w.put("/-- The conditions on the call beside those of `WorksVars`. -/",
              "def allowed (_ : Args) (_ : Ins blocks) (_ : Rows arrays) (_ : Before vars) : Prop := True")

    args_ty = "".join(f"BitVec {b} → " for _, b, _ in m.numbers)
    gives = "" if w.kind == "none" else w.result
    ret = f"BitVec {m.returns[0]}" if m.returns else ""
    if not ret and not gives:
        stop("the function returns nothing and writes nothing: there is nothing to prove")
    w.model = f"Mem → {args_ty}{' × '.join(x for x in (ret, gives) if x)}"
    val_args = "".join(f" (a {r})" if b == 64 else f" ((a {r}).setWidth {b})" for _, b, r in m.numbers)
    call = f"model (view a x ys zs){val_args}"
    w.callm = "model m0" + "".join(f" (arg {b} s {r})" for _, b, r in m.numbers)
    val = f"({call}).1" if ret and gives else call if ret else "()"
    aft = f"({call}).2" if ret and gives else f"({call})" if gives else "()"
    w.val = f"({w.callm}).1" if ret and gives else w.callm if ret else None
    w.aft = f"({w.callm}).2" if ret and gives else f"({w.callm})" if gives else "()"
    answer = f".bits {m.returns[1]} 0 {m.returns[0]}" if m.returns else ".void"
    w.answer = answer
    w.answer_type = " × ".join(x for x in (ret, gives) if x)
    w.put("/-- Result and memory afterwards, in the words of `WorksVars`. -/",
          f"def value (model : {w.model}) (a : Args) (x : Ins blocks) (ys : Rows arrays) (zs : Before vars) :",
          f"    {ret or 'Unit'} × Outs blocks × Results arrays × Claim.Memory.After vars :=",
          f"  ({val}, back {aft if gives else '()'})")

    const_list = "[" + ", ".join(f"{t.name}_" for t in m.constants) + "]"
    var_list = "[" + ", ".join(f"{t.name}_" for t in m.variables) + "]"
    w.statement = (
        f"WorksVars false 0#64 {const_list} {var_list} code [] blocks arrays [] [] false 18 ({answer}) [] "
        f"allowed (fun _ _ _ _ => {m.stack}) none (value model)"
    )
    w.put("/-- **The statement.** `model` gets the memory" +
          (f" and the number{'s' if len(m.numbers) > 1 else ''} {', '.join(n for n, *_ in m.numbers)}" if m.numbers else "") +
          " and gives " + " and ".join(x for x in ("the result" if ret else "", "the memory afterwards" if gives else "") if x) + ". -/",
          f"def Claim (model : {w.model}) : Prop :=",
          f"  {w.statement}")


def emit_objects(w):
    """Emit section 3 (`objects`, `touched`, `Here`, plus `fillObjects` if needed) with constants before variables."""
    m = w.m
    w.put("", "/-! ## 3. The memory at one moment of the run -/")
    objs = [f"stackObj s {m.stack}"]
    at = {}
    for t in m.structs:
        at[t.name] = len(objs)
        cells = f"m.{t.name}.map {t.name}Cells" if t.null else f"{t.name}Cells m.{t.name}"
        objs.append(f"{'maybeObj' if t.null else 'blockObj'} s {t.name}Block (by decide) ({cells})")
    for t in m.arrays:
        at[t.name] = len(objs)
        objs.append(f"arrayObj s {t.name}Array m0.{t.name}.length m.{t.name}")
    for t in m.constants:
        objs.append(f"constantObj 0 {t.name}_")
    for t in m.variables:
        at[t.name] = len(objs)
        if t.var_scalar:
            objs.append(f"varObj s 0 {t.size} {t.name}_ (by decide) ({t.name}Cells m.{t.name})")
        elif t.struct:
            objs.append(f"varObj s 0 {t.struct.align} {t.name}_ (by decide) ({t.name}Cells m.{t.name})")
        else:
            objs.append(f"varArrayObj s 0 {t.size} {t.length[0]} {t.name}_ m0.{t.name}.length m.{t.name}")
    w.at = at
    used = "m0" if (m.arrays or any(is_var_array(t) for t in m.variables)) else "_m0"
    w.put(f"def objects (s : State) ({used} m : Mem) : List Obj :=",
          "  [" + ",\n    ".join(objs) + "]",
          "/-- The areas that the function may touch, for a call with the memory `m0`. -/",
          "def touched (s : State) (m0 : Mem) : List Area := (objects s m0 m0).map Obj.area",
          "/-- `Here s m0 m V`: the call began with the values `m0`, the memory `V` of this moment holds the values `m`, and nothing else has changed. -/",
          "abbrev Here (s : State) (m0 m : Mem) (V : Bytes) : Prop := Now s (touched s m0) (objects s m0 m) V")
    if w.fills:
        fobjs = [f"stackObj s {m.stack}"]
        for t in m.structs:
            if t.fill:
                fobjs.append(f"fillObj s {t.name}Block ws_{t.name}")
            else:
                cells = f"m.{t.name}.map {t.name}Cells" if t.null else f"{t.name}Cells m.{t.name}"
                fobjs.append(f"{'maybeObj' if t.null else 'blockObj'} s {t.name}Block (by decide) ({cells})")
        for t in m.arrays:
            if w.is_prefix(t):
                fobjs.append(f"prefixObj s {t.name}Array m0.{t.name}.length ys_{t.name}")
            elif t.fill:
                fobjs.append(f"fillArrayObj s {t.name}Array m0.{t.name}.length ws_{t.name}")
            else:
                fobjs.append(f"arrayObj s {t.name}Array m0.{t.name}.length m.{t.name}")
        for t in m.constants:
            fobjs.append(f"constantObj 0 {t.name}_")
        for t in m.variables:
            if t.var_scalar:
                fobjs.append(f"varObj s 0 {t.size} {t.name}_ (by decide) ({t.name}Cells m.{t.name})")
            elif t.struct:
                fobjs.append(f"varObj s 0 {t.struct.align} {t.name}_ (by decide) ({t.name}Cells m.{t.name})")
            else:
                fobjs.append(f"varArrayObj s 0 {t.size} {t.length[0]} {t.name}_ m0.{t.name}.length m.{t.name}")
        fdoc = ("/-- `FillHere`: during the run, `outStruct`s and `outArray`s hold only what was written so far. -/"
                if any(t.fill for t in m.arrays) else
                "/-- `FillHere`: during the run, `outStruct`s hold only the fields written so far. -/")
        w.put(f"def fillObjects (s : State) ({used} m : Mem) {w.fill_params()} : List Obj :=",
              "  [" + ",\n    ".join(fobjs) + "]",
              fdoc,
              f"abbrev FillHere (s : State) (m0 m : Mem) {w.fill_params()} (V : Bytes) : Prop :=",
              f"  Now s (touched s m0) (fillObjects s m0 m {w.fill_names()}) V")


def emit_call(w):
    """Emit section 4 (`Call`, address/length helpers, `begin_`, `Call.start`)."""
    from tools.open_door.memory import name, req_numbers, tuple_
    m = w.m
    w.put("", "/-! ## 4. What a proof may use about the call -/", "structure Call (E : Env) (s : State) (m0 : Mem) : Prop where")
    for t in m.structs:
        n = t.name
        if t.null:
            w.put(f"  {n}_given : ∀ y, m0.{n} = some y → BlockGiven {n}Block E s ({n}Cells y)",
                  f"  {n}_null : m0.{n} = none → {n}Block.base s = 0")
        else:
            w.put(f"  {n}_given : BlockGiven {n}Block E s ({n}Cells m0.{n})")
    for t in m.arrays:
        w.put(f"  {t.name}_given : ArrayGiven {t.name}Array E s m0.{t.name}")
    for t in m.variables:
        n = t.name
        if t.var_scalar or t.struct:
            w.put(f"  {n}_given : BlockGiven ({n}Block s) E s ({n}Cells m0.{n})")
        else:
            w.put(f"  {n}_given : ArrayGiven ({n}Array s) E s m0.{n}")
    w.put("  apart : ApartAll [] (touched s m0)")
    if m.requires:
        lets = "".join(f"let {nm} := arg {b} s {r}; " for nm, b, r in req_numbers(m))
        w.put(f"  required : (let m := m0; {lets}{m.requires})")
    if m.stack:
        w.put(f"  room : StackGiven {m.stack} E s")
    if m.constants:
        w.put("  /-- The bytes of the program file stand in memory. -/", "  file : FileData s 0 tables")
    w.put("variable {E : Env} {s : State} {m0 m : Mem} {V : Bytes}")

    # Caller struct & array helper lemmas (same as Writer.call)
    for t in m.structs + m.arrays:
        n = t.name
        if t.of:
            own = w.thing(t.of[0])
            i = w.index(*t.of)
            proof = f"call.{own.name}_given.pointer ((call.{own.name}_given.holds (.in{'r' if own.writes else 'l'} rfl)){'.2' * i}.1 0 (by decide))"
            if own.null:
                given = f"call.{own.name}_given y there"
                if t.struct:
                    w.put(f"/-- The field `{own.name}.{t.of[1]}` is the address of `{n}`. -/",
                          f"theorem Call.{n}_at (call : Call E s m0) {{y : {own.struct.name}}} (there : m0.{own.name} = some y) : y.{name(t.of[1])} = {n}Block.base s :=",
                          f"  (({given}).pointer ((({given}).holds (.in{'r' if own.writes else 'l'} rfl)){'.2' * i}.1 0 (by decide))).symm")
                else:
                    w.put(f"/-- The field `{own.name}.{t.of[1]}` is the address of `{n}`. -/",
                          f"theorem Call.{n}_at (call : Call E s m0) {{y : {own.struct.name}}} (there : m0.{own.name} = some y) : y.{name(t.of[1])} = itemAt s {n}Array 0 :=",
                          f"  Eq.trans (Eq.symm (({given}).pointer ((({given}).holds (.in{'r' if own.writes else 'l'} rfl)){'.2' * i}.1 0 (by decide)))) (itemAt_zero s {n}Array)")
            else:
                w.put(f"/-- The field `{own.name}.{t.of[1]}` is the address of `{n}`. -/",
                      f"theorem Call.{n}_at (call : Call E s m0) : m0.{own.name}.{name(t.of[1])} = " +
                      (f"{n}Block.base s := ({proof}).symm" if t.struct else f"itemAt s {n}Array 0 :=\n  Eq.trans (Eq.symm ({proof})) (itemAt_zero s {n}Array)"))
        elif t.struct:
            w.put(f"theorem {n}_at (s : State) : s.regs.gpr[{t.reg}] = {n}Block.base s := rfl")
        else:
            w.put(f"theorem {n}_at (s : State) : s.regs.gpr[{t.reg}] = itemAt s {n}Array 0 := itemAt_zero s {n}Array")
        if t.struct and t.null:
            w.put(f"theorem Call.{n}_some (call : Call E s m0) {{y : {t.struct.name}}} (there : m0.{n} = some y) : {n}Block.base s ≠ 0 := (call.{n}_given y there).some")
        if not t.struct:
            w.length(t)
            low = f"call.{n}_given.low"
            w.put("/-- Two positions have the same address only if they are the same. -/",
                  f"theorem Call.{n}_same (call : Call E s m0) {{i j : Nat}} (hi : i ≤ m0.{n}.length) (hj : j ≤ m0.{n}.length) :",
                  f"    itemAt s {n}Array i = itemAt s {n}Array j ↔ i = j := itemAt_inj {low} (by decide) hi hj",
                  f"theorem Call.{n}_less (call : Call E s m0) {{i j : Nat}} (hi : i ≤ m0.{n}.length) (hj : j ≤ m0.{n}.length) :",
                  f"    itemAt s {n}Array i < itemAt s {n}Array j ↔ i < j := itemAt_lt {low} (by decide) hi hj",
                  f"theorem Call.{n}_le (call : Call E s m0) {{i j : Nat}} (hi : i ≤ m0.{n}.length) (hj : j ≤ m0.{n}.length) :",
                  f"    itemAt s {n}Array i ≤ itemAt s {n}Array j ↔ i ≤ j := itemAt_le {low} (by decide) hi hj")
            if not t.fill:
                w.put("/-- An array never changes its length. -/",
                      f"theorem {n}_length{' ' + w.fill_implicit() if w.fills else ''} (now : {w.here()}) : m.{n}.length = m0.{n}.length :=",
                      f"  ArrayHolds.length (now.holds _ (List.mem_of_getElem? (i := {w.at[n]}) rfl))")

    # Array variable helper lemmas
    for t in m.variables:
        if not is_var_array(t):
            continue
        n, A = t.name, f"({t.name}Array s)"
        low = f"call.{n}_given.low"
        w.put(f"theorem Call.{n}_count (call : Call E s m0) : m0.{n}.length = {t.length[0]} := call.{n}_given.count",
              "/-- Two positions have the same address only if they are the same. -/",
              f"theorem Call.{n}_same (call : Call E s m0) {{i j : Nat}} (hi : i ≤ m0.{n}.length) (hj : j ≤ m0.{n}.length) :",
              f"    itemAt s {A} i = itemAt s {A} j ↔ i = j := itemAt_inj {low} (by dsimp only [{n}Array, Variable.array]; decide) hi hj",
              f"theorem Call.{n}_less (call : Call E s m0) {{i j : Nat}} (hi : i ≤ m0.{n}.length) (hj : j ≤ m0.{n}.length) :",
              f"    itemAt s {A} i < itemAt s {A} j ↔ i < j := itemAt_lt {low} (by dsimp only [{n}Array, Variable.array]; decide) hi hj",
              f"theorem Call.{n}_le (call : Call E s m0) {{i j : Nat}} (hi : i ≤ m0.{n}.length) (hj : j ≤ m0.{n}.length) :",
              f"    itemAt s {A} i ≤ itemAt s {A} j ↔ i ≤ j := itemAt_le {low} (by dsimp only [{n}Array, Variable.array]; decide) hi hj",
              "/-- An array never changes its length. -/",
              f"theorem {n}_length{' ' + w.fill_implicit() if w.fills else ''} (now : {w.here()}) : m.{n}.length = m0.{n}.length :=",
              f"  ArrayHolds.length (now.holds _ (List.mem_of_getElem? (i := {w.at[n]}) rfl))")

    # begin_
    pat_x, pat_y = tuple_("x", m.structs), tuple_("y", m.arrays)
    pat_z = "⟨" + "".join(f"⟨z{j}, ⟨⟩⟩, " if is_var_array(t) else f"z{j}, " for j, t in enumerate(m.variables)) + "⟨⟩⟩"
    px, py, pz = pat_x.replace("⟨⟩", "()"), pat_y.replace("⟨⟩", "()"), pat_z.replace("⟨⟩", "()")
    w.put("/-- `WorksVars` speaks of blocks, rows and variables; this is the same in values. -/",
          "theorem begin_ {x : Ins blocks} {ys : Rows arrays} {zs : Before vars}",
          "    (given : All E s blocks x) (supply : Supply E s arrays ys) (vgiven : VariablesGiven 0 E s vars zs)",
          "    (ok : allowed (argsOf s) x ys zs)" +
          (" (file : FileData s 0 tables)" if m.constants else "") +
          (f" (lent : {m.stack} ≠ 0 → StackGiven {m.stack} E s)" if m.stack else ""),
          f"    (apart : ApartAll [] ({w.lent} :: ({w.areas_of()}))) :",
          f"    touched s (view (argsOf s) x ys zs) = {w.lent} :: ({w.areas_of()}) ∧ Call E s (view (argsOf s) x ys zs) := by",
          f"  obtain {pat_x} := x",
          f"  obtain {pat_y} := ys",
          f"  obtain {pat_z} := zs")
    nulls = [i for i, t in enumerate(m.structs) if t.null]
    for i in nulls:
        w.put(f"  change Option (Contents {m.structs[i].name}Block.parts) at x{i}")
    for i, t in enumerate(m.structs):
        if t.null:
            w.put(f"  have e{i} : ∀ z, {t.name}Cells ({t.name}Of z) = z := fun z => by simp only [{t.name}Cells, {t.name}Of, WriteGen.one_eta]; rfl")
        else:
            w.put(f"  have e{i} : {t.name}Cells ({t.name}Of x{i}) = x{i} := by simp only [{t.name}Cells, {t.name}Of, WriteGen.one_eta]; rfl")
    for j, t in enumerate(m.variables):
        if not is_var_array(t):
            w.put(f"  have ez{j} : {t.name}Cells ({t.name}Of z{j}) = z{j} := by simp only [{t.name}Cells, {t.name}Of, WriteGen.one_eta]; rfl")

    simps = ["touched", "objects", "List.map"]
    if m.structs or m.arrays or any(is_var_array(t) for t in m.variables):
        simps.append("view")
    if any(not is_var_array(t) for t in m.variables):
        simps.append("varObj_area")
    for t in m.variables:
        if is_var_array(t):
            simps.append(f"varArrayObj_area s 0 {t.size} {t.length[0]} {t.name}_ rfl Vector.length_toList")
    simps += ["stackObj", "areas", "arrayAreas"] + (["constantAreas"] if m.constants else []) + ["variableAreas", "List.append_nil", "List.nil_append"] + (["List.cons_append"] if (m.structs or m.arrays or m.constants) else [])
    if m.constants:
        simps += ["constantObj"]
    if m.structs:
        simps += ["blockObj"] + (["maybeObj"] if nulls else [])
    if m.arrays:
        simps += ["arrayObj"]
    cases = " <;> ".join(f"cases x{i}" for i in nulls)
    w.put(f"  have same : touched s (view (argsOf s) {px} {py} {pz}) =",
          f"      {w.lent} :: ({w.areas_of(px, py)}) := by",
          f"    {cases + ' <;> ' if cases else ''}simp only [{', '.join(simps)}]",
          "    all_goals rfl" if cases else "    try rfl",
          "  refine ⟨same, ?_⟩",
          "  constructor")
    for i, t in enumerate(m.structs):
        path = "given" + ".2" * i + ".1"
        if t.null:
            w.put("  · intro y h", f"    cases x{i} with", "    | none => exact nomatch h",
                  f"    | some z => cases h; rw [e{i}]; exact {path}",
                  "  · intro h", f"    cases x{i} with", f"    | none => exact {path}", "    | some z => exact nomatch h")
        else:
            w.put(f"  · show BlockGiven {t.name}Block E s ({t.name}Cells ({t.name}Of x{i}))",
                  f"    rw [e{i}]; exact {path}")
    for i, t in enumerate(m.arrays):
        w.put(f"  · exact supply{'.2' * i}.1")
    for j, t in enumerate(m.variables):
        vp = "vgiven" + ".2" * j + ".1"
        if not is_var_array(t):
            w.put(f"  · show BlockGiven ({t.name}Block s) E s ({t.name}Cells ({t.name}Of z{j}))",
                  f"    rw [ez{j}]; exact {vp}.block (by decide) (by decide)")
        else:
            w.put(f"  · exact {vp}.array rfl (by decide)")
    w.put("  · rw [same]; exact apart")
    if m.requires:
        rnums = req_numbers(m)
        rws = []
        for nm, b, r in rnums:
            if b == 64:
                rws.append(f"(argsOf_val s {r}).trans (arg_64 s {r} (by decide)).symm")
            else:
                rws.append(f"argsOf_setWidth s {r} (by decide)")
        if rws:
            w.put(f"  · simpa only [allowed, {', '.join(rws)}] using ok")
        else:
            w.put("  · exact ok")
    if m.stack:
        w.put("  · exact lent (by decide)")
    if m.constants:
        w.put("  · exact file")

    # Call.start — order matches objects: stack, structs, arrays, constants, variables
    start_ty = f"FillHere s m0 m0 {' '.join('[]' for _ in w.fills)} (memory s)" if w.fills else "Here s m0 m0 (memory s)"
    w.put("/-- At the first instruction. -/",
          f"theorem Call.start (call : Call E s m0) : {start_ty} := by",
          "  refine ⟨rfl, call.apart, ?_, ?_, OthersUnchanged.start s _⟩")
    lows = ["  · exact .inr (stack_low call.room)" if m.stack else "  · exact .inl rfl"]
    holds = ["  · trivial"]
    for t in m.structs:
        use = ".inr rfl" if t.writes else ".inl rfl"
        n = t.name
        if t.fill:
            lows.append(f"  · exact .inr call.{n}_given.low")
            holds.append(f"  · exact FillHolds.empty s {n}Block")
        elif t.null:
            lows += [f"  · show (maybeObj s {n}Block _ (m0.{n}.map {n}Cells)).area.size = 0 ∨ _",
                     f"    cases h : m0.{n} with", "    | none => exact .inl rfl", f"    | some y => exact .inr (call.{n}_given y h).low"]
            holds += [f"  · show (maybeObj s {n}Block _ (m0.{n}.map {n}Cells)).holds _",
                      f"    cases h : m0.{n} with", "    | none => trivial",
                      f"    | some y => exact BlockHolds.start (call.{n}_given y h) ({use})"]
        else:
            lows.append(f"  · exact .inr call.{n}_given.low")
            holds.append(f"  · exact BlockHolds.start call.{n}_given ({use})")
    for t in m.arrays:
        use = ".inr rfl" if t.writes else ".inl rfl"
        n = t.name
        lows.append(f"  · exact .inr call.{n}_given.low")
        if w.is_prefix(t):
            holds.append(f"  · exact PrefixHolds.empty s {n}Array m0.{n}.length")
        elif t.fill:
            holds.append(f"  · exact FillArrayHolds.empty s {n}Array m0.{n}.length")
        else:
            holds.append(f"  · exact ArrayHolds.start call.{n}_given ({use})")
    for i, _ in enumerate(m.constants):
        lows.append(f"  · exact call.file.low (List.mem_of_getElem? (i := {i}) rfl)")
        holds.append(f"  · exact call.file.holds (List.mem_of_getElem? (i := {i}) rfl)")
    for t in m.variables:
        n = t.name
        if not is_var_array(t):
            lows.append(f"  · exact varObj_low call.{n}_given")
            holds.append(f"  · exact varObj_start call.{n}_given")
        else:
            lows.append(f"  · exact varArrayObj_low call.{n}_given")
            holds.append(f"  · exact varArrayObj_start call.{n}_given")
    total_objs = 1 + len(m.structs) + len(m.arrays) + len(m.constants) + len(m.variables)
    pat = "rfl | " * total_objs + "h"
    objs_h = "fillObjects" if w.fills else "objects"
    for part in (lows, holds):
        var = "a" if part is lows else "o"
        w.put(f"  · intro {var} h",
              f"    simp only [touched, objects, List.map, List.mem_cons] at h" if var == "a" else f"    simp only [{objs_h}, List.mem_cons] at h",
              f"    rcases h with {pat}",
              *["  " + x for x in part],
              "    · exact nomatch h")


def emit_var_steps(w, t):
    """Emit load/store lemmas for one program variable `t`."""
    from tools.open_door.memory import after_store, name
    n, k = t.name, w.at[t.name]
    fimp = f" {w.fill_implicit()}" if w.fills else ""
    now_t = w.here()
    there = f"(List.mem_of_getElem? (i := {k}) rfl)"
    if t.var_scalar:
        b = t.size
        w.put("", f"/-! ### `{n}`: loads" + (" and stores" if t.writes else "") + " -/",
              f"theorem load_{n} (call : Call E s m0){fimp} (now : {now_t}) {{p : BitVec 64}} (at_ : p = {n}_.start 0) :",
              f"    SpanAt (InAreas (touched s m0)) p {b} {b} ∧ ReadOK s V p {b} m.{n} :=",
              f"  now.loadField call.{n}_given {n}_.use_readable {there}",
              f"    (at_.trans (var_at_zero s 0 {b} {n}_)) (by dsimp only [{n}Block, Variable.block]; decide) (by dsimp only [{n}Block, Variable.block]) (by decide) (fun q => q.1 0 (by decide))")
        if t.writes:
            w.put(f"theorem store_{n} (call : Call E s m0){fimp} (now : {now_t}) {{p : BitVec 64}} (at_ : p = {n}_.start 0)",
                  f"    {{d : BitVec ({b} * 8)}} {{v : BitVec {8 * b}}} (data : d = v) : SpanAt (InAreas (touched s m0)) p {b} {b} ∧ WriteNormalOK E s p {b} ∧",
                  f"      {w.here(mem=f'{{ m with {n} := v }}', v=after_store(b))} :=",
                  f"  now.storeField (y' := {n}Cells v) call.{n}_given rfl (i := {k}) rfl",
                  f"    (at_.trans (var_at_zero s 0 {b} {n}_)) data (by dsimp only [{n}Block, Variable.block]; decide) (by dsimp only [{n}Block, Variable.block]) (by decide) (by decide) (by dsimp only [{n}Block, Variable.block]; decide)",
                  f"    (fun _ => by dsimp only [{n}Block, Variable.block]; decide) (by dsimp only [{n}Block, Variable.block]; exact Updated.field trivial)")
        return

    if t.struct:
        S, al = t.struct, t.struct.align
        ds = f"dsimp only [{n}Block, Variable.block]"
        w.put("", f"/-! ### `{n}`: loads" + (" and stores" if t.writes else "") + " -/")
        for i, (f, b, o) in enumerate(S.fields):
            w.put(f"theorem load_{n}_{f} (call : Call E s m0){fimp} (now : {now_t}) {{p : BitVec 64}} (at_ : p = {n}_.start 0 + BitVec.ofNat 64 {o}) :",
                  f"    SpanAt (InAreas (touched s m0)) p {b} {b} ∧ ReadOK s V p {b} m.{n}.{name(f)} :=",
                  f"  now.loadField call.{n}_given {n}_.use_readable {there}",
                  f"    (at_.trans (var_at s 0 {al} {n}_ {o})) (by {ds}; decide) (by {ds}) (by decide) (fun q => q{'.2' * i}.1 0 (by decide))")
            if t.writes:
                miss = "trivial"
                for j in reversed(range(len(S.fields))):
                    miss = f"(Updated.field {miss})" if j == i else f"(Updated.miss (by decide) {miss})"
                to1 = w.update(t, f"{name(f)} := v")
                w.put(f"theorem store_{n}_{f} (call : Call E s m0){fimp} (now : {now_t}) {{p : BitVec 64}} (at_ : p = {n}_.start 0 + BitVec.ofNat 64 {o})",
                      f"    {{d : BitVec ({b} * 8)}} {{v : BitVec {8 * b}}} (data : d = v) : SpanAt (InAreas (touched s m0)) p {b} {b} ∧ WriteNormalOK E s p {b} ∧",
                      f"      {w.here(mem=to1, v=after_store(b))} :=",
                      f"  now.storeField (y' := {n}Cells {{ m.{n} with {name(f)} := v }}) call.{n}_given rfl (i := {k}) rfl",
                      f"    (at_.trans (var_at s 0 {al} {n}_ {o})) data (by {ds}; decide) (by {ds}) (by decide) (by decide) (by {ds}; decide)",
                      f"    (fun _ => by {ds}; decide) (by {ds}; exact {miss})")
        pairs = [(i, a, c) for i, (a, c) in enumerate(zip(S.fields, S.fields[1:])) if a[1] == c[1] and a[1] in (4, 8) and a[2] + a[1] == c[2]]
        for i, (f, b, o), (g, _, o2) in pairs:
            pair, join, split = ("Pair32.pair8", "two_words", "patch_two_w") if b == 4 else ("IsaWitness.Release.Export.SvebM1b.pair16", "WriteGen.two_longs", "patch_two_x")
            w.put("/-- `ldp`: two fields at once. -/",
                  f"theorem load_{n}_{f}_{g} (call : Call E s m0){fimp} (now : {now_t}) {{p : BitVec 64}} (at_ : p = {n}_.start 0 + BitVec.ofNat 64 {o}) :",
                  f"    SpanAt (InAreas (touched s m0)) p {2 * b} {b} ∧ ReadOK s V p {2 * b} ({pair} m.{n}.{name(f)} m.{n}.{name(g)}) := by",
                  f"  have one := load_{n}_{f} call now at_",
                  f"  have two := load_{n}_{g} call now (p := p + BitVec.ofNat 64 {b}) (by rw [at_, BitVec.add_assoc, ← BitVec.ofNat_add])",
                  f"  have view := {join} (Versions.wordView.ofReadOK one.2) (Versions.wordView.ofReadOK two.2)",
                  f"  have at' := at_.trans (var_at s 0 {al} {n}_ {o})",
                  f"  rw [at']",
                  f"  exact ⟨call.{n}_given.span (now.mem {there}) (by {ds}; decide) (by decide) (by {ds}; decide),",
                  f"    (call.{n}_given.read {n}_.use_readable).1.sub _ _ (by {ds}; decide) |>.readOK (at' ▸ view)⟩")
            if t.writes:
                to2 = w.update(t, f"{name(f)} := v1, {name(g)} := v2")
                w.put("/-- `stp`: two fields at once. -/",
                      f"theorem store_{n}_{f}_{g} (call : Call E s m0){fimp} (now : {now_t}) {{p : BitVec 64}} (at_ : p = {n}_.start 0 + BitVec.ofNat 64 {o})",
                      f"    {{d : BitVec ({2 * b} * 8)}} {{v1 v2 : BitVec {8 * b}}} (data : d = {pair} v1 v2) : SpanAt (InAreas (touched s m0)) p {2 * b} {b} ∧ WriteNormalOK E s p {2 * b} ∧",
                      f"      {w.here(mem=to2, v=after_store(2 * b))} := by",
                      f"  have one := store_{n}_{f} call now at_ (d := v1) rfl",
                      f"  have two := store_{n}_{g} call one.2.2 (p := p + BitVec.ofNat 64 {b}) (by rw [at_, BitVec.add_assoc, ← BitVec.ofNat_add]) (d := v2) rfl",
                      f"  rw [{split} V p data]",
                      f"  have at' := at_.trans (var_at s 0 {al} {n}_ {o})",
                      f"  exact ⟨at' ▸ call.{n}_given.span (now.mem {there}) (by {ds}; decide) (by decide) (by {ds}; decide),",
                      f"    at' ▸ call.{n}_given.store (by {ds}; decide) (by {ds}; decide), two.2.2⟩")
        return

    # Array variable
    z, A = t.size, f"({n}Array s)"
    w.put("", f"/-! ### `{n}`: loads" + (" and stores" if t.writes else "") + f". The question about the program is `i < m.{n}.length`. -/",
          f"theorem load_{n} (call : Call E s m0){fimp} (now : {now_t}) {{p : BitVec 64}} {{i : Nat}} (at_ : p = itemAt s {A} i) (hi : i < m.{n}.length) :",
          f"    SpanAt (InAreas (touched s m0)) p {z} {z} ∧ ReadOK s V p {z} m.{n}[i] :=",
          f"  now.loadItem (a := {A}) call.{n}_given {n}_.use_readable {there} at_ hi")
    if t.writes:
        to1 = f"{{ m with {n} := m.{n}.set i v }}"
        w.put(f"theorem store_{n} (call : Call E s m0){fimp} (now : {now_t}) {{p : BitVec 64}} {{i : Nat}} (at_ : p = itemAt s {A} i) (hi : i < m.{n}.length)",
              f"    {{d : BitVec ({z} * 8)}} {{v : BitVec {8 * z}}} (data : d = v) : SpanAt (InAreas (touched s m0)) p {z} {z} ∧ WriteNormalOK E s p {z} ∧",
              f"      {w.here(mem=to1, v=after_store(z))} :=",
              f"  now.storeItem (a := {A}) call.{n}_given rfl (k := {k}) rfl at_ hi data (by dsimp only [{n}Array, Variable.array]; decide)")
    if z in (4, 8):
        pair, join, split = ("Pair32.pair8", "two_words", "patch_two_w") if z == 4 else ("IsaWitness.Release.Export.SvebM1b.pair16", "WriteGen.two_longs", "patch_two_x")
        w.put("/-- `ldp`: two elements at once. -/",
              f"theorem load_{n}_two (call : Call E s m0){fimp} (now : {now_t}) {{p : BitVec 64}} {{i : Nat}} (at_ : p = itemAt s {A} i) (hi : i + 1 < m.{n}.length) :",
              f"    SpanAt (InAreas (touched s m0)) p {2 * z} {z} ∧ ReadOK s V p {2 * z} ({pair} m.{n}[i] m.{n}[i + 1]) := by",
              f"  have one := load_{n} call now at_ (Nat.lt_of_succ_lt hi)",
              f"  have two := load_{n} call now (i := i + 1) (p := p + BitVec.ofNat 64 {z}) (by rw [at_]; exact itemAt_add s {A} i 1) hi",
              f"  have len := {n}_length now",
              f"  have span := item_span call.{n}_given (now.mem {there}) (i := i) (k := 2) (by omega)",
              f"  have grant := (call.{n}_given.read {n}_.use_readable).1.sub _ _ (items_fit (size := {z}) (i := i) (k := 2) (n := m0.{n}.length) (by omega))",
              f"  have view := {join} (Versions.wordView.ofReadOK one.2) (Versions.wordView.ofReadOK two.2)",
              "  subst at_",
              "  exact ⟨span, grant.readOK view⟩")
        if t.writes:
            to2 = f"{{ m with {n} := (m.{n}.set i v).set (i + 1) w }}"
            w.put("/-- `stp`: two elements at once. -/",
                  f"theorem store_{n}_two (call : Call E s m0){fimp} (now : {now_t}) {{p : BitVec 64}} {{i : Nat}} (at_ : p = itemAt s {A} i) (hi : i + 1 < m.{n}.length)",
                  f"    {{d : BitVec ({2 * z} * 8)}} {{v w : BitVec {8 * z}}} (data : d = {pair} v w) : SpanAt (InAreas (touched s m0)) p {2 * z} {z} ∧ WriteNormalOK E s p {2 * z} ∧",
                  f"      {w.here(mem=to2, v=after_store(2 * z))} := by",
                  f"  have one := store_{n} call now at_ (Nat.lt_of_succ_lt hi) (d := v) rfl",
                  f"  have two := store_{n} call one.2.2 (i := i + 1) (p := p + BitVec.ofNat 64 {z}) (by rw [at_]; exact itemAt_add s {A} i 1) (by simpa using hi) (d := w) rfl",
                  f"  have len := {n}_length now",
                  f"  have span := item_span call.{n}_given (now.mem {there}) (i := i) (k := 2) (by omega)",
                  f"  have grant := (call.{n}_given.write (by dsimp only [{n}Array, Variable.array]; decide)).sub _ _ (items_fit (size := {z}) (i := i) (k := 2) (n := m0.{n}.length) (by omega))",
                  f"  rw [{split} V p data]",
                  "  subst at_",
                  "  exact ⟨span, grant.writeNormalOK, two.2.2⟩")


def emit_finish(w):
    """Emit section 5 (`Ends`, `claim`) for `WorksVars`."""
    from tools.open_door.memory import tuple_
    m = w.m
    on = {"all": w.aft, "some": f"({w.aft}.on m0)", "none": "m0"}[w.kind]
    val = f"reg {m.returns[0]} out.g {m.returns[1]} = {w.val} ∧ " if m.returns else ""
    w.put("", "/-! ## 5. The end -/",
          "/-- What a proof has to show for each call: a run to a return, with the result and the memory that the model gives. -/",
          f"def Ends (model : {w.model}) (plan : AccessPlan) (E : Env) (s : State) (m0 : Mem) : Prop :=",
          "  ∃ (i k : Nat) (u : State) (out : StateSnap), Run E k s u ∧ At E (Layout.pc code.pc listing i) u ∧ Layout.retOK listing i = true ∧ atSnap s out u ∧",
          f"    Recorded plan E (InAreas (touched s m0)) k s u ∧ out.sp = s.regs.SP_EL0 ∧ Kept 18 s out.g ∧ {val}Here s m0 {on} out.V")

    w.put(f"theorem claim {{model : {w.model}}} (h : ∀ {{plan : AccessPlan}} {{E : Env}} {{s : State}} {{m0 : Mem}}, Layout.Placed plan E code.pc listing code.width → E.Safe →",
          "    CodeDet E.code → At E (Layout.pc code.pc listing 0) s → Call E s m0 → Ends model plan E s m0) : Claim model := by",
          f"  intro plan E s l good det start _ {'file' if m.constants else '_'} _ x given ys supply zs vgiven ok _ out_ _ {'lent' if m.stack else '_'} apart",
          f"  obtain ⟨same, call⟩ := begin_ given supply vgiven ok {'file ' if m.constants else ''}{'lent ' if m.stack else ''}apart",
          f"  obtain ⟨i, k, u, out, run1, here, ret, snap, log, sp, kept, {'hval, ' if m.returns else ''}now⟩ := h l good det start call",
          "  rw [same] at log")
    anames = []
    for idx, (_, b, r) in enumerate(m.numbers):
        an = f"a{idx}"
        anames.append(an)
        if b == 64:
            w.put(f"  have {an} : argsOf s {r} = arg 64 s {r} := (argsOf_val s {r}).trans (arg_64 s {r} (by decide)).symm")
        else:
            w.put(f"  have {an} : (argsOf s {r}).setWidth {b} = arg {b} s {r} := argsOf_setWidth s {r} (by decide)")
    rw_ret = f"dsimp only [out_, value]; rw [{', '.join(anames)}]; " if anames else ""
    rw_a = f"dsimp only [out_, value, back]; rw [{', '.join(anames)}]; " if anames else ""
    w.put("  refine ofRun l good det run1 here ret snap log kept fun t end_ =>",
          "    ⟨out.g, out.V, ⟨end_.1, end_.2.1, end_.2.2.1.trans sp, trivial, end_.2.2.2.2⟩, kept, " +
          ("?_, " if m.returns else "trivial, ") +
          "(fun _ no => nomatch no), by have r := now.rest; rw [same] at r; exact r, ?_, ?_, ?_⟩")
    if m.returns:
        w.put(f"  · {rw_ret}exact (slice_reg _ {m.returns[1]} _ (by decide)).trans hval")
    # BlocksAfter
    pat_x = tuple_("x", m.structs)
    blocks = []
    for t in m.structs:
        k = w.at[t.name]
        if t.null:
            blocks.append("?_")
        elif t.writes:
            blocks.append(f"now.block (List.mem_of_getElem? (i := {k}) rfl) (by decide)")
        else:
            blocks.append(".inl rfl")
    if blocks:
        rw_b = rw_a if any(t.writes for t in m.structs) else ""
        w.put(f"  · obtain {pat_x} := x",
              f"    {rw_b}refine ⟨{', '.join(blocks)}, trivial⟩")
        for i, t in enumerate(m.structs):
            if not t.null:
                continue
            k = w.at[t.name]
            w.put(f"    cases h : ({on}).{t.name} with",
                  "    | none =>",
                  f"      have h0 : (view (argsOf s) {pat_x.replace('⟨⟩', '()')} ys zs).{t.name} = none := ({t.name}_none now).mp h",
                  f"      cases x{i} with | none => exact .inl ⟨rfl, rfl⟩ | some _ => simp [view] at h0",
                  "    | some y =>",
                  f"      have h0 := ({t.name}_there now h)",
                  f"      cases x{i} with",
                  "      | none => obtain ⟨_, h0⟩ := h0; simp [view] at h0",
                  f"      | some _ => exact .inr ⟨_, rfl, {('now.block (List.mem_of_getElem? (' + t.name + '_slot (m0 := view (argsOf s) _ ys zs) (s := s) h)) (by decide)') if t.writes else 'rfl'}⟩")
    else:
        w.put("  · trivial")
    # ArraysAfter
    arrays = []
    for t in m.arrays:
        k = w.at[t.name]
        arrays.append(
            f"⟨(now.holds _ (List.mem_of_getElem? (i := {k}) rfl)).length, (now.holds _ (List.mem_of_getElem? (i := {k}) rfl)).words⟩"
            if t.writes else "trivial"
        )
    if arrays:
        rw_ar = rw_a if any(t.writes for t in m.arrays) else ""
        w.put(f"  · {rw_ar}exact ⟨{', '.join(arrays)}, trivial⟩")
    else:
        w.put("  · trivial")
    # VariablesAfter
    vparts = []
    for t in m.variables:
        k = w.at[t.name]
        if not t.writes:
            vparts.append("trivial")
        elif not is_var_array(t):
            vparts.append(f"now.variable (List.mem_of_getElem? (i := {k}) rfl) (by decide)")
        else:
            vparts.append(f"now.variableArray (List.mem_of_getElem? (i := {k}) rfl) call.{t.name}_given.count rfl")
    rw_v = rw_a if any(t.writes for t in m.variables) else ""
    w.put(f"  · {rw_v}exact ⟨{', '.join(vparts)}, trivial⟩")


def emit_guarantee(w):
    """Emit `read_back` sanity theorem for written objects when `w.m.variables` is non-empty."""
    m = w.m
    if w.kind == "none":
        return
    written = [t for t in w.all if t.writes]
    if not written:
        return
    val_args = "".join(f" (a {r})" if b == 64 else f" ((a {r}).setWidth {b})" for _, b, r in m.numbers)
    callv = f"model (view a x ys zs){val_args}"
    rmem = f"({callv}).2" if m.returns else callv
    parts, proofs, hlens = [], [], []
    for t in written:
        rt = f"r.{t.name}"
        if not t.var and not t.struct:
            continue
        if t.var and is_var_array(t):
            cnt = t.length[0]
            hlens.append(f"(hlen_{t.name} : ({rmem}).{t.name}.length = {cnt})")
            parts.append(f"(toVector {cnt} {rt}).toList = {rt}")
            proofs.append(f"toVector_toList hlen_{t.name}")
        elif t.null:
            parts.append(f"({rt}.map {t.name}Cells).map {t.name}Of = {rt}")
            proofs.append(f"(by cases r.{t.name} <;> rfl)")
        else:
            parts.append(f"{t.name}Of ({t.name}Cells {rt}) = {rt}")
            proofs.append("rfl")
    if not parts:
        return
    hprems = (" " + " ".join(hlens)) if hlens else ""
    body = proofs[0] if len(proofs) == 1 else "⟨" + ", ".join(proofs) + "⟩"
    w.put("/-- For each struct or variable that the function writes: reading back what is written gives the model's value again. -/",
          f"theorem read_back {{model : {w.model}}} (a : Args) (x : Ins blocks) (ys : Rows arrays) (zs : Before vars){hprems} :",
          f"    let r := {rmem}",
          "    " + " ∧ ".join(parts) + " :=",
          f"  {body}")


# ---------------------------------------------------------------------------
# memory_ways.py helpers
# ---------------------------------------------------------------------------

def in_var(writer, addr):
    """Resolve constant address `addr` into one of `writer.m.variables`:
    ('var_scalar', name), ('var_struct', name, off), ('var_array', name, idx_str), or None."""
    for t in writer.m.variables:
        _, v_at, v_sz, _ = writer.var_places[t.name]
        if t.var_scalar:
            if addr == v_at:
                return "var_scalar", t.name
        elif t.struct:
            if v_at <= addr < v_at + v_sz:
                return "var_struct", t.name, addr - v_at
        else:
            if v_at <= addr < v_at + v_sz and (addr - v_at) % t.size == 0:
                return "var_array", t.name, str((addr - v_at) // t.size)
    return None


def in_var_array(writer, addr):
    """If `addr` points to element `k` of an array variable, return `(thing, k)`, else None."""
    for t in writer.m.variables:
        if not is_var_array(t):
            continue
        _, v_at, v_sz, _ = writer.var_places[t.name]
        if v_at <= addr < v_at + v_sz and (addr - v_at) % t.size == 0:
            return t, (addr - v_at) // t.size
    return None


def add_imm_for_var(way, i, word, rd, rn, low, start, values, g):
    """Handle `addImm rd, rn, #low` when `rn` holds a constant address `start` and `start + low` is not in a constant table."""
    from tools.open_door.memory_ways import position
    found = in_var_array(way.w.writer, start + low)
    if found:
        t, idx = found
        text = position(t.name, str(idx), var=True)
        if idx == 0:
            step = (f"(low_address (site image {word}) _ {rd} {rn} {low} (page := {values[rn]}) "
                    f"(place := {t.name}_.start 0) (by decide) page{word} (by decide +kernel)).trans "
                    f"({t.name}_.array_itemAt_zero s 0 {t.size} {t.length[0]})")
        else:
            step = (f"(low_address (site image {word}) _ {rd} {rn} {low} (page := {values[rn]}) "
                    f"(place := {t.name}_.start 0 + BitVec.ofNat 64 ({t.size} * {idx})) (by decide) page{word} (by decide +kernel)).trans "
                    f"(by rw [{t.name}_.array_itemAt_zero s 0 {t.size} {t.length[0]}]; exact (itemAt_add s ({t.name}Array s) 0 {idx}).trans (congrArg (itemAt s ({t.name}Array s)) (Nat.zero_add _)))")
        return [f"have page{word} : {g(i)}[{rn}] = {values[rn]} := {way.read(i, rn)}",
                f"have write{i} : {g(i + 1)} = {g(i)}.setIfInBounds {rd} {text} := congrArg (fun z => {g(i)}.setIfInBounds {rd} z)",
                f"  ({step})"], rd, text
    text = f"{start + low}#64"
    return [f"have page{word} : {g(i)}[{rn}] = {values[rn]} := {way.read(i, rn)}",
            f"have write{i} : {g(i + 1)} = {g(i)}.setIfInBounds {rd} {text} := congrArg (fun z => {g(i)}.setIfInBounds {rd} z)",
            f"  (low_address (site image {word}) _ {rd} {rn} {low} (page := {values[rn]}) (by decide) page{word} (by decide +kernel))"], rd, text


def resolve_var_load(way, word, where, thing, off, size, lanes, store):
    """Compute `(target, how, rule, fields, extra, x)` for `where[0]` in `('var_scalar', 'var_struct', 'var_array')`."""
    from tools.open_door.memory_ways import position
    if store and not thing.writes:
        raise way.gap(word, f"a store into {thing.name}, which is read-only (ro)")
    if where[0] == "var_scalar":
        if len(lanes) != 1 or size != thing.size:
            raise way.gap(word, f"{size * len(lanes)} bytes at {thing.name}, whose size is {thing.size} bytes")
        target = f"{thing.name}_.start 0"
        how = f"(congrArg (fun z => z + BitVec.ofInt 64 ({off})) base{word}).trans (by decide)"
        return target, how, thing.name, None, "", None
    if where[0] == "var_struct":
        total, fields, at = where[2], [], where[2]
        for _ in lanes:
            f = next((f for f in thing.struct.fields if f[2] == at and f[1] == size), None)
            if f is None:
                raise way.gap(word, f"bytes {at} to {at + size - 1} of {thing.name} are not one field of the struct line")
            fields.append(f[0])
            at += size
        target = f"{thing.name}_.start 0 + BitVec.ofNat 64 {total}"
        how = f"(congrArg (fun z => z + BitVec.ofInt 64 ({off})) base{word}).trans (by decide)"
        return target, how, "_".join([thing.name, *fields]), fields, "", None
    # var_array at constant index
    a, x = where[1], where[2]
    if thing.size != size:
        raise way.gap(word, f"{size} bytes at a time from {a}, whose elements have {thing.size}. That is not supported yet")
    if x == "0":
        how = (f"((congrArg (fun z => z + BitVec.ofInt 64 ({off})) base{word}).trans "
               f"(by decide : _ = {a}_.start 0)).trans ({a}_.array_itemAt_zero s 0 {thing.size} {thing.length[0]})")
    else:
        how = (f"((congrArg (fun z => z + BitVec.ofInt 64 ({off})) base{word}).trans "
               f"(by decide : _ = {a}_.start 0 + BitVec.ofNat 64 ({thing.size} * {x}))).trans "
               f"(by rw [{a}_.array_itemAt_zero s 0 {thing.size} {thing.length[0]}]; exact (itemAt_add s ({a}Array s) 0 {x}).trans (congrArg (itemAt s ({a}Array s)) (Nat.zero_add _)))")
    target = position(a, x, var=True)[1:-1]
    rule = a + ("_two" if len(lanes) == 2 else "")
    return target, how, rule, None, "", x


# ---------------------------------------------------------------------------
# Example.lean emission for functions with variables (`CertifiedVars`)
# ---------------------------------------------------------------------------

def _pack_le(raw_bytes):
    return int.from_bytes(raw_bytes, "little")


def write_example(w, fn, asked, model="model"):
    """Write `Example.lean` proving `SatisfiableVars`, `result : CertifiedVars`, and `Example.runs := result`."""
    from tools.open_door.memory import req_numbers, stop
    from tools.open_door.memory_example import SP, START, STOP, file_proof
    m = w.m
    given = dict(asked)
    # 1. Assign values to caller structs, caller arrays, numbers, and variables.
    caller_all = m.structs + m.arrays
    for t in caller_all:
        if t.of and f"{t.of[0]}.{t.of[1]}" in given:
            stop(f"--value {t.of[0]}.{t.of[1]}: this field holds the address of {t.name}; the example sets this address itself")
    values, regs, count = {}, {}, {}
    for t in m.structs:
        for k, (f, b, _) in enumerate(t.struct.fields):
            values[t.name, f] = given.pop(f"{t.name}.{f}", k + 1)
    for i, (n, b, r) in enumerate(m.numbers):
        regs[r] = given.pop(n, i + 5)
    for t in m.arrays:
        if len(t.length) == 1:
            count[t.name] = t.length[0]
        elif t.length[0] == "x":
            _, r, nm, k, b, signed = t.length
            val = asked.get(nm, 3)
            regs[r] = val
            raw = val % (1 << b)
            count[t.name] = k * (0 if signed and raw >= (1 << (b - 1)) else raw)
        else:
            k, s, f, signed = t.length
            if f"{s}.{f}" not in asked:
                values[s, f] = 3
            b = next(sz for y, sz, _ in w.thing(s).struct.fields if y == f)
            raw = values[s, f] % (1 << (8 * b))
            count[t.name] = k * (0 if signed and raw >= (1 << (8 * b - 1)) else raw)
    var_vals, var_items = {}, {}
    for idx, t in enumerate(m.variables):
        if t.var_scalar:
            var_vals[t.name] = given.pop(t.name, idx + 7) % (1 << (8 * t.size))
        elif t.struct:
            for k, (f, b, _) in enumerate(t.struct.fields):
                var_vals[t.name, f] = given.pop(f"{t.name}.{f}", k + 1) % (1 << (8 * b))
        else:
            cnt = t.length[0]
            var_items[t.name] = [(7 * i + 9) % (1 << (8 * t.size)) for i in range(cnt)]
    if given:
        stop(f"--value {sorted(given)[0]}: the memory line has no such number")

    # Lay out caller structs and arrays from START on
    at, here = {}, START
    for t in caller_all:
        here = -(-here // 16) * 16
        at[t.name] = here
        here += t.struct.size if t.struct else t.size * count[t.name]
        if t.reg is not None:
            regs[t.reg] = at[t.name]
        else:
            values[t.of] = at[t.name]
    total = here - START
    items = {n: [(7 * i + 9) % 256 for i in range(c)] for n, c in count.items()}

    N, call = m.stack, bool(m.stack)
    if total > 1 << 17:
        stop(f"the example call would have {total} bytes of data. {1 << 17} are supported: give a smaller length with --value")
    sp = START + -(-total // 16) * 16 + N if call else SP
    room = sp - START if call else total
    large_caller = call or total > 4096

    # Check constants and variables do not collide with STOP or START..START+room
    consts = m.constants
    const_list = "[" + ", ".join(f"{t.name}_" for t in consts) + "]"
    var_list = "[" + ", ".join(f"{t.name}_" for t in m.variables) + "]"
    for n, (cat, craw) in w.bytes.items():
        if cat < STOP + 4 or (room > 0 and not (cat + len(craw) <= START or START + room <= cat)):
            stop(f"--example: constant {n} at {cat:#x} overlaps the example's own addresses")
    for t in m.variables:
        _, vat, vsz, _ = w.var_places[t.name]
        if vat < STOP + 4 or (room > 0 and not (vat + vsz <= START or START + room <= vat)):
            stop(f"--example: variable {t.name} at {vat:#x} overlaps the example's own addresses")

    # Pack caller data bytes
    data = bytearray(b"\xEE" * total)
    for t in caller_all:
        o = at[t.name] - START
        if t.struct:
            for f, b, fo in t.struct.fields:
                data[o + fo:o + fo + b] = (values[t.name, f] % (1 << (8 * b))).to_bytes(b, "little")
        else:
            for i, x in enumerate(items[t.name]):
                data[o + t.size * i:o + t.size * (i + 1)] = x.to_bytes(t.size, "little")

    # Writable windows and mapped pages
    code_sites = [fn.pc + 4 * i for i in range(len(fn.words))]
    wins, win_aligned = [], set()
    if room > 0:
        wins.append(("data", START, room, large_caller))
    for t in m.variables:
        if t.writes:
            _, vat, vsz, _ = w.var_places[t.name]
            if vsz > 256:
                wb = (vat // 4096) * 4096
                ws = -(-(vat + vsz) // 4096) * 4096 - wb
                if all(i + 4 <= wb or wb + ws <= i for i in code_sites):
                    wins.append((t.name, wb, ws, True))
                    win_aligned.add(t.name)
                else:
                    wins.append((t.name, vat, vsz, False))
            else:
                wins.append((t.name, vat, vsz, False))
    writable_pages = sorted({p for _, base, sz, _ in wins for p in range(base // 4096, (base + max(sz, 1) - 1) // 4096 + 1)})
    writable_set = set(writable_pages)
    ro_extra = sorted(
        {4096 * p for cat, craw in w.bytes.values() for p in range(cat // 4096, (cat + len(craw) - 1) // 4096 + 1) if p not in writable_set}
        | {4096 * p for t in m.variables if not t.writes
           for p in range(w.var_places[t.name][1] // 4096, (w.var_places[t.name][1] + w.var_places[t.name][2] - 1) // 4096 + 1)
           if p not in writable_set}
    )
    data_anchor = START if room > 0 else w.var_places[m.variables[0].name][1]

    # Build variable initial byte definitions and `page` branches
    var_defs, var_page_branches = [], []
    for t in m.variables:
        _, vat, vsz, _ = w.var_places[t.name]
        if t.var_scalar:
            v = var_vals[t.name]
            var_defs.append(f"def {t.name}0 : BitVec {8 * t.size} := {v:#x}#{8 * t.size}")
            var_page_branches.append(f"if {vat} ≤ i ∧ i < {vat + vsz} then {t.name}0.extractLsb' (8 * (i - {vat})) 8")
        elif t.struct:
            raw = bytearray(vsz)
            for f, b, fo in t.struct.fields:
                raw[fo:fo + b] = var_vals[t.name, f].to_bytes(b, "little")
            packed = _pack_le(raw)
            var_defs.append(f"def {t.name}0 : BitVec ({vsz} * 8) := {packed:#x}#({vsz} * 8)")
            var_page_branches.append(f"if {vat} ≤ i ∧ i < {vat + vsz} then {t.name}0.extractLsb' (8 * (i - {vat})) 8")
        else:
            cnt, b = t.length[0], t.size
            elems = var_items[t.name]
            raw = bytearray(vsz)
            for i, x in enumerate(elems):
                raw[b * i:b * (i + 1)] = x.to_bytes(b, "little")
            var_defs.append(f"def {t.name}Vec : Vector (BitVec {8 * b}) {cnt} := #v[{', '.join(f'{x:#x}#{8 * b}' for x in elems)}]")
            if vsz <= 64:
                packed = _pack_le(raw)
                var_defs.append(f"def {t.name}0 : BitVec ({vsz} * 8) := {packed:#x}#({vsz} * 8)")
                var_page_branches.append(f"if {vat} ≤ i ∧ i < {vat + vsz} then {t.name}0.extractLsb' (8 * (i - {vat})) 8")
            else:
                var_page_branches.append(
                    f"if {vat} ≤ i ∧ i < {vat + vsz} then ({t.name}Vec[(i - {vat}) / {b}]?.getD 0).extractLsb' (8 * ((i - {vat}) % {b})) 8"
                )

    registers = "(Vector.replicate 31 (0 : BitVec 64))"
    for r, x in sorted(regs.items()):
        registers = f"({registers}.setIfInBounds {r} {x:#x})"
    registers += ".setIfInBounds 30 stopPC"

    code = [(fn.pc, fn.words)]
    long = long_code.applies(len(fn.words))
    programs = long_code.branch(fn.pc, len(fn.words)) if long else f"if {fn.pc} ≤ i ∧ i < {fn.pc + 4 * len(fn.words)} then wordByte [{', '.join(f'{x:#010x}' for x in fn.words)}] (i - {fn.pc})"
    programs += "".join(f" else\n  if {cat} ≤ i ∧ i < {cat + len(craw)} then {cn}_.bytes[i - {cat}]?.getD 0" for cn, (cat, craw) in w.bytes.items())
    stored = ""
    if total > 0:
        if large_caller:
            spots = [(at[t.name] + o, b, values[t.name, f] % (1 << (8 * b))) for t in caller_all if t.struct for f, b, o in t.struct.fields]
            spots += [(at[t.name] + t.size * i, t.size, x) for t in caller_all if not t.struct for i, x in enumerate(items[t.name])]
            stored = "def spots : List (Nat × Nat × Nat) := [" + ", ".join(f"({a}, {b}, {x:#x})" for a, b, x in spots) + "]\n"
            programs += f" else\n  if {START} ≤ i ∧ i < {START + total} then ((spots.find? fun p => decide (p.1 ≤ i ∧ i < p.1 + p.2.1)).elim 0 fun p => BitVec.ofNat 8 (p.2.2 >>> (8 * (i - p.1))))"
        else:
            stored = f"def stored : BitVec ({total} * 8) := {_pack_le(data):#x}#({total} * 8)\n"
            programs += f" else\n  if {START} ≤ i ∧ i < {START + total} then stored.extractLsb' (8 * (i - {START})) 8"
    for br in var_page_branches:
        programs += f" else\n  {br}"
    programs += " else 0"

    # Build combined `mapped` check: valid + all writable windows + all ro variable readPagesOK
    checks = [] if long else ["Platform.Linked.valid mapping page sites stopPC"]
    check_extracts = []
    for label, base, sz, use_pages in wins:
        checks.append(f"mapping.{'outputPagesOK' if use_pages else 'outputOK'} {base} {sz}")
    ro_vars = [t for t in m.variables if not t.writes]
    for t in ro_vars:
        _, vat, vsz, _ = w.var_places[t.name]
        checks.append(f"mapping.readPagesOK {vat} {vsz}")

    # Extract each conjunct from `mapped : (c0 && c1 && ...) = true` (left-associative `&&`)
    n_checks = len(checks)

    def proj(idx):
        expr = "mapped"
        for _ in range(n_checks - 1 - idx):
            expr = f"(Bool.and_eq_true_iff.mp {expr}).1"
        if idx > 0:
            expr = f"(Bool.and_eq_true_iff.mp {expr}).2"
        return expr

    if long:
        check_extracts.append(long_code.checked(fn.pc, len(fn.words), STOP))
    else:
        check_extracts.append(f"theorem checked : Platform.Linked.valid mapping page sites stopPC = true := {proj(0)}")
    ci = 0 if long else 1
    for label, base, sz, use_pages in wins:
        rhs = f"Platform.Linked.Mapping.output_of_pages {proj(ci)}" if use_pages else proj(ci)
        check_extracts.append(f"theorem win_{label} : mapping.outputOK {base} {sz} = true := {rhs}")
        ci += 1
    for t in ro_vars:
        _, vat, vsz, _ = w.var_places[t.name]
        check_extracts.append(f"theorem ro_{t.name} : mapping.readPagesOK {vat} {vsz} = true := {proj(ci)}")
        ci += 1

    wins_lit = "[" + ", ".join(f"({base}, {sz})" for _, base, sz, _ in wins) + "]"
    map_sites = f"(sites ++ {ro_extra})" if ro_extra else "sites"

    lent = ""
    if call:
        lent = f"""
/-- The lent stack bytes: the last {N} of the {room} that may be written. -/
theorem room_ : StackGiven {N} machine start := by
  have all : ByteBudget machine start (start.regs.SP_EL0 - BitVec.ofNat 64 {room}) {room} :=
    Platform.Linked.multiByteBudget (d := args) {fn.pc}#64 (by simp [wins]) win_data (by decide) (by decide) (by decide +kernel) rfl
  have last := all.slice {(room - N) // 16} {N} (by decide)
  rw [stackPointer] at last
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [below, stackPointer]
    exact last
  · rw [stackPointer]; decide
  · rw [stackPointer]; decide
  · rw [stackPointer]; decide"""

    out = [f"""import OpenDoor.{w.name}.Proof
import CertiFFI.Card.Entry.CallSafety.WorksWrite
import CertiFFI.Card.Entry.CallSafety.KnownCall
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
import CertiFFI.Card.Entry.CallSafety.PlatformConstants
import CertiFFI.Card.Entry.CallSafety.PlatformVars
{'import CertiFFI.Card.Entry.CallSafety.PlatformPages' + chr(10) if any(up for *_, up in wins) else ''}{'import CertiFFI.Card.Entry.CallSafety.PlatformWords' + chr(10) if long else ''}
/-! Written by tools/open_door/memory.py --example: one call that meets every condition of the claim, and the certificate `result`. -/
noncomputable section
namespace OpenDoor.{w.name}
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open CertiFFI.Card.Entry.CallSafety.Claim (memory reg arg Kept)
open CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Memory.WriteGen
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace Example
def wordByte (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8
{stored}{chr(10).join(var_defs)}{chr(10) + long_code.lists(fn.words) if long else ''}
def page (i : Nat) : BitVec 8 :=
  {programs}
def sites : List Nat := {long_code.sites(fn.pc, len(fn.words)) if long else [fn.pc + 4 * i for i in range(len(fn.words))]}
def wins : List (Nat × Nat) := {wins_lit}
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor {map_sites} {data_anchor} {writable_pages}
abbrev stopPC : BitVec 64 := {STOP:#x}#64
abbrev args : SynCore.Input := ⟨page, {registers}, {sp:#x}, false, 2#2⟩
abbrev start : State := @Platform.Linked.state args mapping {fn.pc}#64
abbrev machine : Env := Platform.Linked.multiOutputEnv page sites stopPC wins
{'theorem mapped : (' + ' && '.join(checks) + ') = true := by decide +kernel' + chr(10) if checks else ''}{chr(10).join(check_extracts)}
{f'theorem inside {{a n : Nat}} (low : {START} ≤ a) (high : a + n ≤ {START} + {room}) : mapping.rangeOK a n = true := range_part (range_of_output win_data) low high' + chr(10) if room > 0 else ''}theorem safe : machine.Safe := by
  apply Platform.Linked.multiOutputSafe checked (by decide)
  have ok : (wins.all fun w => sites.all fun i => decide (i + 4 ≤ w.1 ∨ w.1 + w.2 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
{long_code.linked(w.name, 'code') + chr(10) if long else ''}theorem placed : Claim.Loaded accessPlan machine [code] :=
  OpenDoor.{w.name}.loaded (Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc code.pc code.text) (words := listing.words)
    (count := listing.count) (ret := stopPC) {'code_linked' if long else '(by decide +kernel)'})
theorem entered : At machine (Layout.pc code.pc code.text 0) start := by
  have entry : Layout.pc code.pc code.text 0 = BitVec.ofNat 64 {fn.pc} := by decide +kernel
  rw [entry]
  exact Platform.Linked.initialAt (d := args) (m := mapping) (i := {fn.pc}) rfl checked (by decide +kernel)
theorem stopLow : machine.ret.toNat < 2^55 := by show stopPC.toNat < 2^55; decide
theorem registers : start.regs.gpr = {registers} := rfl
theorem link : start.regs.gpr[30] = machine.ret := by
  rw [show machine.ret = stopPC from rfl]
  simp only [registers]
  exact Vector.getElem_setIfInBounds_self (by decide)
theorem stackPointer : start.regs.SP_EL0 = {sp:#x}#64 := rfl{lent}{file_proof(w, fn, code, const_list) if consts else ''}
theorem bytes_ {{a n : Nat}} {{x : BitVec (n * 8)}} (ok : mapping.rangeOK a n = true) (eq : ∀ j : Fin n, page (a + j.val) = x.extractLsb' (8 * j.val) 8) :
    ReadOK start (memory start) (BitVec.ofNat 64 a) n x := Platform.Linked.readElement (d := args) mapping {fn.pc}#64 a n x rfl ok eq
theorem readable {{a n : Nat}} {{x : BitVec (n * 8)}} (h : ReadOK start (memory start) (BitVec.ofNat 64 a) n x) : Access.ReadGrant start (BitVec.ofNat 64 a) n :=
  ⟨⟨h.low, h.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, h.bytes j hj⟩⟩"""]

    for r, x in sorted(regs.items()):
        out.append(f"""theorem number{r} : arg 64 start {r} = {x:#x}#64 := by
  rw [arg_64 start {r} (by decide), registers]
  decide +kernel""")

    # Caller structs & arrays
    word_c = lambda o, b: f"{_pack_le(data[o:o + b]):#x}#({b} * 8)"
    whole_word = lambda a, sz: f"(Versions.pack (fun j => page ({a} + j)) {sz})" if large_caller else f"({word_c(a - START, sz)})"
    whole_eq = lambda a: f"(fun j => (Versions.pack_byte (fun j => page ({a} + j)) j.isLt).symm)" if large_caller else "(by decide +kernel)"
    shown = {}
    for t in caller_all:
        a, x = at[t.name], t.name
        size = t.struct.size if t.struct else t.size * len(items[x])
        if t.struct:
            if t.reg is not None:
                out.append(f"theorem {x}_there : {x}Block.base start = BitVec.ofNat 64 {a} := number{t.reg}.trans (by decide)")
            else:
                out.append(f"theorem {x}_there : {x}Block.base start = BitVec.ofNat 64 {a} := ({t.of[0]}_given.pointer {t.of[0]}_{t.of[1]}).trans (by decide)")
            held, cells = "trivial", []
            for f, b, o in t.struct.fields:
                v = f"{values[x, f] % (1 << (8 * b)):#x}#{8 * b}"
                cells.append(f"#v[{v}]")
                if not t.fill:
                    out.append(f"""theorem {x}_{f} : Versions.wordView (memory start) ({x}Block.base start + BitVec.ofNat 64 {o}) {b} {v} := by
  rw [{x}_there, ← BitVec.ofNat_add]
  exact (bytes_ (a := {a + o}) (n := {b}) (x := {v}) (inside (by decide) (by decide)) (by decide +kernel)).bytes""")
            for f, *_ in reversed(t.struct.fields):
                held = f"(Holds.field {x}_{f} {held})"
            shown[x] = f"(some {x}_is)" if t.null else f"{x}_is"
            whole = f"theorem {x}_whole : ReadOK start (memory start) (BitVec.ofNat 64 {a}) {size} {whole_word(a, size)} := bytes_ (inside (by decide) (by decide)) {whole_eq(a)}"
            write_ = f"fun _ => by rw [{x}_there]; exact Platform.Linked.multiWriteGrant (d := args) {fn.pc}#64 (by simp [wins]) win_data {x}_whole (by decide) (by decide)" if t.writes else "fun h => absurd rfl h"
            if t.fill:
                out += [whole, f"def {x}_is : Contents {x}Block.parts := ({', '.join(cells)}, ())", f"""theorem {x}_given : BlockGiven {x}Block machine start {x}_is := by
  refine ⟨?_, ?_, ?_, (fun h => by rcases h with h | h <;> cases h), {write_}⟩
  · rw [{x}_there]; decide
  · rw [{x}_there]; decide
  · rw [{x}_there]; decide"""]
            else:
                out += [whole, f"def {x}_is : Contents {x}Block.parts := ({', '.join(cells)}, ())", f"""theorem {x}_given : BlockGiven {x}Block machine start {x}_is := by
  refine ⟨?_, ?_, ?_, fun _ => ⟨?_, {held}, valid_free _ (by decide) _⟩, {write_}⟩
  · rw [{x}_there]; decide
  · rw [{x}_there]; decide
  · rw [{x}_there]; decide
  · rw [{x}_there]; exact readable {x}_whole"""]
        else:
            k = len(items[x])
            out.append(f"theorem {x}_there : {x}Array.place.address start = BitVec.ofNat 64 {a} := " +
                       (f"number{t.reg}.trans (by decide)" if t.reg is not None else f"({t.of[0]}_given.pointer {t.of[0]}_{t.of[1]}).trans (by decide)"))
            out.append(f"def {x}_is : List (BitVec ({t.size} * 8)) := [{', '.join(f'{v:#x}#{8 * t.size}' for v in items[x])}]")
            if not t.fill:
                for i, v in enumerate(items[x]):
                    out.append(f"""theorem {x}_{i} : Versions.wordView (memory start) ({x}Array.place.address start + BitVec.ofNat 64 ({t.size} * {i})) {t.size} {v:#x}#{8 * t.size} := by
  rw [{x}_there, ← BitVec.ofNat_add]
  exact (bytes_ (a := {a + t.size * i}) (n := {t.size}) (x := {v:#x}#{8 * t.size}) (inside (by decide) (by decide)) (by decide +kernel)).bytes""")
            out.append(f"theorem {x}_whole : ReadOK start (memory start) (BitVec.ofNat 64 {a}) {size} {whole_word(a, size)} := bytes_ (inside (by decide) (by decide)) {whole_eq(a)}")
            if len(t.length) == 1:
                cnt_pf = "rfl"
            elif t.length[0] == "x":
                _, r, _, f, b, signed = t.length
                if f == 1 and b == 64 and not signed:
                    cnt_pf = f"(congrArg BitVec.toNat number{r}).trans (by decide)"
                else:
                    cnt_pf = f"by simp only [Length.count, Amount.length, Amount.value]; rw [arg_low start {r} (by decide) (by decide), ← arg_64 start {r} (by decide), number{r}]; decide"
            else:
                f, s_nm, fl, signed = t.length
                if f == 1 and not signed:
                    cnt_pf = f"(congrArg BitVec.toNat ({s_nm}_given.number {s_nm}_{fl})).trans (by decide)"
                else:
                    cnt_pf = f"by simp only [Length.count, Amount.length, Amount.value]; rw [{s_nm}_there]; have h := {s_nm}_given.number {s_nm}_{fl}; rw [{s_nm}_there] at h; rw [h]; decide"
            write_ = f"fun _ => by rw [{x}_there]; exact Platform.Linked.multiWriteGrant (d := args) {fn.pc}#64 (by simp [wins]) win_data {x}_whole (by decide) (by decide)" if t.writes else "fun h => absurd rfl h"
            if t.fill:
                out.append(f"""theorem {x}_given : ArrayGiven {x}Array machine start {x}_is := by
  refine ⟨{cnt_pf}, ?_, ?_, (fun h => by rcases h with h | h <;> cases h), {write_}⟩
  · rw [{x}_there]; decide
  · rw [{x}_there]; decide""")
            else:
                words_pf = f"fun i hi => by {'rcases ' + ' | '.join(f'rfl' for _ in range(k)) + ' with h' if False else ''}fin_cases ⟨i, hi⟩" if False else \
                    f"fun i hi => by match i with " + "".join(f"| {i} => exact {x}_{i} " for i in range(k)) + f"| n + {k} => omega"
                out.append(f"""theorem {x}_given : ArrayGiven {x}Array machine start {x}_is := by
  refine ⟨{cnt_pf}, ?_, ?_, fun _ => ⟨?_, {words_pf}⟩, {write_}⟩
  · rw [{x}_there]; decide
  · rw [{x}_there]; decide
  · rw [{x}_there]; exact readable {x}_whole""")

    # Program variables
    prior_spans = [(fn.pc, fn.pc + 4 * len(fn.words))]
    prior_spans += [(cat, cat + len(craw)) for _, (cat, craw) in w.bytes.items()]
    if total > 0:
        prior_spans.append((START, START + total))
    for t in m.variables:
        x = t.name
        _, vat, vsz, wr = w.var_places[x]
        if wr and x in win_aligned:
            rng = f"(range_part (range_of_output win_{x}) (by decide) (by decide))"
        elif wr:
            rng = f"(range_of_output win_{x})"
        else:
            rng = f"(Platform.Linked.Mapping.rangeOK_of_readPagesOK ro_{x})"
        wr_pf = f"Platform.Linked.multiWriteGrant (d := args) {fn.pc}#64 (by simp [wins]) win_{x} {x}_whole (by decide) (by decide)" if wr else "absurd ‹_› (by decide)"
        if t.var_scalar:
            out.append(f"theorem {x}_whole : ReadOK start (memory start) (BitVec.ofNat 64 {vat}) {vsz} {x}0 := bytes_ {rng} (by decide +kernel)")
            out.append(f"def {x}_is : Contents {x}_.parts := (#v[{x}0], ())")
            out.append(f"""theorem {x}_given : VariableGiven 0#64 {x}_ machine start {x}_is where
  some := by decide
  low := by decide
  read := ⟨readable {x}_whole, Holds.field (by rw [show {x}_.start 0#64 + BitVec.ofNat 64 0 = BitVec.ofNat 64 {vat} by decide]; exact {x}_whole.bytes) trivial⟩
  write _ := {wr_pf}""")
        elif t.struct:
            out.append(f"theorem {x}_whole : ReadOK start (memory start) (BitVec.ofNat 64 {vat}) {vsz} {x}0 := bytes_ {rng} (by decide +kernel)")
            held, cells = "trivial", []
            for f, b, o in t.struct.fields:
                v = f"{var_vals[x, f]:#x}#{8 * b}"
                cells.append(f"#v[{v}]")
                out.append(f"""theorem {x}_{f} : Versions.wordView (memory start) ({x}_.start 0#64 + BitVec.ofNat 64 {o}) {b} {v} := by
  rw [show {x}_.start 0#64 + BitVec.ofNat 64 {o} = BitVec.ofNat 64 {vat + o} by decide]
  exact (bytes_ (a := {vat + o}) (n := {b}) (x := {v}) (range_part {rng} (by decide) (by decide)) (by decide +kernel)).bytes""")
            for f, *_ in reversed(t.struct.fields):
                held = f"(Holds.field {x}_{f} {held})"
            out.append(f"def {x}_is : Contents {x}_.parts := ({', '.join(cells)}, ())")
            out.append(f"""theorem {x}_given : VariableGiven 0#64 {x}_ machine start {x}_is where
  some := by decide
  low := by decide
  read := ⟨readable {x}_whole, {held}⟩
  write _ := {wr_pf}""")
        else:
            cnt, b = t.length[0], t.size
            if vsz <= 64:
                out.append(f"theorem {x}_whole : ReadOK start (memory start) (BitVec.ofNat 64 {vat}) {vsz} {x}0 := bytes_ {rng} (by decide +kernel)")
                out.append(f"def {x}_is : Contents {x}_.parts := ({x}Vec, ())")
                out.append(f"""theorem {x}_bytes : ∀ (a : Fin {cnt}) (b : Fin {b}),
    {x}0.extractLsb' (8 * ({b} * a.val + b.val)) 8 = ({x}Vec[a.val]'a.isLt).extractLsb' (8 * b.val) 8 := by decide +kernel
theorem {x}_elem (i : Nat) (hi : i < {cnt}) :
    Versions.wordView (memory start) ({x}_.start 0#64 + BitVec.ofNat 64 (0 + {b} * i)) {b} {x}Vec[i] := by
  intro j hj
  have h := {x}_whole.bytes ({b} * i + j) (by omega)
  have haddr : {x}_.start 0#64 + BitVec.ofNat 64 (0 + {b} * i) + BitVec.ofNat 64 j =
      BitVec.ofNat 64 {vat} + BitVec.ofNat 64 ({b} * i + j) := by
    rw [show {x}_.start 0#64 = BitVec.ofNat 64 {vat} by decide, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.zero_add]
  rw [haddr, h]
  congr 1
  exact {x}_bytes ⟨i, hi⟩ ⟨j, hj⟩""")
            else:
                out.append(f"theorem {x}_whole : ReadOK start (memory start) (BitVec.ofNat 64 {vat}) {vsz} (Versions.pack (fun j => page ({vat} + j)) {vsz}) := bytes_ {rng} (fun j => (Versions.pack_byte (fun j => page ({vat} + j)) j.isLt).symm)")
                out.append(f"def {x}_is : Contents {x}_.parts := ({x}Vec, ())")
                out.append(f"""theorem {x}_elem (i : Nat) (hi : i < {cnt}) :
    Versions.wordView (memory start) ({x}_.start 0#64 + BitVec.ofNat 64 (0 + {b} * i)) {b} {x}Vec[i] := by
  intro j hj
  have h := {x}_whole.bytes ({b} * i + j) (by omega)
  have haddr : {x}_.start 0#64 + BitVec.ofNat 64 (0 + {b} * i) + BitVec.ofNat 64 j =
      BitVec.ofNat 64 {vat} + BitVec.ofNat 64 ({b} * i + j) := by
    rw [show {x}_.start 0#64 = BitVec.ofNat 64 {vat} by decide, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.zero_add]
  rw [haddr, h, Versions.pack_byte _ (by omega)]
  have hp : page ({vat} + ({b} * i + j)) = ({x}Vec[i]'hi).extractLsb' (8 * j) 8 := by
    unfold page
    simp [{", ".join(f"show ¬ ({lo} ≤ {vat} + ({b} * i + j) ∧ {vat} + ({b} * i + j) < {hi}) by omega" for lo, hi in prior_spans)},
          show {vat} ≤ {vat} + ({b} * i + j) ∧ {vat} + ({b} * i + j) < {vat + vsz} by omega,
          Nat.add_sub_cancel_left, show ({b} * i + j) / {b} = i by omega, show ({b} * i + j) % {b} = j by omega, hi]
  exact congrArg some hp""")
            out.append(f"""theorem {x}_given : VariableGiven 0#64 {x}_ machine start {x}_is where
  some := by decide
  low := by decide
  read := ⟨readable {x}_whole, ⟨{x}_elem, trivial⟩⟩
  write _ := {wr_pf}""")
        prior_spans.append((vat, vat + vsz))

    # Tuple values & areas
    structs_v = "(" + ", ".join([shown[t.name] for t in m.structs] + ["()"]) + ")" if m.structs else "()"
    arrays_v = "(" + ", ".join([f"{t.name}_is" for t in m.arrays] + ["()"]) + ")" if m.arrays else "()"
    vars_v = "(" + ", ".join([f"{t.name}_is" for t in m.variables] + ["()"]) + ")"
    all_given = "⟨" + ", ".join([f"{t.name}_given" for t in m.structs] + ["trivial"]) + "⟩" if m.structs else "trivial"
    supply = "⟨" + ", ".join([f"{t.name}_given" for t in m.arrays] + ["trivial"]) + "⟩" if m.arrays else "trivial"
    vgiven = "⟨" + ", ".join([f"{t.name}_given" for t in m.variables] + ["trivial"]) + "⟩"
    out.append(f"def structs_ : Ins blocks := {structs_v}")
    out.append(f"def arrays_ : Rows arrays := {arrays_v}")
    out.append(f"def vars_ : Before vars := {vars_v}")

    area = [(t.writes, f"{t.name}Block.base s" if t.struct else f"{t.name}Array.place.address s",
             at[t.name], t.struct.size if t.struct else t.size * len(items[t.name]), t.name) for t in caller_all]
    if area:
        out.append(
            f"theorem areas_ {{s : State}} {' '.join(f'({n}_at_ : {b} = BitVec.ofNat 64 {a})' for _, b, a, _, n in area)} :\n"
            f"    areas s blocks structs_ ++ arrayAreas s arrays arrays_ =\n"
            f"      [{', '.join(f'⟨{str(wr).lower()}, BitVec.ofNat 64 {a}, {z}⟩' for wr, _, a, z, _ in area)}] := by\n"
            f"  show [{', '.join(f'(⟨{str(wr).lower()}, {b}, {z}⟩ : Area)' for wr, b, _, z, _ in area)}] = _\n"
            f"  rw [{', '.join(f'{n}_at_' for *_, n in area)}]"
        )

    rnums = req_numbers(m)
    if m.requires:
        r_hyps = " ".join(f"(n{r} : arg 64 s {r} = {regs[r]:#x}#64)" for _, _, r in rnums)
        r_narrow = "".join(
            f"\n  have a{r}_{b} : (argsOf s {r}).setWidth {b} = {regs[r] & ((1 << b) - 1):#x}#{b} := "
            f"(argsOf_setWidth s {r} (by decide)).trans ((arg_low s {r} (by decide) (by decide)).trans (by rw [← arg_64 s {r} (by decide), n{r}]; decide))"
            if b < 64 else
            f"\n  have a{r}_64 : argsOf s {r} = {regs[r]:#x}#64 := (argsOf_val s {r}).trans ((arg_64 s {r} (by decide)).symm.trans n{r})"
            for _, b, r in rnums
        )
        r_rws = "".join(f", a{r}_{b}" for _, b, r in rnums)
        out.append(f"""theorem allowed_ {{s : State}} {r_hyps} : allowed (argsOf s) structs_ arrays_ vars_ := by{r_narrow}
  simp only [allowed, view{r_rws}]
  decide +kernel""")
        ok_arg = f"(allowed_ {' '.join(f'number{r}' for _, _, r in rnums)})"
    else:
        ok_arg = "trivial"

    ret_spec = f".bits {m.returns[1]} 0 {m.returns[0]}" if m.returns else ".void"
    claim_ty = f"CertifiedVars false 0#64 {const_list} {var_list} code [] blocks arrays [] [] false 18 ({ret_spec}) [] [] [] allowed (fun _ _ _ _ => {N}) {N} none (value {model})"
    sat_ty = f"SatisfiableVars false 0#64 {const_list} {var_list} code [] blocks arrays [] [] allowed (fun _ _ _ _ => {N}) {N}"

    there_param = (
        f"\n    (there : areas s blocks structs_ ++ arrayAreas s arrays arrays_ =\n"
        f"      [{', '.join(f'⟨{str(wr).lower()}, BitVec.ofNat 64 {a}, {z}⟩' for wr, _, a, z, _ in area)}])"
    ) if area else ""
    given_param = " (given : All E s blocks structs_)" if m.structs else ""
    supply_param = " (supply : Supply E s arrays arrays_)" if m.arrays else ""
    file_param = f" (file : FileData s 0#64 {const_list})" if consts else ""
    room_param = f" (room : StackGiven {N} E s)" if call else ""
    ok_param = " (ok : allowed (argsOf s) structs_ arrays_ vars_)" if m.requires else ""

    if area:
        pos_pf = "rw [there]; decide"
        apart_pf = f"rw [there]; show ApartAll _ (⟨true, below s {N}, {N}⟩ :: _); rw [below, sp]; exact Platform.Linked.apart_known (by decide +kernel)"
        ord1 = "rw [there]; decide"
        ord2 = "rw [there]; decide"
    else:
        pos_pf = "dsimp [areas, arrayAreas]; decide"
        apart_pf = f"show ApartAll _ (⟨true, below s {N}, {N}⟩ :: _); rw [below, sp]; dsimp only [areas, arrayAreas, constantAreas, List.nil_append]; exact Platform.Linked.apart_known (by decide +kernel)"
        ord1 = "dsimp [areas, arrayAreas]; decide"
        ord2 = "dsimp [areas, arrayAreas]; decide"
    ord3 = "⟨" + ", ".join(["fun h => by first | decide | (revert h; decide)"] * len(m.arrays) + ["trivial"]) + "⟩" if m.arrays else "trivial"

    csound = (
        "by\n    simp only [constantsSound, List.all_cons, List.all_nil, Platform.Linked.agreeSelf, Bool.true_and, Bool.and_true]\n    decide +kernel"
        if consts else "by decide +kernel"
    )
    out_code = "by unfold OutsideCode; decide +kernel" if consts else "nofun"

    sat_args = ["placed", "safe", "(Platform.Linked.det checked)", "entered", "stopLow", "link"]
    if m.structs:
        sat_args.append(all_given)
    if m.arrays:
        sat_args.append(supply)
    sat_args.append(vgiven)
    if m.requires:
        sat_args.append(ok_arg)
    sat_args.append("stackPointer")
    if call:
        sat_args.append("room_")
    if consts:
        sat_args.append("file_")
    if area:
        # Outside of `Example`: Memory.lean has a theorem of the same name for a struct that may be NULL.
        there_ = " ".join(("Example." if t.struct and t.null else "") + f"{t.name}_there" for t in caller_all)
        sat_args.append(f"(areas_ {there_})")

    out.append(f"""end Example
open Example

theorem satisfiable_of {{plan : AccessPlan}} {{E : Env}} {{s : State}} (loaded : Claim.Loaded plan E [code]) (safe : E.Safe) (det : CodeDet E.code)
    (at0 : At E (Layout.pc code.pc code.text 0) s) (low : E.ret.toNat < 2^55) (link : s.regs.gpr[30] = E.ret){given_param}{supply_param}
    (vgiven : VariablesGiven 0#64 E s vars vars_){ok_param} (sp : s.regs.SP_EL0 = {sp:#x}#64){room_param}{file_param}{there_param} :
    {sat_ty} := by
  refine ⟨plan, E, s, structs_, arrays_, vars_, loaded, safe, det, at0, low, link, nofun, {'file' if consts else 'nofun'}, nofun, {'given' if m.structs else 'trivial'}, {'supply' if m.arrays else 'trivial'},
    vgiven, {'ok' if m.requires else 'trivial'}, by rw [sp]; decide, {'fun _ => room' if call else 'fun h => absurd rfl h'}, rfl, ?_, ?_, ?_, ⟨?_, ?_, {ord3}⟩⟩
  · {pos_pf}
  · {apart_pf}
  · {apart_pf}
  · {ord1}
  · {ord2}

theorem Example.satisfiable : {sat_ty} :=
  satisfiable_of {' '.join(sat_args)}

/-- **The certificate.** It holds what `works` says, the check of the header and of the variables, and one ordinary call. -/
theorem result : {claim_ty} where
  sound := by decide +kernel
  placed := ⟨rfl, by decide⟩
  constantsSound := {csound}
  variablesSound := by decide +kernel
  outsideCode := {out_code}
  variablesOutside := by unfold VariablesOutside; decide +kernel
  aligned := by decide +kernel
  dataAligned := by decide +kernel
  bounded := fun _ _ _ _ _ _ _ _ _ _ => ⟨Nat.le_refl {N}, rfl⟩
  told := rfl
  shiftsTold := by decide +kernel
  satisfiable := Example.satisfiable
  works := works

/-- The certificate holds the ordinary call itself (`satisfiable`), so the example is the certificate. -/
theorem Example.runs : {claim_ty} := result

end OpenDoor.{w.name}
end
#print axioms OpenDoor.{w.name}.result
#print axioms OpenDoor.{w.name}.Example.runs
""")
    return "\n".join(out)
