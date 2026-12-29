# SPDX-License-Identifier: Apache-2.0
"""`memory --elf` for functions in which vector registers only carry bytes, as compilers copy and clear structs.

`paths` ends a way in front of each vector instruction and begins the next one behind it. Here each vector instruction gets one theorem, `vecN`,
that goes from `FromN` to the next one. `FromN` says of each vector register that is read later what it holds: `qN`, 128 bits.
The statement is `WorksVector` in place of `Works`."""
from dataclasses import replace

from tools.open_door import paths, vectors
from tools.open_door.memory_ways import Gap, Ways, _load_fns

MOVES = ("ldrU", "strU", "ldur", "stur", "ldpV", "stpV", "movi")
SCREEN = ("VECTOR REGISTERS: the statement is `WorksVector` of the library in place of `Works`. It asks that the program may run vector instructions, and it "
          "says nothing about what v0 to v7, v16 to v31 and the upper halves of v8 to v15 hold afterwards. So it doesn't fit a function that returns "
          "double, float or a vector. `check` wants to hear that with --result.")
RULES = """/-! Values in vector registers. `Bits.pair x y` is one number: `x` its lower bits, at the lower address, `y` its upper bits.
`simp [Bits.low, Bits.high, Bits.all]` takes the pieces out again. -/
namespace Bits
def pair {n k N : Nat} (x : BitVec n) (y : BitVec k) (e : k + n = N := by decide) : BitVec N := (HAppend.hAppend y x : BitVec (k + n)).cast e
theorem low {n k N a w : Nat} (x : BitVec n) (y : BitVec k) (e : k + n = N) (h : a + w ≤ n) : (pair x y e).extractLsb' a w = x.extractLsb' a w := by
  subst e
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [pair, BitVec.getLsbD_append, hi, show a + i < n by omega]
theorem high {n k N a w : Nat} (x : BitVec n) (y : BitVec k) (e : k + n = N) (h : n ≤ a) : (pair x y e).extractLsb' a w = y.extractLsb' (a - n) w := by
  subst e
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [pair, BitVec.getLsbD_append, hi, show ¬ a + i < n by omega, show a + i - n = a - n + i by omega]
theorem all {w : Nat} (x : BitVec w) : x.extractLsb' 0 w = x := extract_all x
theorem again {N n a w : Nat} (x : BitVec N) (h : a + w ≤ n) : (x.extractLsb' 0 n).extractLsb' a w = x.extractLsb' a w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi, show a + i < n by omega]
/-- A load of fewer than 16 bytes clears the rest of the register. -/
theorem wider {n k N : Nat} (x : BitVec n) (e : k + n = N) : x.zeroExtend N = pair x 0#k e := by
  subst e
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  show (x.setWidth (k + n)).getLsbD i = (HAppend.hAppend 0#k x : BitVec (k + n)).getLsbD i
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, decide_eq_true hi, Bool.true_and]
  split
  · rfl
  · rw [BitVec.getLsbD_of_ge x i (by omega), BitVec.getLsbD_zero]
/-- Two neighbours in memory as one number. -/
theorem joined {V : Bytes} {p : BitVec 64} {n k N : Nat} (sum : n + k = N) (e : k * 8 + n * 8 = N * 8) {x : BitVec (n * 8)} {y : BitVec (k * 8)}
    (lo : Versions.wordView V p n x) (hi : Versions.wordView V (p + BitVec.ofNat 64 n) k y) : Versions.wordView V p N (pair x y e) := by
  refine wordView_join sum ?_ ?_
  · rw [low x y e (by omega), all]; exact lo
  · have : (pair x y e).extractLsb' (8 * n) (k * 8) = y := by
      rw [high x y e (by omega), show 8 * n - n * 8 = 0 by omega, all]
    rw [this]; exact hi
end Bits"""


def spoken(row):
    """The instruction as a person writes it."""
    form = {"ldrU": "ldr", "strU": "str", "ldpV": "ldp", "stpV": "stp"}.get(row.form, row.form)
    return f"{form} {', '.join(vectors.registers(row))}"


def hit(fields, offset, size, registers):
    """The fields that an access hits, for each of its registers, the lowest address first. `fields`: (name, bytes, offset). ValueError says why not."""
    out = []
    for start in range(offset, offset + size * registers, size):
        found, at = sorted((f for f in fields if f[2] < start + size and start < f[2] + f[1]), key=lambda f: f[2]), start
        for name, bytes_, begin in found:
            if begin < start or start + size < begin + bytes_:
                raise ValueError(f"one register of {size} bytes holds only a part of the field {name}")
            if at < begin:
                raise ValueError(f"the bytes {at} to {begin - 1} belong to no field")
            at = begin + bytes_
        if at < start + size:
            raise ValueError(f"the bytes {at} to {start + size - 1} belong to no field")
        out.append(found)
    return out


def unsupported(m):
    """What in a description does not go together with vector registers yet, or None."""
    return ("a function that calls others or jumps into one" if m.calls or m.assumes else
            "`constants`: the library has no statement for a table together with vector registers" if m.constants else
            "`signed`" if m.signed else "`anywhere`" if m.anywhere else "a function with a stack of its own (`stack`)" if m.stack else
            "outStruct and outArray" if any(t.fill for t in [*m.structs, *m.arrays]) else "`position`" if m.position else
            "a pointer picked from a table by an index" if m.indexed else "arguments nine and later (a struct at sp)" if any(t.incoming for t in m.structs) else None)


def refuse(rows, m, named):
    """What this file can't do, before anything is written."""
    i = min(i for i, row in enumerate(rows) if vectors.is_vector(row))
    if what := unsupported(m):
        raise Gap(i, spoken(rows[i]), "memory", f"{named} uses vector registers. Not supported together with that yet: {what}")
    for i, row in enumerate(rows):
        if vectors.is_single(row):
            raise Gap(i, spoken(row), "memory", "this instruction isn't supported here yet. `paths` writes its step for a proof by hand")
        if not vectors.is_vector(row):
            continue
        if row.form not in MOVES:
            raise Gap(i, spoken(row), "memory", "this vector instruction " + ("loads or stores by elements" if vectors.has_more(row) else "calculates") + ". Only those that carry bytes are supported: ldr, str, ldur, stur, ldp, stp and movi")
        if kept := [r for r in written(row) if 8 <= r < 16]:
            raise Gap(i, spoken(row), "memory", f"it writes v{kept[0]}. The lower half of v8 to v15 belongs to the caller. A function that uses one and puts it back is not supported yet")


def data(row):
    """The vector registers of an instruction, that of the lowest address first."""
    f = row.fields
    return (f[4], f[2]) if row.form.endswith("pV") else (f[-1],)


def written(row):
    return () if vectors.is_store(row) else data(row)


class VectorWays(Ways):
    def __init__(self, writer, program, rows, pc=None):
        self.vectors = {i: row for i, row in enumerate(rows) if vectors.is_vector(row)}
        # `paths` writes nothing for a way that has only the return.
        ends = tuple(paths.Path("straight", (i + 1,), ()) for i in self.vectors if rows[i + 1].tag == "ret")
        self.bare = frozenset(range(len(program.paths), len(program.paths) + len(ends)))
        self._live_vectors(rows, (*program.paths, *ends))
        for i in self.vectors:
            if any(p.stop == i + 1 for p in program.paths if hasattr(p, "stop")):
                raise Gap(i + 1, rows[i + 1].tag, "memory", "a branch goes to the place right behind a vector instruction. That is not supported yet")
        try:
            super().__init__(writer, replace(program, paths=(*program.paths, *ends)), pc=pc)
        except Gap as e:        # For the rest of the tool a NOP stands in the place of a vector instruction.
            raise (Gap(e.word, spoken(rows[e.word]), e.phase, e.reason) if e.word in self.vectors else e) from None

    def _live_vectors(self, rows, ways):
        """The vector registers that are read behind a cut before they are written."""
        cuts = {0, *self.vectors, *(i + 1 for i in self.vectors), *(p.words[0] for p in ways)}
        self.held = {c: {} for c in cuts}           # {register: the instruction that reads it}
        while True:
            new = {c: dict(h) for c, h in self.held.items()}
            for p in ways:
                if hasattr(p, "stop"):
                    new[p.words[0]] = self.held[p.stop] | new[p.words[0]]
            for i, row in self.vectors.items():
                new[i] = {r: j for r, j in self.held[i + 1].items() if r not in written(row)} | ({r: i for r in data(row)} if vectors.is_store(row) else {})
            if new == self.held:
                break
            self.held = new
        if self.held[0]:
            r, i = min(self.held[0].items(), key=lambda x: x[1])
            raise Gap(i, spoken(rows[i]), "memory", f"it stores v{r}, and the function has not written v{r} on every way to here. So it is an argument (double, float or a vector) "
                      "or a left-over of the caller. The statement knows no values in vector registers at the call")

    def vector_base(self, i):
        reached = vectors.memory(self.vectors[i])
        return {reached[0]} - {31} if reached else set()

    # --- what `FromN` says, and how it is handed on
    def vector_names(self, cut):
        return "".join(f" (q{r} : BitVec 128)" for r in sorted(self.held[cut]))

    def vector_args(self, cut, values):
        return [bracket(values.get(("q", r), f"q{r}")) for r in sorted(self.held[cut])]

    def vector_facts(self, cut):
        return (" → (Simd.Enabled u ∧ Simd.Frame (Simd.bank s) (Simd.bank u))" +
                "".join(f" → Simd.read (Simd.bank u) {r} = q{r}" for r in sorted(self.held[cut])))

    def vector_intro(self, cut):
        return " vec" + "".join(f" hq{r}" for r in sorted(self.held[cut]))

    def vector_pass(self, cut):
        return " log" + "".join(f" hq{r}'" for r in sorted(self.held[cut]))

    def continue_at(self, next_, state, log, rest):
        return [f"obtain ⟨i, k, {state}, o, run2, at2, ret, snap2, log2, {rest}⟩ := {next_}",
                f"exact ⟨i, _, {state}, o, run1.append run2, at2, ret, snap2, log2, {rest}⟩"]

    def vector_body(self, index, given, out, path):
        """The ordinary instructions of a way leave the vector registers alone."""
        if index in self.bare:
            lines = [f"obtain ⟨u', run1, here', snap', same'⟩ : ∃ u', SimdRecord.Log plan E (InAreas (touched s m0)) 0 u u' ∧ At E (site img {path.words[-1]}) u' ∧",
                     f"    atSnap s {out} u' ∧ u' = u := ⟨u, .ofScalar (.refl _ _)",
                     "      ⟨SysRun.refl _ _, fun _ k => ⟨[], [k], [], .nil _ _, rfl, fun _ no => nomatch no⟩⟩, here, snap, rfl⟩",
                     "have log : Simd.Enabled u' ∧ Simd.Frame (Simd.bank s) (Simd.bank u') := by rw [same']; exact vec"]
        else:
            lines = [f"obtain ⟨u', run1, here', both⟩ := SimdRecord.Contract.lift c.l keeps (fun _ l' => path{index}.body (img := img) l' c.good c.det s (InAreas (touched s m0)) t {given})",
                     "  (Simd.bank u) u here ⟨snap, rfl, vec.1⟩",
                     f"have snap' : atSnap s {out} u' := both.1",
                     "have same' : Simd.bank u' = Simd.bank u := both.2.1",
                     "have log : Simd.Enabled u' ∧ Simd.Frame (Simd.bank s) (Simd.bank u') := ⟨both.2.2, by rw [same']; exact vec.2⟩"]
        if hasattr(path, "stop"):
            lines += [f"have hq{r}' : Simd.read (Simd.bank u') {r} = q{r} := by rw [same']; exact hq{r}" for r in sorted(self.held[path.stop])]
        return "\n".join(lines)

    def vector_rules(self):
        return [RULES, *(f"/-- Nothing is left but the return. -/\nabbrev path{k}.out (_ : Image) (t : StateSnap) : StateSnap := t" for k in sorted(self.bare))]

    # --- one vector instruction
    def place(self, i):
        """The struct, the offset in it and the fields for each register."""
        row = self.vectors[i]
        base, size, _, offset, _ = vectors.memory(row)
        count = len(data(row))
        if base == 31:
            raise Gap(i, spoken(row), "memory", "a vector register in the function's own stack is not supported yet")
        kind = self.kinds[i][base]
        if kind[0] != "base":
            raise Gap(i, spoken(row), "memory", f"x{base} is not known to be the address of a struct here. A vector register for the elements of an array is not supported yet")
        t = self.writer.thing(kind[1])
        if t.null:
            raise Gap(i, spoken(row), "memory", f"`{t.name}` may be NULL (`or null`). That is not supported yet for a vector register")
        if vectors.is_store(row) and not t.writes:
            raise Gap(i, spoken(row), "memory", f"it writes into `{t.name}`, which the description gives as read-only")
        try:
            return t, kind[2], offset, size // count, hit(t.struct.fields, kind[2] + offset, size // count, count)
        except ValueError as e:
            raise Gap(i, spoken(row), "memory", f"in struct {t.struct.name} {e}. That is not supported yet") from None

    def vector(self, i):
        """The theorem `vecN`: over one vector instruction."""
        row, regs = self.vectors[i], self.reg(i)
        x, values, memory = "⟨t, Simd.bank u⟩", {r: self.text(i, r) for r in self.live[i + 1]}, "m"
        step = f"vector{i}.step (img := img) c.l c.good c.det s (InAreas (touched s m0)) {x}"
        now, core, new, proof = "now", "t", {}, []
        if row.form == "movi":
            new = {data(row)[0]: (f"0x{vectors.constant(row.fields):x}#128",) * 2 + ("BitVec.setWidth_eq _",)}
            tells = "a constant"
        else:
            t, extra, offset, each, fields = self.place(i)
            base, idx, first = vectors.memory(row)[0], self.writer.at[t.name], extra + offset
            P = f"(Simd.address {x} {base} + BitVec.ofInt 64 ({offset}))"
            P = P.replace(x, f"({x} : Simd.Snap)")
            here = f"{t.name}Block.base s + BitVec.ofNat 64"
            given = f"c.call.{t.name}_given"
            proof.append(f"have at0 : {P} = {here} {first} := (congrArg (fun z => z + BitVec.ofInt 64 ({offset})) h{base}).trans " +
                         ("rfl" if not extra and offset >= 0 else "(by rw [BitVec.add_assoc]; exact congrArg (_ + ·) (by decide))"))
            if len(fields) == 2:
                proof += [f"have at1 : {P} + BitVec.ofNat 64 {each} = {here} {first + each} := by rw [at0, BitVec.add_assoc, ← BitVec.ofNat_add]",
                          f"have span : SpanAt (InAreas (touched s m0)) {P} {2 * each} 1 := by",
                          f"  rw [at0]; exact {given}.span (now.mem (List.mem_of_getElem? (i := {idx}) rfl)) (by decide) (by decide) (by decide)"]
            order = [f[0] for f in t.struct.fields]
            ats = [P, f"{P} + BitVec.ofNat 64 {each}"]
            names = " ".join(self.name(f[0]) for part in fields for f in part)
        if row.form != "movi" and not vectors.is_store(row):
            tells = f"loads {names} of `{t.name}`"
            for j, (r, part) in enumerate(zip(data(row), fields)):
                holds = lambda f: f"q{'.2' * order.index(f[0])}.1 0 (by decide)"
                text, view, size = f"m.{t.name}.{self.name(part[0][0])}", holds(part[0]), part[0][1]
                for f in part[1:]:
                    text = together(text, f"m.{t.name}.{self.name(f[0])}", 8 * (size + f[1]))
                    view = (f"Bits.joined (n := {size}) (k := {f[1]}) (N := {size + f[1]}) rfl rfl ({view}) "
                            f"(by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact {holds(f)})")
                    size += f[1]
                proof += [f"have acc{j} : SpanAt (InAreas (touched s m0)) ({ats[j]}) {each} 1 ∧ ReadOK s t.V ({ats[j]}) {each} ({text}) :=",
                          f"  now.loadField (n := {each}) (al := 1) {given} {'(.inr rfl)' if t.writes else '(.inl rfl)'} (List.mem_of_getElem? (i := {idx}) rfl) at{j} (by decide) (by decide) (by decide)",
                          f"    (fun q => {view})"]
                new[r] = (text, text if each == 16 else together(text, f"0#{128 - 8 * each}", 128), "BitVec.setWidth_eq _" if each == 16 else "Bits.wider _ rfl")
            step += " _" * len(fields) + (" span" if len(fields) == 2 else " acc0.1") + "".join(f" acc{j}.2" for j in range(len(fields)))
        elif row.form != "movi":
            tells = f"stores {names} of `{t.name}`"
            unit, snap, sets = f".{vectors.SIZE[each]}", x, []
            for j, (r, part) in enumerate(zip(data(row), fields)):
                whole = f"q{r}" if each == 16 else f"(q{r}.extractLsb' 0 {8 * each})"
                sets += [f"{self.name(n)} := {f'q{r}' if z == 16 else f'q{r}.extractLsb{chr(39)} {8 * (o - first - j * each)} {8 * z}'}" for n, z, o in part]
                after, up = f"{{ m.{t.name} with {', '.join(sets)} }}", "trivial"
                for f in reversed(t.struct.fields):
                    up = (f"(Updated.hit (by decide) (by decide) {'(Bits.all _)' if f[1] == 16 else 'rfl' if each == 16 else '(Bits.again _ (by decide))'} {up})" if f in part else
                          f"(Updated.miss (by decide) {up})")
                memory = f"{{ m with {t.name} := {after} }}"
                proof += [f"have data{j} : Simd.storeValue ({snap} : Simd.Snap) {unit} {r} = {whole} := by",
                          f"  show (Simd.read (Simd.bank u) {r}).extractLsb' 0 ({each} * 8) = _",
                          f"  rw [hq{r}]" + ("; exact Bits.all _" if each == 16 else ""),
                          f"have put{j} := {now}.storeField (y' := {t.name}Cells {after}) (n := {each}) (al := 1) {given} rfl (i := {idx}) rfl at{j} data{j} (by decide) (by decide) (by decide) (by decide) (by decide)",
                          f"  (fun _ => by decide) {up}"]
                snap = f"(Simd.withStore {snap} {unit} {r} ({ats[j]}))"
                proof.append(f"have now{j} : Here s m0 {memory} {snap}.core.V := put{j}.2.2")
                now = f"now{j}"
            core = f"{snap}.core"
            if len(fields) == 2:
                proof += [f"have grant : Access.WriteGrant E s {P} {2 * each} := by rw [at0]; exact ({given}.write (by decide)).sub {first} {2 * each} (by decide)"]
            step += " span grant" if len(fields) == 2 else " put0.1 put0.2.1"
        bank = "(Simd.bank u)"
        for r, (d, *_) in new.items():
            bank = f"(Simd.put {bank} {r} (BitVec.zeroExtend 128 {bracket(d)}))"
        put = "vec.2" + "".join(f" |>.put {r} _ (fun l h => absurd (And.intro l h) (by decide))" for r in new)
        proof += [f"obtain ⟨u', run1, here', both⟩ := {step} u here ⟨snap, rfl, vec.1⟩",
                  f"have snap' : atSnap s {core} u' := both.1",
                  f"have bank' : Simd.bank u' = {bank} := both.2.1",
                  f"have log : Simd.Enabled u' ∧ Simd.Frame (Simd.bank s) (Simd.bank u') := ⟨both.2.2, by rw [bank']; exact {put}⟩"]
        for r in sorted(self.held[i + 1]):
            written_ = list(new)
            behind = written_[written_.index(r) + 1:] if r in new else written_         # The last one written stands outside.
            rules = ["bank'", *["Simd.read_other _ (by decide)"] * len(behind), *(["Simd.read_put"] if r in new else [])]
            values["q", r] = new[r][1] if r in new else f"q{r}"
            proof.append(f"have hq{r}' : Simd.read (Simd.bank u') {r} = {bracket(values['q', r])} := by rw [{', '.join(rules)}]; exact {new[r][2] if r in new else f'hq{r}'}")
        next_ = f"next u' {core} here' snap' sp kept {now} " + " ".join(f"h{r}" for r in self.reg(i + 1)) + self.vector_pass(i + 1)
        names = "".join(f" {{{self.var(r)} : {kind}}}" for r, kind in self.variables(i)) + "".join(f" {{q{r} : BitVec 128}}" for r in sorted(self.held[i]))
        body = "\n  ".join([f"intro u t here snap sp kept now {' '.join(f'h{r}' for r in regs)}{self.vector_intro(i)}", *"\n".join([*proof, *self.continue_at(next_, "w", "log", "rest")]).split("\n")])
        return f"""/-- Over instruction {i}, `{spoken(row)}`: {tells}. -/
theorem vec{i} (c : Ctx plan E s m0) {{r : {self.writer.answer_type}}} {{m : Mem}}{names}
    (next : {self.at(i + 1, 'r', memory, values)}) :
    {self.at(i, 'r', 'm', {r: self.text(i, r) for r in self.live[i]})} := by
  {body}
"""


def bracket(text):
    """In brackets, unless it is one word or stands in brackets already."""
    depth = 0
    for k, c in enumerate(text):
        depth += (c == "(") - (c == ")")
        if not depth and k + 1 < len(text) and not (c.isalnum() or c in "_#."):
            return f"({text})"
    return text


def together(low, high, bits):
    return f"(Bits.pair {bracket(low)} {bracket(high)} : BitVec {bits})"


def maker(elf, function, cuts):
    """As memory_ways.maker, for a function that uses vector registers itself."""
    from tools.open_door import shifted
    if shifted.movable(elf.read_bytes()):
        raise SystemExit(f"ERROR: {function} uses vector registers, and {elf} can be loaded at any address (PIE/shared). Not supported together yet")
    try:
        fn = _load_fns(elf, [function], vectors.decode)[function]
    except Gap as e:
        raise SystemExit(f"ERROR: {e}") from None
    apart = frozenset(i for i, row in enumerate(fn.rows) if vectors.is_vector(row))

    def ways(writer):
        refuse(fn.rows, writer.m, function)
        program = paths.program(fn.rows, sorted({0, *cuts, *apart, *(i + 1 for i in apart)}), apart)
        return VectorWays(writer, program, fn.rows, pc=fn.pc).emit()
    return ways
