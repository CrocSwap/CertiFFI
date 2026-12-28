# SPDX-License-Identifier: Apache-2.0
"""Comparison provenance along a single recorded loop path."""
from . import compare_value, flag_value
from .compose import Gap
from .transfer import writes_flags


def producer(rows, path, consumer):
    """Find the reaching NZCV definition, respecting snapshot barriers."""
    for i in reversed(path.words[:path.words.index(consumer)]):
        row = rows[i]
        if writes_flags(row):
            return i
        if row.tag in ("cbz", "cbnz", "tbz", "tbnz", "jump"):
            break
    raise Gap(consumer, rows[consumer].tag, "flags", "missing reaching NZCV definition")


DATA = ("addsImm", "subsImm", "addsShift", "subsShift", "subsExtend", "andsImm", "andsShift")


def discards(row):
    """A comparison only writes NZCV."""
    return row.tag in DATA and row.fields[1 if row.tag.endswith("sImm") and row.tag != "andsImm" else -1] == 31


def operands(row):
    """Registers read by a comparison. X31 is zero except in the immediate and extended forms."""
    t, f = row.tag, row.fields
    if t in ("addsImm", "subsImm"):
        return (f[2],)
    if t == "andsImm":
        return (f[4],)
    return (f[1] if t == "subsExtend" else f[2], f[4])


def uses_sp(row):
    return row.tag in ("addsImm", "subsImm", "subsExtend") and operands(row)[-1] == 31


def select_step(row, i, prev, nxt, k, comparison, source):
    """Prove against the flags at the select and the GPRs at the comparison."""
    rm, rn, rd = row.fields[1], row.fields[3], row.fields[4]
    inc, inv = flag_value.SELECT[row.tag]
    current, flags = f"{prev}.g", f"({prev}.fl.getD 0#4)"

    def registers(gpr):
        return {r: f"{gpr}[{r}]" for r in range(31)}

    term, rule = flag_value.nzcv(k, comparison, f"{source}.g", registers(f"{source}.g"),
                                 flags=None, sp=f"{source}.sp")
    before = compare_value.producer(k, comparison, registers(f"{source}.g"))
    use = compare_value.use(i, row, registers(current), before)
    wide = str(bool(row.fields[0])).lower()
    ops = f"(Conditional.{row.tag.capitalize()}.operands ⟨{', '.join(map(str, row.fields))}⟩)"

    def read(r, gpr):
        return "0#64" if r == 31 else f"{gpr}[{r}]"
    # Keep the preceding snapshot chain opaque during select reduction.
    machine = f"IsaWitness.Release.Export.KitL1.selectU {inc} {inv} {ops} (snapRegs pc baseRegs sp fl)"
    chosen = (f"FlagValue.choose {wide} {inc} {inv} {row.fields[2]}#4 fl "
              f"{read(rn, 'baseRegs')} {read(rm, 'baseRegs')}")
    return f"""have flags{i} : {flags} = {term} := {rule}
have test{i} : condHolds {use.cond}#4 {flags} = decide ({use.prop}) :=
  (congrArg (condHolds {use.cond}#4) flags{i}).trans ({use.proof})
have eq{i} : {nxt}.g = {current}.setIfInBounds {rd} ({use.expr}) := by
  have chooseStep (baseRegs : Vector (BitVec 64) 31) (pc sp : BitVec 64) (fl : BitVec 4) :
      {machine} = {chosen} :=
    FlagValue.select_eq baseRegs pc sp {inc} {inv} {ops} fl
  have chosen : _ = {use.expr} :=
    (chooseStep {current} (site img {i}) {prev}.sp {flags}).trans ({use.rule.format(test=f"test{i}")})
  exact congrArg (fun z => {current}.setIfInBounds {rd} z) chosen"""
