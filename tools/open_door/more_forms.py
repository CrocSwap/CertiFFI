# SPDX-License-Identifier: Apache-2.0
"""More instructions for proofs by hand, for `vectors`. Each stands alone, as a vector instruction does: no way goes through it, and `paths` writes one step for it.

SINGLES work on ordinary registers: loads with acquire and stores with release, DMB, ISB, prefetches, LDPSW, signed loads that move the pointer
before, UMSUBL (SingleSteps.lean), and the read of the thread register (ThreadSteps.lean). STRUCTURES are LD1 to LD4 and ST1 to ST4 for vector registers (StructureSteps.lean). A function is described for ONE
thread. `sentences` says what an answer must add. Lean checks the encoding, the decoding and the fields again."""
from ..walk_gen.encodings import signed

RM, RN, RT = (16, 5), (5, 5), (0, 5)
Q, SIZE = (30, 1), (10, 2)
PAIR = ((15, 7), (10, 5), RN, RT)       # imm, rt2, rn, rt
# name: a correct word, the fields in the order of the library
SINGLES = {
    "ldar": (0x88DFFC00, ((30, 1), RN, RT)), "ldarb": (0x08DFFC00, (RN, RT)), "ldarh": (0x48DFFC00, (RN, RT)), "ldapr": (0xB8BFC000, ((30, 1), RN, RT)),
    "stlr": (0x889FFC00, ((30, 1), RN, RT)), "stlrb": (0x089FFC00, (RN, RT)), "stlrh": (0x489FFC00, (RN, RT)),
    "dmb": (0xD50330BF, ((8, 4),)), "isb": (0xD50330DF, ((8, 4),)),
    "prfmImm": (0xF9800000, ((10, 12), RN, RT)), "prfmReg": (0xF8A04800, (RM, (15, 1), (13, 1), (12, 1), RN, (3, 2), (0, 3))),
    "ldpswOffset": (0x69400000, PAIR), "ldpswPre": (0x69C00000, PAIR), "ldpswPost": (0x68C00000, PAIR),
    "ldrsbPre": (0x38800C00, ((22, 1), (12, 9), RN, RT)), "ldrshPre": (0x78800C00, ((22, 1), (12, 9), RN, RT)), "ldrswPre": (0xB8800C00, ((12, 9), RN, RT)),
    "umsubl": (0x9BA08000, (RM, (10, 5), RN, RT)), "mrs": (0xD53BD040, (RT,)),       # mrs xN, tpidr_el0, and no other system register
}
ORDERED = ("ldar", "ldarb", "ldarh", "ldapr", "stlr", "stlrb", "stlrh", "dmb", "isb")
PREFETCH = ("prfmImm", "prfmReg")
BARRIER = ("dmb", "isb")


def structures():
    """LD1 to LD4 and ST1 to ST4: whole registers, one element of each register, and for loads one element repeated (R), each also with a moved pointer."""
    out, lane = {}, ((14, 2), (12, 1), SIZE, RN, RT)
    for op, load in (("ld", 1), ("st", 0)):
        for n in range(1, 5):
            opcode, middle = ((2, ((14, 2), (12, 1))) if n == 1 else ({2: 8, 3: 4, 4: 0}[n], ()))
            whole = 0x0C000000 | load << 22 | opcode << 12
            one = 0x0D000000 | load << 22 | (n % 2 == 0) << 21 | (n > 2) << 13
            out[f"{op}{n}"] = whole, (Q, *middle, SIZE, RN, RT)
            out[f"{op}{n}MultiplePost"] = whole | 1 << 23, (Q, RM, *middle, SIZE, RN, RT)
            for more in ("Lane", "R")[:1 + load]:
                out[f"{op}{n}{more}"] = one, (Q, *lane)
                out[f"{op}{n}{more}Post"] = one | 1 << 23, (Q, RM, *lane)
    return out


STRUCTURES = structures()
SHAPES = {7: 1, 10: 2, 6: 3, 2: 4}      # LD1 and ST1: how many registers, by the opcode
LANES = ("byte", "half", "word", "double")


def mask(layout):
    return 0xFFFFFFFF ^ sum((1 << width) - 1 << start for start, width in layout)


def single(name, fields):
    """Whether this form exists with these fields, and the library has a step for it."""
    if name == "prfmReg":
        return fields[5] != 3                                   # RPRFM
    if name.startswith("ldpsw"):
        _, rt2, rn, rt = fields
        return rt2 != rt and (name == "ldpswOffset" or rn not in (rt, rt2, 31))
    if name.startswith("ldrs"):
        return fields[-2] not in (fields[-1], 31)
    return name != "mrs" or fields[0] != 31


def element(fields):
    """(the size of an element, its number in the register or None if it is repeated), or None for a reserved word."""
    q, scale, s, size = fields[0], *fields[-5:-2]
    index = q << 1 | s
    if scale == 0:
        return 0, index << 2 | size
    if scale == 1:
        return None if size & 1 else (1, index << 1 | size >> 1)
    if scale == 2:
        return (2, index) if size == 0 else (3, q) if (size, s) == (1, 0) else None
    return None if s else (size, None)


def structure(name, fields):
    """(size of an element, its number, None if repeated, or "all"; how many registers; how many repetitions), or None if the word is not this form."""
    n = int(name[2])
    if "Lane" in name or "R" in name[3:4]:
        found = element(fields)
        return None if found is None or (found[1] is None) != ("R" in name[3:4]) else (*found, n, 1)
    q, size = fields[0], fields[-3]
    if n == 1:
        opcode = fields[-5] << 2 | 2 | fields[-4]
        return (size, "all", 1, SHAPES[opcode]) if opcode in SHAPES else None
    return None if (q, size) == (0, 3) else (size, "all", n, 1)


def decode(word):
    """(the name, the fields, whether it uses vector registers), or None."""
    for forms, fits, vector in ((SINGLES, single, False), (STRUCTURES, structure, True)):
        for name, (base, layout) in forms.items():
            if word & mask(layout) == base & mask(layout):
                fields = tuple(word >> start & (1 << width) - 1 for start, width in layout)
                if fits(name, fields):
                    return name, fields, vector
    return None


def width(name, fields):
    """How many bytes it touches; 0 for none."""
    if name in STRUCTURES:
        size, which, registers, repeats = structure(name, fields)
        return registers * repeats * ((8 << fields[0]) if which == "all" else 1 << size)
    if name in ("ldar", "ldapr", "stlr"):
        return 8 if fields[0] else 4
    return {"ldarb": 1, "stlrb": 1, "ldarh": 2, "stlrh": 2, "ldrsbPre": 1, "ldrshPre": 2, "ldrswPre": 4}.get(name, 8 if name.startswith("ldpsw") else 0)


def align(name, fields):
    """`Claim.align` of the library."""
    return 1 if name in STRUCTURES else 4 if name.startswith("ldpsw") else max(1, width(name, fields))


def moves(name):
    return name.endswith(("Pre", "Post"))


def memory(name, fields):
    """As `vectors.memory`, for a structure without an ordinary register in the third place. A pointer that moves by a register gives None in the last place."""
    size = width(name, fields)
    if not size:
        return None
    if name in STRUCTURES:
        return fields[-2], size, (31,), 0, size if moves(name) and fields[1] == 31 else None
    if name.startswith("ldpsw"):
        by = signed(fields[0], 7) * 4
        return fields[2], 4, (fields[3], fields[1]), 0 if name == "ldpswPost" else by, by if moves(name) else None
    if name.startswith("ldrs"):
        by = signed(fields[-3], 9)
        return fields[-2], size, (fields[-1],), by, by
    return fields[-2], size, (fields[-1],), 0, None


def is_store(name):
    return name.startswith("st")


def reads(name, fields):
    """The ordinary registers that it reads. A prefetch reads those of its address."""
    if name in STRUCTURES:
        return frozenset([fields[-2], *([fields[1]] if moves(name) and fields[1] != 31 else [])])
    if name in BARRIER or name == "mrs":
        return frozenset()
    if name == "umsubl":
        return frozenset(fields[:3]) - {31}
    if name == "prfmReg":
        return frozenset([fields[4]]) | (frozenset([fields[0]]) - {31})
    return frozenset([memory(name, fields)[0] if width(name, fields) else fields[-2]]) | (frozenset([fields[-1]]) - {31} if is_store(name) else frozenset())


def writes(name, fields):
    """The ordinary registers that it writes."""
    base = frozenset([fields[-2]]) if moves(name) else frozenset()
    if name in STRUCTURES or is_store(name) or name in BARRIER or name in PREFETCH:
        return base
    return base | frozenset([fields[-1], *([fields[1]] if name.startswith("ldpsw") else [])]) - {31}


def registers(name, fields):
    """For the reader: the registers with the data. Those of LD1 to ST4 follow each other, and v0 comes after v31."""
    if name in STRUCTURES:
        _, _, n, repeats = structure(name, fields)
        return [f"v{(fields[-1] + k) % 32}" for k in range(n * repeats)]
    if name in BARRIER or name in PREFETCH:
        return []
    return ["xzr" if r == 31 else f"x{r}" for r in ((fields[3], fields[1]) if name.startswith("ldpsw") else fields[-1:])]


def tuple_of(name, fields):
    return "⟨" + ", ".join(map(str, fields)) + (", by decide" if name == "prfmReg" else "") + "⟩"


def operand(name, fields):
    if name == "mrs":
        return f".mrs ⟨1, 3, 13, 0, 2, {fields[0]}⟩"
    return f".more (.{name} {tuple_of(name, fields)})"


def imports(names):
    return {"StructureSteps" if name in STRUCTURES else "ThreadSteps" if name == "mrs" else "SingleSteps" for name in names}


HEAD = """namespace {space}{i}
{note}theorem step {{img : Image}} {{plan : AccessPlan}} {{E : Env}}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (P : BitVec 64 → Prop) {state}{given} :
    {contract} plan E P 1 (site img {i}) (site img {j})
      ({at} s {x}) ({at} s ({after})) :=
"""
SITE = "good det (l.planAt {i} (by decide)) (l.code {i} (by decide)) ⟨_, l.code {j} (by decide)⟩ (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel)"


def step(i, name, fields):
    """The theorem about one step, for the file that `paths` writes. The state before it is `x` or `t`, any state."""
    return (structure_step if name in STRUCTURES else thread_step if name == "mrs" else single_step)(i, name, fields)


def thread_step(i, _, fields):
    rt, = fields
    return f"""namespace single{i}
/-- `mrs x{rt}, tpidr_el0`. Only for the joint claim with a variable of the thread. `free`: programs may read the register, `Header.threadReadable` of the statement.
Use it with `RestThread.read`. Behind it, x{rt} holds the address in the thread register (TPIDR_EL0), and a variable of the thread stands a fixed distance after this address. -/
theorem step {{img : Image}} {{plan : AccessPlan}} {{E : Env}}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (t : StateSnap)
    (free : CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.FgtTpidrOff (IsaWitness.Std.Cycle.seeReset s).regs) :
    Claim.Joint.ThreadContract plan E (site img {i}) (site img {i + 1})
      (fun u => atSnap s t u ∧ Claim.Joint.ThreadSame s u)
      (fun v => atSnap s ⟨t.g.setIfInBounds {rt} (ArmFull.Register.TPIDR_EL0.get s.regs), t.sp, t.fl, t.V⟩ v ∧ Claim.Joint.ThreadSame s v) :=
  Claim.Joint.stepThread {rt} (Claim.Joint.threadSite {SITE.format(i=i, j=i + 1)}) (by decide) free

end single{i}
"""


def single_step(i, name, fields):
    f, n, store = tuple_of(name, fields), width(name, fields), is_store(name)
    same, given, args, note = "⟨t.g, t.sp, t.fl, t.V⟩", "", "", ""
    site = f"(SingleSteps.{'barrierSite' if name in BARRIER else 'site'} {SITE.format(i=i, j=i + 1)})"
    if name in BARRIER:
        after, use = same, f"MoreSteps.{name} {f} {site}"
        note = "/-- For the one thread of this theorem a barrier changes nothing. Nothing is said about the order that another thread sees. -/\n"
    elif name in PREFETCH:
        after, use = same, f"MoreSteps.{name} {f} {site}"
        note = "/-- A prefetch: the model reads nothing. Its address may lie anywhere. Nothing is said about caches or time. -/\n"
    elif name == "umsubl":
        after = f"⟨t.g.setIfInBounds {fields[3]} (IsaWitness.Release.Export.TwoRunClz.umsublV t.g {f}), t.sp, t.fl, t.V⟩"
        use = f"SingleSteps.umsubl {' '.join(map(str, fields))} {site}"
    else:
        base, _, lanes, offset, back = memory(name, fields)
        pre = f"baseOf t.g t.sp {base}"
        far = moves(name) or name == "ldpswOffset"                 # With an offset, which `known` below gives as a plain number.
        by = f"BitVec.ofInt 64 ({offset if back is None else back})"
        at = f"({pre} + {by})" if far and name != "ldpswPost" else f"({pre})"
        stack = f"\n    (stack : stackOK t.sp {base})" if base == 31 else ""
        held = "stack" if base == 31 else "(fun h => absurd h (by decide))"
        a = align(name, fields)
        given = ("" if store else f" (d : BitVec {n * 8 if name.startswith('ldpsw') else f'({n} * 8)'})") + stack + f"\n    (span : SpanAt P {at} {n} {a})\n    " + (
            f"(perm : WriteNormalOK E s {at} {n})" if store else f"(perm : ReadOK s t.V {at} {n} d)")
        full = name + (str(n) if name in ("ldar", "ldapr", "stlr") else ("32" if fields[0] else "64") if name in ("ldrsbPre", "ldrshPre") else "")
        rest = " ".join(map(str, fields[1:] if full != name else fields))
        if store:
            after = f"⟨t.g, t.sp, t.fl, SingleSteps.written t.V {at} {n} (SingleSteps.low t.g {fields[-1]} {n})⟩"
        elif name.startswith("ldpsw"):
            new = f"(t.g.setIfInBounds {fields[3]} ((d.extractLsb' 0 32).signExtend 64)).setIfInBounds {fields[1]} ((d.extractLsb' 32 32).signExtend 64)"
            new = f"({new}).setIfInBounds {base} ({pre} + {by})" if moves(name) else new
            after = f"⟨{new}, t.sp, t.fl, t.V⟩"
        elif name.startswith("ldrs"):
            value = "(d.signExtend 32).zeroExtend 64" if full.endswith("32") else "d.signExtend 64"
            after = f"⟨(t.g.setIfInBounds {fields[-1]} ({value})).setIfInBounds {base} {at}, t.sp, t.fl, t.V⟩"
        else:
            after = f"⟨t.g.setIfInBounds {fields[-1]} (d.zeroExtend 64), t.sp, t.fl, t.V⟩"
        known = f" (off := {by})" if far else ""
        facts = (" (by decide +kernel) (by decide +kernel)" + (" (by decide +kernel)" if name.startswith("ldpsw") and moves(name) else "") + (" (by decide)" if moves(name) else "")) if far else ""
        use = f"SingleSteps.{full} {rest}{'' if store else ' d'}{known} {site}{facts} {held} span perm"
        if name in ORDERED:
            note = "/-- For the one thread of this theorem. Nothing is said about the order that another thread sees. -/\n"
    return HEAD.format(space="single", i=i, j=i + 1, note=note, state="(t : StateSnap)", given=given, contract="RecordedContractN", at="atSnap", x="t", after=after) + f"  {use}\n\nend single{i}\n"


def structure_step(i, name, fields):
    f, n, rn, rt = tuple_of(name, fields), width(name, fields), fields[-2], fields[-1]
    size, which, count, repeats = structure(name, fields)
    post = f"(some {fields[1]})" if moves(name) else "none"
    at, lane, q = f"(Simd.address x {rn})", f".{LANES[size]}", "true" if fields[0] else "false"
    store, kit = is_store(name), "IsaWitness.Release.Export.TwoRunStructure"
    target = f"(IsaWitness.Forms.Impl.Forms.SimdStructure.target {rt})"
    stack = f"\n    (stack : stackOK x.core.sp {rn})" if rn == 31 else ""
    held = "stack" if rn == 31 else "(fun h => absurd h (by decide))"
    given = ("" if store else f" (d : BitVec ({n} * 8))") + stack + f"\n    (span : SpanAt P {at} {n} 1)\n    " + (
        f"(perm : Access.WriteGrant E s {at} {n})" if store else f"(perm : ReadOK s x.core.V {at} {n} d)")
    site = f"(MoreSteps.structureSite {SITE.format(i=i, j=i + 1)})"
    head = f"MoreSteps.{name} {f} {site}.1 {site}.2"
    moved = lambda new: f"Simd.withBase ({new}) true {rn} (Simd.afterIndex x {rn} {fields[1]} (BitVec.ofNat 64 {n}))" if moves(name) else new
    if which == "all" or count > 1:
        sz = f"⟨{q if which in ('all', None) else 'true'}, {lane}⟩"
        if which == "all":
            shape = f"⟨{repeats}, {count}, by decide, by decide⟩"
            parts, found = f"({kit}.order {sz} {shape} {target})", f"{shape} rfl"
        elif which is None:
            parts, found = f"({kit}.columns {count} {target} none)", f"{sz} rfl"
        else:
            parts, found = f"({kit}.columns {count} {target} (some {which}))", f"{lane} ⟨{which}, by decide⟩ rfl"
        after = f"Simd.storeResult x {rn} {post} {sz} {parts}" if store else f"MoreSteps.loaded x {rn} {post} {sz} {parts} d"
        use = (f"MoreSteps.{'store' if store else 'load'}Sized (post := {post}) (sz := {sz}) (ps := {parts}) (by decide +kernel)\n    "
               f"({head} {found} {held}) {'' if store else 'd '}span perm")
    elif which is None:
        sz = f"⟨{q}, {lane}⟩"
        after = moved(f"Simd.withLoad x {rt} (IsaWitness.Forms.Impl.LdstKit.repeatedLane{'N' if moves(name) else ''} {sz} d)")
        use = f"{head} {sz} rfl {held} span d perm"
    else:
        sz, found = f"⟨true, {lane}⟩", f"{lane} ⟨{which}, by decide⟩ rfl"
        after = moved(f"Simd.withLaneStore x {rn} {rt} {lane} {which}" if store else
                      f"Simd.withLoad x {rt} (IsaWitness.Forms.Impl.LdstKit.structureElemPut {sz} {which} (IsaWitness.Std.Simd.read x.v {rt}) d)")
        use = f"{head} {found} {held} span {'' if store else 'd '}perm"
    return HEAD.format(space="vector", i=i, j=i + 1, note="", state="(x : Simd.Snap)", given=given, contract="SimdRecord.Contract", at="Simd.atSnap", x="x", after=after) + f"  {use}\n\nend vector{i}\n"


# Agreed word for word, see D5130.
ORDER = ("This function has instructions that order its memory accesses for other threads. The theorem holds only if no other thread changes this memory "
         "during the call. It says nothing about the order that another thread sees.")
HINT = ("This function has a prefetch. Its address may lie outside the memory named here. The theorem counts it as no access: nothing is said about caches or time.")


def sentences(names):
    """What `check` adds for these instructions."""
    names = set(names)
    return [text for text, some in ((ORDER, ORDERED), (HINT, PREFETCH)) if names & set(some)]
