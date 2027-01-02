# SPDX-License-Identifier: Apache-2.0
"""Plan the recorded paths of a decoded function, independently of its model."""
from dataclasses import dataclass
from ..encodings import decode, protection
from ..ct1 import decode_bitmasks_valid
from ..kernel_encodings import ALL_ENCODINGS
from ..emit_block import LOOSE_INDEXED, LOOSE_LOADS, LOOSE_STORES, OFFSET_LOADS, _emit_step_info
from . import loop_memory, loop_pair, loop_paths, loop_window
from .loop_skeleton import discover, Unsupported
from .transfer import memory
from .step_table import TABLE

ENCODINGS = tuple(ALL_ENCODINGS)


class Gap(ValueError):
    def __init__(self, word, tag, phase, reason, *, paths=()):
        self.word, self.tag, self.phase = word, tag, phase
        self.reason, self.paths = str(reason), tuple(paths)
        detail = ""
        if self.paths:
            def label(path):
                words = " → ".join(map(str, path.words))
                return f"{path.kind} path [{words}]"
            detail = " (" + ", ".join(map(label, self.paths)) + ")"
        super().__init__(f"word {word} {tag} [{phase}]: {reason}{detail}")

    def on_paths(self, paths):
        return Gap(self.word, self.tag, self.phase, self.reason, paths=paths)


def address_reason(tag):
    """Why a scalar or table function may not take this address."""
    if tag in ("adr", "adrp"):
        return ("the code takes the address of data in the program file. Often "
                "this is a constant table (static const). Pass the table's address as an argument and declare it with "
                "roTable. The claim then holds for any contents of the table")
    return ("the code takes the address of a place on the stack. Often this is a "
            "local array, which is not supported here")


@dataclass(frozen=True)
class Step:
    word: int
    tag: str
    reads: frozenset
    writes: frozenset
    flags_in: bool
    flags_out: bool
    access: tuple | None
    rule: str


@dataclass(frozen=True)
class Block:
    start: int
    words: tuple
    steps: tuple
    successors: tuple

    @property
    def cost(self):
        return len(self.words)


@dataclass(frozen=True)
class Program:
    rows: tuple
    skeleton: object
    blocks: tuple
    paths: tuple
    windows: dict
    writes: frozenset
    returns: tuple
    inputs: dict | None
    byte_aligned_loads: frozenset[int] = frozenset()
    open_frame: bool = False  # only tools.open_door: see loop_memory.OPEN_FRAME
    separate: bool = False  # only tools.open_door: state each step for any earlier state, see compose_render.isolate
    edges_together: bool = False  # only tools.open_door: one kernel check for the targets of all branches, see compose_render.branch_checks
    words_in_pieces: bool = False  # only tools.open_door: many words get several kernel checks, see word_checks.pieces
    short_context: bool = False  # only tools.open_door: clear the facts of earlier steps, see compose_render.forget
    keep_flags: frozenset[int] = frozenset()  # only tools.open_door: these branches keep the flags, see BranchFlags.lean
    keep_key: bool = False  # only tools.open_door: carry Pac.SameKey on every path (caller or callee signs)

    def arguments(self, path):
        """Positional names following the initial snapshot in pathN.body."""
        from .compose_render import render
        return render(self, path, scope="P", pre="t", post="out",
                      image_type="BitVec 64", base="img", names_only=True)

    def render(self, path, *, scope="P", pre="t", post="out", image_type="BitVec 64", base="img", finish=False):
        from .compose_render import render
        if path not in self.paths:
            raise ValueError("path does not belong to this program")
        return render(self, path, scope=scope, pre=pre, post=post, image_type=image_type, base=base, finish=finish)


FLAG_READERS = frozenset(tag for tag, entry in TABLE.items()
                         if entry.flags_in and entry.mode in ("scalar", "compare"))


def scalar_imports(program):
    """Additional timed rules needed by this listing."""
    extra = {"csneg", "lslv", "asrv", "rorv"}
    tags = {step.tag for block in program.blocks for step in block.steps}
    from .local_steps import LocalLoop
    imports = []
    if isinstance(program.skeleton, LocalLoop):
        imports.append("CertiFFI.Card.Entry.CallSafety.TransferOps")
    if program.keep_flags:
        imports.append("CertiFFI.Card.Walk.BranchFlags")
    if "nop" in tags:
        imports.append("CertiFFI.Card.Walk.OpStepNop")
    if tags & extra:
        imports.append("CertiFFI.Card.Walk.OpStepShiftSelect")
    if "clz" in tags:
        imports.append("CertiFFI.Card.Walk.OpStepClz")
    pairs = [step.word for block in program.blocks for step in block.steps if step.tag in loop_pair.TAGS]
    if "ldrU" in tags and any(r.tag == "ldrU" and r.fields[-1] == 31 for r in program.rows):
        imports.append("CertiFFI.Card.Walk.OpStepXzr")
    if pairs and program.open_frame and any(loop_pair.moved(program.rows[i]) for i in pairs):
        imports.append("CertiFFI.Card.Walk.OpStepPairMoved")
    if tags & {"rbit", "rev16", "andsImm", "smulh", "eonShift"}:
        imports.append("CertiFFI.Card.Walk.OpStepLogic")
    if tags & {"strPre", "ldpPre", "ldrPre", "ldrbPre", "ldrhPre", "strbPre", "strhPre", "strhPost"}:
        imports.append("CertiFFI.Card.Walk.OpStepPre")
    # OpStepSigned brings Walk/LoadAnyAddress.lean, too.
    if tags & {"ldrsbPost", "ldrshPost", "ldrswPost", *OFFSET_LOADS} or any(program.rows[i].tag in LOOSE_LOADS for i in program.byte_aligned_loads):
        imports.append("CertiFFI.Card.Walk.OpStepSigned")
    if any(program.rows[i].tag in LOOSE_INDEXED for i in program.byte_aligned_loads):
        imports.append("CertiFFI.Card.Walk.IndexedAnyAddress")
    if any(program.rows[i].tag in LOOSE_STORES for i in program.byte_aligned_loads):
        imports.append("CertiFFI.Card.Walk.StoreAnyAddress")
    return tuple(imports)


def scalar(i, row, pre):
    concrete = row.tag in FLAG_READERS
    flags = f"({pre}.fl.getD 0#4)" if concrete else pre+".fl"
    return _emit_step_info(0, i, row, pre+".g", pre+".sp", flags, concrete, pre+".V", placed=True)


def _check_scalar(row):
    """Reject unsupported operands before building a Timed step application."""
    t, f = row.tag, row.fields
    if t in ("andImm", "orrImm", "eorImm", "andsImm"):
        sf, n, _, imms, _, rd = f
        if rd == 31 and t != "andsImm":
            raise ValueError("logical immediate step requires Rd < 31")
        if not decode_bitmasks_valid(n, imms, bool(sf)):
            raise ValueError("reserved logical immediate mask")
    if t in ("bfm", "sbfm", "ubfm", "extr"):
        sf, n, r, s, _, _ = f
        # EXTR has Rm in place of immr. Its shift still fits the operand.
        if sf != n or (not sf and (s >= 32 or (t != "extr" and r >= 32))):
            raise ValueError("reserved bitfield or extract width")
    if t in ("movz", "movk", "movn") and not f[0] and f[1] >= 2:
        raise ValueError("wide move exceeds 32-bit destination")
    arithmetic = t in ("addShift", "subShift", "addsShift", "subsShift")
    if arithmetic and f[1] == 3:
        raise ValueError("reserved add/sub shift")
    if arithmetic or t in ("orr", "bic", "orn", "andShift", "eorShift", "eonShift", "andsShift", "bicsShift"):
        if not f[0] and f[3] >= 32:
            raise ValueError("shift exceeds 32-bit operand")


def _step(i, row, *, frame=False):
    mem = memory(row)
    t = row.tag
    entry = TABLE.get(t)
    if entry is None or t == "clz" and frame != loop_memory.OPEN_FRAME:       # CLZ: only for proofs by hand
        raise ValueError(f"no recorded step theorem for {t}")
    if entry.mode == "system":
        raise ValueError("system step requires DIT/SSBS envelope")
    if entry.mode == "call":
        raise ValueError("unsupported control transfer without callee contract")
    if entry.mode == "control":
        rule = {"cbnz": "stepCbnzTimed", "tbz": "stepTbzTimed", "tbnz": "stepTbnzTimed",
                "cbz": "Loop.guardStep", "condBranch": "Loop.latch",
                "jump": "Recorded.jump", "ret": "Finish.atRet"}.get(t)
        if row.flow == "branch" and len(set(row.targets)) != 2:
            raise ValueError("coincident successors need a proof covering both guard values")
        if not rule or (t == "ret" and row.fields != (30,)):
            raise ValueError("unsupported control transfer")
    elif t in SIGNING:
        rule = f"Recorded.{t}At"
    elif entry.mode == "memory" and t in loop_pair.TAGS:
        loop_pair.access(row, frame == loop_memory.OPEN_FRAME)
        rule = "loop_pair.render"
    elif entry.mode == "memory":
        if mem is None:
            raise ValueError("missing memory addressing rule")
        loop_memory.access(row, frame=frame)
        rule = "loop_memory.step"
    else:
        _check_scalar(row)
    reads = entry.reads(row, mem)
    if row.flow == "next" and not mem and t not in SIGNING:
        rule = scalar(i, row, "t")["step"]("ok", i+1).split()[0] + "Timed"
        if rule.removesuffix("Timed") not in entry.rules:
            raise ValueError(f"unexpected recorded rule {rule} for {t}")
    return Step(i, t, reads, entry.writes(row, mem),
                entry.flags_in, entry.flags_out, mem, rule)


# Steps with a premise on the signing key. Only tools/open_door/paths.py writes them; its author gives the premises.
SIGNING = ("paciasp", "autiasp")
# `linked.load_image` refuses these for every certify line: a certified function also gets the theorem about interrupted runs,
# and they have no part in it yet.
BY_HAND = frozenset({"bti", *SIGNING})


def by_hand_gap(i, row, name="the function"):
    """The message is the one of `encodings.decode`, without the internal names of a Gap."""
    gap = Gap(i, row.tag, "step", protection(row.word))
    gap.args = (f"instruction {i} of {name} is {gap.reason}",)
    return gap


def check_rows(rows, *, extra=None):
    for i, row in enumerate(rows):
        try:
            if row is not None and row.tag == "brk" and extra and extra(i, row.word) == row:
                continue
            if row is None or decode("input", i, row.word, ENCODINGS) != row:
                raise ValueError("missing or stale decoded row")
        except ValueError as exc:
            raise Gap(i, getattr(row, "tag", "?"), "decode", exc) from exc


def step_at(i, row, paths=(), *, frame=None):
    """The recorded step of one instruction, or the paths that need it."""
    try:
        return _step(i, row, frame=frame)
    except (ValueError, NotImplementedError) as exc:
        raise Gap(i, row.tag, "step", exc, paths=paths) from exc


def compose(rows, skeleton=None, *, entry=0, inputs=None, count_reg=None, value_result=None, local_read=None):
    rows = tuple(rows)
    if not 0 <= entry < len(rows):
        raise Gap(entry, "entry", "decode", "outside listing")
    check_rows(rows)
    for i, row in enumerate(rows):
        if row.tag in SIGNING:
            raise by_hand_gap(i, row)
    try:
        if local_read is not None:
            from .local_steps import local_loop
            if any(x is not None for x in (skeleton, count_reg, value_result)) or entry != 0:
                raise ValueError("local fills discover their own head and count")
            skeleton = local_loop(rows, local_read)
            paths = loop_paths.paths(rows, skeleton)
            windows = {}
        elif value_result is not None:
            from .value_bind import bind
            if skeleton is not None or count_reg is not None or entry != 0:
                raise ValueError("value loops discover their own header and bounds")
            skeleton = bind(rows, value_result)
            paths = skeleton.paths
            # A value loop supplies a load proof per path, never an affine window.
            windows = {}
        else:
            if skeleton is None:
                try:
                    paths = loop_paths.paths(rows, entry=entry)
                except Unsupported:
                    skeleton = discover(rows, entry)
            if skeleton is not None:
                if skeleton != discover(rows, entry):
                    raise ValueError("stale loop skeleton")
                paths = loop_paths.paths(rows, skeleton, entry)
            windows = loop_window.windows(rows, skeleton, count_reg=count_reg, paths=paths) if skeleton else {}
    except ValueError as exc:
        raise Gap(entry, rows[entry].tag, "control", exc) from exc
    # Only a framed function passes the entry SP as an input.
    frame = inputs is not None and 31 in inputs
    reached = sorted({i for path in paths for i in path.words})
    steps = {}
    leaders = {entry}
    if skeleton:
        leaders.add(skeleton.head)
    for i in reached:
        row = rows[i]
        steps[i] = step_at(i, row, (p for p in paths if i in p.words), frame=frame)
        if row.flow != "next":
            leaders.update(row.targets)
    blocks = []
    for start in sorted(leaders):
        end = start
        while rows[end].flow == "next" and end+1 not in leaders:
            end += 1
        words = tuple(range(start, end+1))
        blocks.append(Block(start, words, tuple(steps[i] for i in words), rows[end].targets))
    if inputs is not None:
        # All header live-ins must be defined along every entering path.
        def check(path, available):
            live = set(available)
            for i in path.words:
                missing = steps[i].reads - live
                if missing:
                    raise Gap(i, rows[i].tag, "input", f"unbound registers {sorted(missing)}",
                              paths=(path,))
                if steps[i].flags_in and "NZCV" not in live:
                    raise Gap(i, rows[i].tag, "input", "unbound NZCV flags", paths=(path,))
                # guardStep and Recorded.jump deliberately forget prior flags.
                if rows[i].tag in ("cbz", "cbnz", "tbz", "tbnz", "jump", "stpPre"):
                    live.discard("NZCV")
                elif steps[i].flags_out:
                    live.add("NZCV")
                live.update(steps[i].writes)
            return live
        initial = set(inputs) | {30}
        states = [check(path, initial) for path in paths if path.kind == "enter"]
        header = set.intersection(*states) if states else initial
        # A live-in must also survive every possible previous visit.
        for path in paths:
            if path.kind == "back":
                header = header.intersection(check(path, header))
        for path in paths:
            check(path, header if path.kind in ("back", "exit") else initial)
    return Program(rows, skeleton, tuple(blocks), paths, windows,
                   frozenset().union(*(s.writes for s in steps.values())),
                   tuple(i for i in reached if rows[i].tag == "ret"), inputs)
