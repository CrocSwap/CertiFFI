# SPDX-License-Identifier: Apache-2.0
"""Write the example call for a joint claim: OpenDoor/NAME/Example.lean, from a short text that says how the machine stands at the call.

What follows from this text is proved in the file: the machine, its pages, the code, the stack, the bytes that are read and written. What depends on the
claim stands there as a hole `?_`, each in a line of its own with a comment. Lean does not accept the file before you have filled all of them. Nothing
here is trusted: Lean checks every line, and `check --joint` reads the result like one that was written by hand.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
import pathlib
import re
from typing import Sequence

from tools.open_door import long_code

MAX_ADDR = 1 << 48
PAGE_SIZE = 4096
IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*$")
REG_RE = re.compile(r"^x(0|[1-9]\d*)$")
MEM_WIDTHS = {"u8": 1, "u16": 2, "u32": 4, "u64": 8}
FORM = """The text of --start, one line for each thing; numbers decimal or with 0x; `--` or `#` begins a comment:
  x0 = 0x100000000          a register, x0 to x29. Those that you don't name are 0. x30 is set by the tool
  sp = 0x2000               the stack pointer, a multiple of 16
  stack 528                 so many bytes below SP belong to the function and to what it calls: `stack` of the claim. Leave this line out if your claim lends no stack
  u8 0x100000000 = 97, 98, 0    bytes in memory; also u16, u32, u64
  write 0x100000008 8       so many bytes there may be written. A place may stand under `u64` and under `write`
  code 0x600 = d65f03c0     instruction words of another function, hexadecimal
Not for a claim with `signs`, `exits`, `handed` or `listed`, nor with an assumed function that hands out memory or takes it back,
such as `malloc` or `free`: write these examples by hand.
With `points` in a file with `.anywhere` you also change the line `moved_ok`."""


@dataclass(frozen=True)
class MemInit:
    lineno: int
    kind: str
    width: int
    addr: int
    values: tuple[int, ...]

    @property
    def size(self) -> int:
        return self.width * len(self.values)

    @property
    def packed(self) -> int:
        acc = 0
        for idx, val in enumerate(self.values):
            acc |= val << (8 * self.width * idx)
        return acc


@dataclass(frozen=True)
class WriteRange:
    lineno: int
    addr: int
    size: int


@dataclass(frozen=True)
class CodeBlock:
    lineno: int
    addr: int
    words: tuple[int, ...]

    @property
    def size(self) -> int:
        return 4 * len(self.words)


@dataclass(frozen=True)
class ParsedDescription:
    regs: dict[int, tuple[int, int]]  # reg -> (lineno, value)
    sp: tuple[int, int] | None  # (lineno, value)
    stack: tuple[int, int] | None  # (lineno, size)
    mem_inits: tuple[MemInit, ...]
    writes: tuple[WriteRange, ...]
    codes: tuple[CodeBlock, ...]


def _strip_comment(line: str) -> str:
    idx = line.find("#")
    if idx != -1:
        line = line[:idx]
    m = re.search(r"(?:^|\s)--", line)
    if m is not None:
        line = line[: m.start()]
    return line.strip()


def _parse_uint(token: str, lineno: int, what: str) -> int:
    tok = token.strip()
    if not tok:
        raise ValueError(f"line {lineno}: missing {what}.")
    if tok.startswith("-"):
        raise ValueError(f"line {lineno}: negative {what} '{tok}' is not allowed.")
    if tok.startswith(("0x", "0X")):
        digits = tok[2:]
        if not digits or not all(c in "0123456789abcdefABCDEF" for c in digits):
            raise ValueError(f"line {lineno}: invalid hexadecimal {what} '{tok}'.")
        return int(digits, 16)
    if not tok.isdigit():
        raise ValueError(f"line {lineno}: invalid {what} '{tok}'.")
    return int(tok, 10)


def _parse_code_word(token: str, lineno: int) -> int:
    tok = token.strip()
    if not tok:
        raise ValueError(f"line {lineno}: missing instruction word.")
    if tok.startswith("-"):
        raise ValueError(f"line {lineno}: negative instruction word '{tok}' is not allowed.")
    digits = tok[2:] if tok.startswith(("0x", "0X")) else tok
    if not digits or not all(c in "0123456789abcdefABCDEF" for c in digits):
        raise ValueError(f"line {lineno}: invalid hexadecimal instruction word '{tok}'.")
    val = int(digits, 16)
    if val >= (1 << 32):
        raise ValueError(f"line {lineno}: instruction word '{tok}' is too large for 32 bits.")
    return val


def _ranges_overlap(a1: int, n1: int, a2: int, n2: int) -> bool:
    return a1 < a2 + n2 and a2 < a1 + n1


def _pages_of(addr: int, size: int) -> range:
    return range(addr // PAGE_SIZE, (addr + size - 1) // PAGE_SIZE + 1)


def _parse_description(
    words: tuple[int, ...], start: int, description: str
) -> ParsedDescription:
    if not isinstance(description, str):
        raise ValueError("description must be a string.")

    regs: dict[int, tuple[int, int]] = {}
    sp: tuple[int, int] | None = None
    stack: tuple[int, int] | None = None
    mem_inits: list[MemInit] = []
    writes: list[WriteRange] = []
    codes: list[CodeBlock] = []

    for lineno, raw_line in enumerate(description.splitlines(), start=1):
        line = _strip_comment(raw_line)
        if not line:
            continue

        if "=" in line:
            lhs, rhs = line.split("=", 1)
            lhs_parts = lhs.strip().split()
            rhs = rhs.strip()
            if not lhs_parts:
                raise ValueError(f"line {lineno}: missing left-hand side before '='.")
            head = lhs_parts[0]

            if head == "sp":
                if len(lhs_parts) != 1:
                    raise ValueError(f"line {lineno}: unexpected tokens after 'sp'.")
                if sp is not None:
                    raise ValueError(f"line {lineno}: sp is set twice (already set on line {sp[0]}).")
                val = _parse_uint(rhs, lineno, "sp value")
                if val > MAX_ADDR:
                    raise ValueError(f"line {lineno}: sp value {rhs} is too large (must be at most 2^48).")
                if val % 16 != 0:
                    raise ValueError(f"line {lineno}: sp ({rhs}) is not a multiple of 16.")
                sp = (lineno, val)
                continue

            reg_match = REG_RE.match(head)
            if reg_match is not None:
                if len(lhs_parts) != 1:
                    raise ValueError(f"line {lineno}: unexpected tokens after register '{head}'.")
                reg_num = int(reg_match.group(1))
                if reg_num == 30:
                    raise ValueError(f"line {lineno}: x30 is the return address and is set automatically.")
                if reg_num >= 30:
                    raise ValueError(f"line {lineno}: unknown register '{head}'; expected x0 through x29.")
                if reg_num in regs:
                    raise ValueError(f"line {lineno}: register x{reg_num} is set twice (already set on line {regs[reg_num][0]}).")
                val = _parse_uint(rhs, lineno, f"value for x{reg_num}")
                if val >= (1 << 64):
                    raise ValueError(f"line {lineno}: number '{rhs}' is too large for 64-bit register x{reg_num}.")
                regs[reg_num] = (lineno, val)
                continue

            if head in MEM_WIDTHS:
                if len(lhs_parts) != 2:
                    raise ValueError(f"line {lineno}: expected '{head} <address> = <values>'.")
                width = MEM_WIDTHS[head]
                addr = _parse_uint(lhs_parts[1], lineno, "address")
                if not rhs:
                    raise ValueError(f"line {lineno}: missing values after '='.")
                val_tokens = rhs.split(",")
                vals: list[int] = []
                limit = 1 << (8 * width)
                for tok in val_tokens:
                    t = tok.strip()
                    if not t:
                        raise ValueError(f"line {lineno}: empty value in '{head}' list.")
                    v = _parse_uint(t, lineno, f"{head} value")
                    if v >= limit:
                        raise ValueError(f"line {lineno}: number '{t}' is too large for {head}.")
                    vals.append(v)
                size = width * len(vals)
                if addr + size > MAX_ADDR:
                    raise ValueError(f"line {lineno}: memory range at {addr:#x} is too large (exceeds 2^48).")
                mem_inits.append(MemInit(lineno, head, width, addr, tuple(vals)))
                continue

            if head == "code":
                if len(lhs_parts) != 2:
                    raise ValueError(f"line {lineno}: expected 'code <address> = <words>'.")
                addr = _parse_uint(lhs_parts[1], lineno, "code address")
                if addr % 4 != 0:
                    raise ValueError(f"line {lineno}: code address {addr:#x} is not a multiple of 4.")
                if not rhs:
                    raise ValueError(f"line {lineno}: missing instruction words after '='.")
                if "," in rhs:
                    word_tokens = rhs.split(",")
                else:
                    word_tokens = rhs.split()
                cwords: list[int] = []
                for tok in word_tokens:
                    t = tok.strip()
                    if not t:
                        raise ValueError(f"line {lineno}: empty instruction word in code list.")
                    cwords.append(_parse_code_word(t, lineno))
                if addr + 4 * len(cwords) > MAX_ADDR:
                    raise ValueError(f"line {lineno}: code range at {addr:#x} is too large (exceeds 2^48).")
                codes.append(CodeBlock(lineno, addr, tuple(cwords)))
                continue

            raise ValueError(f"line {lineno}: unrecognized assignment '{head}'.")

        parts = line.split()
        head = parts[0]

        if head == "stack":
            if len(parts) != 2:
                raise ValueError(f"line {lineno}: expected 'stack <bytes>'.")
            if stack is not None:
                raise ValueError(f"line {lineno}: stack is set twice (already set on line {stack[0]}).")
            size = _parse_uint(parts[1], lineno, "stack size")
            if size == 0:
                raise ValueError(f"line {lineno}: stack size must be greater than 0.")
            if size > MAX_ADDR:
                raise ValueError(f"line {lineno}: stack size {parts[1]} is too large (exceeds 2^48).")
            if size % 16 != 0:
                raise ValueError(f"line {lineno}: stack size {size} is not a multiple of 16.")
            stack = (lineno, size)
            continue

        if head == "write":
            if len(parts) != 3:
                raise ValueError(f"line {lineno}: expected 'write <address> <bytes>'.")
            addr = _parse_uint(parts[1], lineno, "write address")
            size = _parse_uint(parts[2], lineno, "write size")
            if size == 0:
                raise ValueError(f"line {lineno}: write range size must be greater than 0.")
            if addr + size > MAX_ADDR:
                raise ValueError(f"line {lineno}: write range at {addr:#x} is too large (exceeds 2^48).")
            writes.append(WriteRange(lineno, addr, size))
            continue

        raise ValueError(f"line {lineno}: unrecognized statement '{line}'.")

    # Validate sp/stack relationship
    stack_range: tuple[int, int, int] | None = None  # (lineno, low, size)
    if stack is not None:
        if sp is None:
            raise ValueError(f"line {stack[0]}: stack requires sp to be set.")
        sp_line, sp_val = sp
        st_line, st_size = stack
        if sp_val < st_size:
            bad_line = max(sp_line, st_line)
            raise ValueError(
                f"line {bad_line}: sp ({sp_val:#x}) is too low for stack of {st_size} bytes."
            )
        stack_range = (st_line, sp_val - st_size, st_size)

    # Validate code words (no word twice / no overlapping code)
    seen_code_words: dict[int, int | None] = {}  # addr -> lineno (None for main function)
    for i in range(len(words)):
        seen_code_words[start + 4 * i] = None
    for cb in codes:
        for i in range(len(cb.words)):
            waddr = cb.addr + 4 * i
            if waddr in seen_code_words:
                prev = seen_code_words[waddr]
                where = "the function's own code" if prev is None else f"line {prev}"
                raise ValueError(
                    f"line {cb.lineno}: code word at {waddr:#x} is defined twice (already in {where})."
                )
            seen_code_words[waddr] = cb.lineno

    # Build code page ownership map
    code_pages: dict[int, int | None] = {}  # page_num -> lineno (None for main function)
    for p in _pages_of(start, 4 * len(words)):
        code_pages[p] = None
    for cb in codes:
        for p in _pages_of(cb.addr, cb.size):
            if p not in code_pages:
                code_pages[p] = cb.lineno

    # Check that no stack, write, or memory range touches a code page
    if stack_range is not None:
        st_line, st_lo, st_size = stack_range
        for p in _pages_of(st_lo, st_size):
            if p in code_pages:
                owner = code_pages[p]
                bad_line = st_line if owner is None else max(st_line, owner)
                raise ValueError(
                    f"line {bad_line}: stack range {st_lo:#x}..{st_lo + st_size:#x} lies on the page of the code (page {p:#x})."
                )

    for mi in mem_inits:
        for p in _pages_of(mi.addr, mi.size):
            if p in code_pages:
                owner = code_pages[p]
                bad_line = mi.lineno if owner is None else max(mi.lineno, owner)
                raise ValueError(
                    f"line {bad_line}: memory range {mi.addr:#x}..{mi.addr + mi.size:#x} lies on the page of the code (page {p:#x})."
                )

    for wr in writes:
        for p in _pages_of(wr.addr, wr.size):
            if p in code_pages:
                owner = code_pages[p]
                bad_line = wr.lineno if owner is None else max(wr.lineno, owner)
                raise ValueError(
                    f"line {bad_line}: write range {wr.addr:#x}..{wr.addr + wr.size:#x} lies on the page of the code (page {p:#x})."
                )

    # Check overlaps among memory initializations (and against stack)
    for idx, mi in enumerate(mem_inits):
        if stack_range is not None:
            st_line, st_lo, st_size = stack_range
            if _ranges_overlap(mi.addr, mi.size, st_lo, st_size):
                bad_line = max(mi.lineno, st_line)
                raise ValueError(
                    f"line {bad_line}: memory range {mi.addr:#x}..{mi.addr + mi.size:#x} overlaps the stack ({st_lo:#x}..{st_lo + st_size:#x})."
                )
        for prev in mem_inits[:idx]:
            if _ranges_overlap(mi.addr, mi.size, prev.addr, prev.size):
                raise ValueError(
                    f"line {mi.lineno}: memory range {mi.addr:#x}..{mi.addr + mi.size:#x} overlaps line {prev.lineno} ({prev.addr:#x}..{prev.addr + prev.size:#x})."
                )

    # Check overlaps among write ranges (and against stack)
    for idx, wr in enumerate(writes):
        if stack_range is not None:
            st_line, st_lo, st_size = stack_range
            if _ranges_overlap(wr.addr, wr.size, st_lo, st_size):
                bad_line = max(wr.lineno, st_line)
                raise ValueError(
                    f"line {bad_line}: write range {wr.addr:#x}..{wr.addr + wr.size:#x} overlaps the stack ({st_lo:#x}..{st_lo + st_size:#x})."
                )
        for prev in writes[:idx]:
            if _ranges_overlap(wr.addr, wr.size, prev.addr, prev.size):
                raise ValueError(
                    f"line {wr.lineno}: write range {wr.addr:#x}..{wr.addr + wr.size:#x} overlaps line {prev.lineno} ({prev.addr:#x}..{prev.addr + prev.size:#x})."
                )

    return ParsedDescription(
        regs=regs,
        sp=sp,
        stack=stack,
        mem_inits=tuple(mem_inits),
        writes=tuple(writes),
        codes=tuple(codes),
    )


def _group_contiguous_pages(pages: list[int]) -> list[tuple[int, int]]:
    if not pages:
        return []
    ordered = sorted(set(pages))
    runs: list[tuple[int, int]] = []
    run_start = ordered[0]
    run_len = 1
    for p in ordered[1:]:
        if p == run_start + run_len:
            run_len += 1
        else:
            runs.append((run_start, run_len))
            run_start = p
            run_len = 1
    runs.append((run_start, run_len))
    return runs


def _find_run_index(runs: list[tuple[int, int]], addr: int, size: int) -> int:
    first_page = addr // PAGE_SIZE
    last_page = (addr + size - 1) // PAGE_SIZE
    for idx, (rstart, rlen) in enumerate(runs):
        if rstart <= first_page and last_page < rstart + rlen:
            return idx
    raise AssertionError("writable range not covered by any page run")


def _or_inject(idx: int, total: int, term: str) -> str:
    if total == 1:
        return term
    if idx == total - 1:
        return "Or.inr (" * (total - 1) + term + ")" * (total - 1)
    if idx == 0:
        return f"Or.inl ({term})"
    return "Or.inr (" * idx + f"Or.inl ({term})" + ")" * idx


def _choose_stop_pc(used_pages: set[int]) -> int:
    cand = 0x5000
    while (cand // PAGE_SIZE) in used_pages:
        cand += PAGE_SIZE
    return cand


def write(name: str, words: Sequence[int], start: int, description: str) -> str:
    """Return the Lean 4 text of Example.lean for function `name`."""
    if not isinstance(name, str) or not IDENT_RE.match(name):
        raise ValueError(f"invalid function name '{name}'.")
    if isinstance(start, bool) or not isinstance(start, int):
        raise ValueError("start address must be an integer.")
    if start < 0 or start % 4 != 0:
        raise ValueError(f"start address {start} must be a non-negative multiple of 4.")
    word_list: list[int] = []
    for idx, w in enumerate(words):
        if isinstance(w, bool) or not isinstance(w, int):
            raise ValueError(f"instruction word {idx} must be an integer.")
        if w < 0 or w >= (1 << 32):
            raise ValueError(f"instruction word {idx} ({w}) is out of 32-bit range.")
        word_list.append(w)
    if not word_list:
        raise ValueError("words must contain at least one instruction.")
    if start + 4 * len(word_list) > MAX_ADDR:
        raise ValueError(f"function code at {start:#x} exceeds 2^48.")
    word_tuple = tuple(word_list)

    parsed = _parse_description(word_tuple, start, description)

    sp_val = parsed.sp[1] if parsed.sp is not None else 0
    stack_size = parsed.stack[1] if parsed.stack is not None else 0
    stack_lo = sp_val - stack_size if stack_size > 0 else 0

    # Collect pages
    code_pages: set[int] = set(_pages_of(start, 4 * len(word_tuple)))
    for cb in parsed.codes:
        code_pages.update(_pages_of(cb.addr, cb.size))

    rw_pages_set: set[int] = set()
    if stack_size > 0:
        rw_pages_set.update(_pages_of(stack_lo, stack_size))
    for wr in parsed.writes:
        rw_pages_set.update(_pages_of(wr.addr, wr.size))

    ro_pages_set: set[int] = set()
    for mi in parsed.mem_inits:
        ro_pages_set.update(_pages_of(mi.addr, mi.size))
    ro_only_pages = sorted(ro_pages_set - rw_pages_set)

    if ro_only_pages:
        data_page_addr = ro_only_pages[0] * PAGE_SIZE
        writable_page_list = sorted(rw_pages_set | set(ro_only_pages[1:]))
    else:
        data_page_addr = start
        writable_page_list = sorted(rw_pages_set)

    all_used_pages = code_pages | rw_pages_set | ro_pages_set
    stop_pc = _choose_stop_pc(all_used_pages)

    # Writable ranges: stack first (if present), then write lines in order
    writable_ranges: list[tuple[str, int, int]] = []
    if stack_size > 0:
        writable_ranges.append(("stack", stack_lo, stack_size))
    for idx, wr in enumerate(parsed.writes):
        writable_ranges.append((f"write_{idx}", wr.addr, wr.size))

    rw_runs = _group_contiguous_pages(sorted(rw_pages_set))

    told = "\n".join("  " + line.rstrip() for line in description.strip().splitlines())
    if "-/" in told or "/-" in told:
        raise ValueError("the text must not contain /- or -/")

    # Build Lean expressions
    words_lit = ", ".join(f"{w:#010x}" for w in word_tuple)

    long = long_code.applies(len(word_tuple), parsed.codes)
    words_def = long_code.lists(word_tuple) if long else f"def words_ : List (BitVec 32) :=\n  [{words_lit}]"
    page_branches: list[str] = [
        f"  {long_code.branch(start, len(word_tuple))} else" if long else f"  if {start:#x} ≤ i ∧ i < {start + 4 * len(word_tuple):#x} then wordByte words_ (i - {start:#x}) else"
    ]
    for cb in parsed.codes:
        cwords_lit = ", ".join(f"{w:#010x}" for w in cb.words)
        page_branches.append(
            f"  if {cb.addr:#x} ≤ i ∧ i < {cb.addr + cb.size:#x} then wordByte [{cwords_lit}] (i - {cb.addr:#x}) else"
        )
    for mi in parsed.mem_inits:
        page_branches.append(
            f"  if {mi.addr:#x} ≤ i ∧ i < {mi.addr + mi.size:#x} then BitVec.ofNat 8 ({mi.packed:#x} >>> (8 * (i - {mi.addr:#x}))) else"
        )
    page_branches.append("  0#8")
    page_body = "\n".join(page_branches)

    site_parts: list[str] = [f"(List.range {len(word_tuple)}).map ({start:#x} + 4 * ·)"]
    for cb in parsed.codes:
        if len(cb.words) == 1:
            site_parts.append(f"[{cb.addr:#x}]")
        else:
            site_parts.append(f"(List.range {len(cb.words)}).map ({cb.addr:#x} + 4 * ·)")
    sites_expr = long_code.sites(start, len(word_tuple)) if long else " ++ ".join(site_parts)

    writable_pages_lit = ", ".join(f"{p:#x}" if p >= 16 else str(p) for p in writable_page_list)

    reg_expr = "(Vector.replicate 31 (0 : BitVec 64))"
    for r in sorted(parsed.regs):
        _, val = parsed.regs[r]
        reg_expr = f"({reg_expr}.setIfInBounds {r} {val:#x})"
    reg_expr = f"({reg_expr}.setIfInBounds 30 stopPC)"

    # Machine definition and safety theorem
    num_wr = len(writable_ranges)
    if num_wr == 0:
        machine_block = (
            "abbrev machine : Env := Platform.Linked.imageEnv page sites stopPC\n"
        )
        safe_block = (
            "theorem safe : machine.Safe := Platform.Linked.safe checked\n"
        )
    elif num_wr == 1:
        _, wa, wn = writable_ranges[0]
        machine_block = (
            f"abbrev machine : Env := Platform.Linked.outputEnv page sites stopPC {wa:#x} {wn}\n"
        )
        safe_block = (
            "theorem safe : machine.Safe := by\n"
            "  apply Platform.Linked.outputSafe checked (by decide)\n"
            f"  have ok : (sites.all fun i => decide (i + 4 ≤ {wa:#x} ∨ {wa + wn:#x} ≤ i)) = true := by decide +kernel\n"
            "  simpa only [List.all_eq_true, decide_eq_true_eq] using ok\n"
        )
    else:
        disj = " ∨ ".join(
            f"({wa:#x} ≤ q.toNat ∧ q.toNat < {wa + wn:#x})"
            for _, wa, wn in writable_ranges
        )
        sep_cond = " ∧ ".join(
            f"(i + 4 ≤ {wa:#x} ∨ {wa + wn:#x} ≤ i)"
            for _, wa, wn in writable_ranges
        )
        machine_block = (
            f"abbrev writableRange (q : BitVec 64) : Prop :=\n  {disj}\n"
            "abbrev machine : Env :=\n"
            "  { Platform.Linked.imageEnv page sites stopPC with writes := writableRange }\n"
        )
        case_lines: list[str] = []
        # Match nested right-associated Or branches
        rcases_pat = " | ".join(f"⟨lo, up⟩" for _ in writable_ranges)
        safe_block = (
            "theorem safe : machine.Safe := by\n"
            "  have h := Platform.Linked.safe checked\n"
            "  have h4 : ∀ p w, machine.code p w → ∀ j < 4,\n"
            "      ¬ CertiFFI.Card.Rules.Release.Export.KitMem.TagClosed machine.writes (p + BitVec.ofNat 64 j) := by\n"
            "    rintro _ _ ⟨i, hi, rfl, rfl⟩ j hj ⟨y, hw, tag⟩\n"
            "    have vi : i + 4 ≤ 2^48 := by\n"
            "      have s := List.all_eq_true.mp checked i hi\n"
            "      simp only [Bool.and_eq_true, decide_eq_true_eq] at s\n"
            "      exact s.1.1.1\n"
            "    have eq : (BitVec.ofNat 64 i + BitVec.ofNat 64 j).toNat = i + j := by\n"
            "      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]\n"
            "      omega\n"
            f"    have sep : (sites.all fun i => decide ({sep_cond})) = true := by decide +kernel\n"
            "    have hsep := List.all_eq_true.mp sep i hi\n"
            "    simp only [decide_eq_true_eq] at hsep\n"
            f"    rcases hw with {rcases_pat}\n"
            "    all_goals\n"
            "      have same := (CertiFFI.Card.Rules.Release.Export.KitMem.tagEq_iff_of_lt (by rw [eq]; omega) (by omega)).mp tag\n"
            "      rw [same] at eq\n"
            "      omega\n"
            "  exact ⟨h.region, h.miss, h.low, h4⟩\n"
        )

    checked = long_code.checked(start, len(word_tuple), stop_pc) if long else "theorem checked : Platform.Linked.valid mapping page sites stopPC = true := by decide +kernel"
    linked = long_code.linked(name, "(header.code base)", "(header.code base).text") + "\n" if long else ""
    aligned = long_code.aligned(name) if long else "header.aligned_everywhere (by decide +kernel) l"
    out: list[str] = []
    out.append(
        f"""/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.{name}.Proof
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
import CertiFFI.Card.Entry.CallSafety.PlatformPages
import CertiFFI.Card.Entry.CallSafety.PlatformConstants
import CertiFFI.Card.Entry.CallSafety.PlatformVectorEntry
import CertiFFI.Card.Entry.CallSafety.AccessWindow
import CertiFFI.Card.Entry.CallSafety.JointClaimLand
import CertiFFI.Card.Entry.CallSafety.JointExampleFacts{chr(10) + 'import CertiFFI.Card.Entry.CallSafety.PlatformWords' if long else ''}

/-! An example call of `{name}`: one call in which everything that the claim asks for holds. Begun by tools/open_door/example.py from this text:
{told}
What follows from the text is proved. The places that are yours have a question mark and an underscore, and a comment behind them. Fill all of them; from then on the file is yours. -/
noncomputable section
namespace OpenDoor.{name}.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView OSWitness.Machine
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
open CertiFFI.Card.Interrupt (SpanAt)
set_option autoImplicit false

/-! ## Machine, pages, code, and entry state -/

abbrev base : BitVec 64 := BitVec.ofNat 64 {start:#x} - (header.code 0#64).pc

{words_def}

def wordByte (ws : List (BitVec 32)) (j : Nat) : BitVec 8 :=
  (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8

def page (i : Nat) : BitVec 8 :=
{page_body}

def sites : List Nat := {sites_expr}
abbrev stopPC : BitVec 64 := {stop_pc:#x}#64
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites {data_page_addr:#x} [{writable_pages_lit}]
{machine_block}abbrev args : CertiFFI.Card.Rules.Release.Export.SynCore.Input :=
  ⟨page, {reg_expr}, {sp_val:#x}, false, 0#2⟩
abbrev start : State := @Platform.Linked.Fp.state args mapping {start:#x}#64

{checked}
theorem det : CodeDet machine.code := Platform.Linked.det checked
{safe_block}
def plan : AccessPlan :=
  Layout.plan (fun _ => (header.code base).pc) (fun _ => (header.code base).width) [(header.code base).text]

{linked}theorem fn_code : ∀ i < (header.code base).text.count,
    machine.code (Layout.pc (header.code base).pc (header.code base).text i) ((header.code base).text.words i) :=
  Platform.Linked.links (bytes := page) (sites := sites)
    (pc := Layout.pc (header.code base).pc (header.code base).text)
    (words := (header.code base).text.words) (count := (header.code base).text.count)
    (ret := stopPC) {'code_linked' if long else '(by decide +kernel)'}

theorem placed : Layout.Placed plan machine (header.code base).pc (header.code base).text (header.code base).width :=
  Layout.placed (base := fun _ => (header.code base).pc) (width := fun _ => (header.code base).width)
    (ts := [(header.code base).text]) (by decide +kernel) (List.mem_singleton_self _) fn_code (by decide +kernel)

theorem entered : At machine (Layout.pc (header.code base).pc (header.code base).text 0) start := by
  have h := Platform.Linked.Fp.initialAt (d := args) (m := mapping) (sites := sites) (ret := stopPC)
    (i := {start:#x}) rfl checked (by decide +kernel)
  exact (show Layout.pc (header.code base).pc (header.code base).text 0 = BitVec.ofNat 64 {start:#x} by decide +kernel) ▸ h

theorem stop_low : machine.ret.toNat < 2^55 := by decide
theorem link_eq : start.regs.gpr[30] = machine.ret := by decide +kernel
theorem sp_eq : start.regs.SP_EL0 = {sp_val:#x}#64 := rfl
theorem sp_aligned : start.regs.SP_EL0.toNat % 16 = 0 := by rw [sp_eq]; decide
theorem fp_enabled : Simd.Enabled start := Platform.Linked.Fp.enabled (d := args) mapping {start:#x}#64
theorem distinct : header.Distinct base start := by unfold Header.Distinct; decide +kernel
theorem aligned_all (l : Load) : l.All fun b =>
    alignedBoth header.unalignedLoads header.unalignedStores header.coded header.arrays (header.code b) (header.reaches b) = true :=
  {aligned}
"""
    )

    # Registers
    if parsed.regs:
        out.append("/-! ## Registers -/\n")
        for r in sorted(parsed.regs):
            _, val = parsed.regs[r]
            out.append(f"theorem reg_x{r} : start.regs.gpr[{r}] = {val:#x}#64 := by decide +kernel")
            out.append(f"theorem arg_x{r} : arg 64 start {r} = {val:#x}#64 := by decide +kernel")
        out.append("")

    # Extra code blocks
    if parsed.codes:
        out.append("/-! ## Extra code -/\n")
        for idx, cb in enumerate(parsed.codes):
            if len(cb.words) == 1:
                w0 = cb.words[0]
                out.append(
                    f"theorem code_{idx} : machine.code {cb.addr:#x}#64 {w0:#010x}#32 :=\n"
                    f"  ⟨{cb.addr:#x}, by decide +kernel, rfl, by decide +kernel⟩"
                )
            else:
                cwords_lit = ", ".join(f"{w:#010x}" for w in cb.words)
                out.append(f"def code_{idx}_words : List (BitVec 32) := [{cwords_lit}]")
                out.append(
                    f"theorem code_{idx} (i : Nat) (hi : i < {len(cb.words)}) :\n"
                    f"    machine.code (BitVec.ofNat 64 ({cb.addr:#x} + 4 * i)) (code_{idx}_words[i]'hi) := by\n"
                    f"  have ok : ((List.range {len(cb.words)}).all fun j =>\n"
                    f"      decide ({cb.addr:#x} + 4 * j ∈ sites) &&\n"
                    f"        (code_{idx}_words[j]?.getD 0 == Platform.Linked.wordAt page ({cb.addr:#x} + 4 * j))) = true := by\n"
                    "    decide +kernel\n"
                    "  have h := List.all_eq_true.mp ok i (List.mem_range.mpr hi)\n"
                    "  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.getElem?_eq_getElem hi, Option.getD_some] at h\n"
                    f"  exact ⟨{cb.addr:#x} + 4 * i, h.1, rfl, h.2⟩"
                )
            out.append(
                f"theorem code_{idx}_unguarded : IsaWitness.Std.UserView.el0FetchGuarded? (seeReset start) {cb.addr:#x}#64 = some false := by\n"
                "  rw [Platform.Linked.Fp.reset (d := args), Platform.Linked.Fp.unguarded (d := args)]\n"
                f"  exact (Platform.Linked.Mapping.byteOfRange (show mapping.rangeOK {cb.addr:#x} 4 = true by decide +kernel) 0 (by decide)).unguarded (d := args) {start:#x}#64"
            )
        out.append("")

    # Writable pages, stack, and write ranges
    if rw_runs:
        out.append("/-! ## Writable pages, stack, and write ranges -/\n")
        for ridx, (rstart, rlen) in enumerate(rw_runs):
            out.append(
                f"theorem writable_pages_{ridx} : mapping.outputOK {rstart * PAGE_SIZE:#x} {rlen * PAGE_SIZE} = true :=\n"
                "  Platform.Linked.Mapping.output_of_pages (by decide +kernel)"
            )
        if stack_size > 0:
            srun = _find_run_index(rw_runs, stack_lo, stack_size)
            if num_wr == 1:
                out.append(
                    f"theorem stack_given : StackGiven {stack_size} machine start := by\n"
                    "  have bb := Platform.Linked.Fp.budget (d := args)\n"
                    "    (Platform.Linked.byteBudget (d := args) (bytes := page) (sites := sites) (ret := stopPC)\n"
                    f"      {start:#x}#64 writable_pages_{srun} {stack_lo:#x} {stack_size} (by decide) (by decide) (by decide +kernel) sp_eq)\n"
                    "  exact ⟨bb, by rw [sp_eq]; decide, by rw [sp_eq]; decide, sp_aligned⟩"
                )
            else:
                out.append(
                    f"theorem stack_given : StackGiven {stack_size} machine start := by\n"
                    "  have bb := Platform.Linked.Fp.budget (d := args)\n"
                    "    (Platform.Linked.byteBudget (d := args) (bytes := page) (sites := sites) (ret := stopPC)\n"
                    f"      {start:#x}#64 writable_pages_{srun} {stack_lo:#x} {stack_size} (by decide) (by decide) (by decide +kernel) sp_eq)\n"
                    f"  have bb' : CertiFFI.Card.Walk.CalleeFrame.ByteBudget machine start (below start {stack_size}) {stack_size} :=\n"
                    "    ⟨⟨bb.alignBot, bb.alignBits, bb.normal, bb.w16, bb.low, fun q hq => by\n"
                    "        obtain ⟨y, hy, tag⟩ := bb.inW q hq\n"
                    "        exact ⟨y, Or.inl hy, tag⟩⟩, bb.byte⟩\n"
                    "  exact ⟨bb', by rw [sp_eq]; decide, by rw [sp_eq]; decide, sp_aligned⟩"
                )
        wr_offset = 1 if stack_size > 0 else 0
        for idx, wr in enumerate(parsed.writes):
            wrun = _find_run_index(rw_runs, wr.addr, wr.size)
            inj = _or_inject(wr_offset + idx, num_wr, "⟨by omega, by omega⟩")
            out.append(
                f"theorem write_{idx}_range : mapping.rangeOK {wr.addr:#x} {wr.size} = true :=\n"
                "  Platform.Linked.Mapping.rangeOK_of_readPagesOK (by decide +kernel)\n"
                f"theorem write_{idx} : Access.WriteGrant machine start {wr.addr:#x}#64 {wr.size} := by\n"
                f"  have rd := Platform.Linked.Fp.readElement (d := args) mapping {start:#x}#64 {wr.addr:#x} {wr.size}\n"
                f"    (Versions.pack (fun j => page ({wr.addr:#x} + j)) {wr.size}) rfl write_{idx}_range\n"
                f"    (fun j => (Versions.pack_byte (fun k => page ({wr.addr:#x} + k)) j.isLt).symm)\n"
                "  exact ⟨⟨rd.low, rd.normal⟩,\n"
                "    fun j hj => by\n"
                "      rw [← BitVec.ofNat_add]\n"
                "      exact Platform.Linked.Fp.store (d := args)\n"
                "        (Platform.Linked.Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := stopPC)\n"
                f"          {start:#x}#64 writable_pages_{wrun} ({wr.addr:#x} + j) 1 (by omega) (by omega)).access,\n"
                "    fun q ⟨j, hj, tag⟩ =>\n"
                f"      ⟨{wr.addr:#x}#64 + BitVec.ofNat 64 j,\n"
                "        by\n"
                f"          have h1 : ({wr.addr:#x}#64 + BitVec.ofNat 64 j).toNat = {wr.addr:#x} + j := by\n"
                "            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]\n"
                "            omega\n"
                f"          exact {inj},\n"
                "        tag⟩⟩"
            )
        out.append("")

    # Readable memory ranges
    if parsed.mem_inits:
        out.append("/-! ## Readable memory ranges -/\n")
        for idx, mi in enumerate(parsed.mem_inits):
            out.append(
                f"theorem read_{idx}_range : mapping.rangeOK {mi.addr:#x} {mi.size} = true :=\n"
                "  Platform.Linked.Mapping.rangeOK_of_readPagesOK (by decide +kernel)\n"
                f"theorem read_{idx} : ReadOK start (memory start) {mi.addr:#x}#64 {mi.size} {mi.packed:#x}#({mi.size} * 8) :=\n"
                f"  Platform.Linked.Fp.readElement (d := args) mapping {start:#x}#64 {mi.addr:#x} {mi.size} {mi.packed:#x}#({mi.size} * 8)\n"
                f"    rfl read_{idx}_range (by decide +kernel)\n"
                f"theorem read_{idx}_grant : Access.ReadGrant start {mi.addr:#x}#64 {mi.size} :=\n"
                f"  ⟨⟨read_{idx}.low, read_{idx}.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, read_{idx}.bytes j hj⟩⟩"
            )
            if len(mi.values) > 1:
                vals_lit = ", ".join(f"{v:#x}#({mi.width} * 8)" for v in mi.values)
                out.append(f"def read_{idx}_vals : List (BitVec ({mi.width} * 8)) := [{vals_lit}]")
                out.append(
                    f"theorem read_{idx}_elem (i : Nat) (hi : i < {len(mi.values)}) :\n"
                    f"    ReadOK start (memory start) ({mi.addr:#x}#64 + BitVec.ofNat 64 ({mi.width} * i)) {mi.width} (read_{idx}_vals[i]'hi) := by\n"
                    f"  have eq_bytes : ∀ (idx : Fin {len(mi.values)}) (j : Fin {mi.width}),\n"
                    f"      ({mi.packed:#x}#({mi.size} * 8)).extractLsb' (8 * ({mi.width} * idx.val + j.val)) 8 =\n"
                    f"        (read_{idx}_vals[idx.val]'idx.isLt).extractLsb' (8 * j.val) 8 := by decide +kernel\n"
                    "  exact ⟨\n"
                    "    fun j hj => by\n"
                    f"      have h := read_{idx}.bytes ({mi.width} * i + j) (by omega)\n"
                    "      rw [BitVec.add_assoc, ← BitVec.ofNat_add]\n"
                    "      exact h.trans (congrArg some (eq_bytes ⟨i, hi⟩ ⟨j, hj⟩)),\n"
                    "    fun j hj => by\n"
                    f"      have h := read_{idx}.normal ({mi.width} * i + j) (by omega)\n"
                    "      rwa [BitVec.add_assoc, ← BitVec.ofNat_add],\n"
                    "    by\n"
                    "      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]\n"
                    "      omega⟩"
                )
                if mi.width == 1:
                    out.append(
                        f"theorem read_{idx}_byte (i : Nat) (hi : i < {len(mi.values)}) :\n"
                        f"    memory start ({mi.addr:#x}#64 + BitVec.ofNat 64 i) = some (read_{idx}_vals[i]'hi) := by\n"
                        f"  have b := (read_{idx}_elem i hi).bytes 0 (by decide)\n"
                        "  rw [Nat.one_mul, BitVec.add_zero] at b\n"
                        "  exact b.trans (congrArg some (BitVec.eq_of_toNat_eq (by simp)))"
                    )
        out.append("")

    # Stack discharge term in example_ / example_for_pointer
    if stack_size > 0:
        stack_term = "fun _ => stack_eq ▸ stack_given"
    else:
        stack_term = "fun h => absurd stack_eq h"

    # Author-filled holes and fixed ending
    out.append(
        f"""/-! ## Claim-specific pieces (fill each hole) -/

abbrev load_ : Load :=
  ?_ -- `.fixed` if addresses are fixed, `.anywhere` if Linux may move the file

-- `base` is how far the file is moved. For `.fixed` it must be 0. If Lean refuses this line, `code` in your header does not stand at {start:#x}, where the file has it.
theorem placed_base : load_.Placed base := ⟨by decide +kernel, by decide +kernel⟩

abbrev models_ : Models header.assumed :=
  ?_ -- models of `header.assumed` (e.g. `()` or `models`)

abbrev allowed_ : header.Seen → header.Held → Prop :=
  ?_ -- extra precondition on the start state (e.g. `fun _ _ => True` or `allowed`)

abbrev stack_ : header.Seen → header.Held → Nat :=
  ?_ -- stack bytes needed by a call (e.g. `fun _ _ => {stack_size}` or `stack`)

abbrev value_ : header.Seen → header.Held → End header → Prop :=
  ?_ -- what the function computes (e.g. `exactly value` or `value`)

def own : Own :=
  ?_ -- library's own memory (`Own.none` if no C library and no `errno`; see `own` in docs/by-hand/examples/text_size/Example.lean)

def guard : Hidden header.guard :=
  () -- if the header has `guard`: the address of the stack guard and the number in it, `(ADDRESS#64, NUMBER#64)`; name both places in the text

def held : header.Held where
  blocks := ?_ -- the values of the structs, in the order of `header.blocks` (or `()`)
  arrays := ?_ -- the values of the arrays, in the order of `header.arrays` (or `()`)
  vars := ?_ -- the values of the variables, in the order of `header.vars` (or `()`)
  errno := ?_ -- the initial value of `errno` (or `()` if `header.errno` is false)
  coded := ?_ -- the values of `header.coded` (or `()`)
  structs := ?_ -- the values of the struct arrays, in the order of `header.structs` (or `()`)
  lists := ?_ -- the values of the linked lists, in the order of `header.lists` (or `()`)

theorem value_ok :
    ∃ replies e, (header.listed = [] → replies = []) ∧ value_ (header.seen start replies) held e ∧ e.Is none :=
  ?_ -- the model allows a return for this call

theorem pointers_ok :
    EachFrom (fun k a val => a.entry.pointer = true → a.Holds val header.caller base own machine start
      (header.code base :: header.reaches base) (header.fars base own start)
      (header.scope (header.allAreas base start guard {stack_size} held ++ header.errnoArea own) (header.handed [])) k)
      0 header.assumed models_ :=
  ?_ -- each assumed function behind a pointer satisfies `Assumption.Holds` (or `nofun`)

theorem named_ok :
    ∀ a ∈ header.assumed, a.entry.pointer = false →
      (∃ i, machine.code (a.entry.start base start) i) ∧ a.entry.start base start ≠ machine.ret ∧
      ∀ c ∈ header.allAreas base start guard {stack_size} held ++ header.errnoArea own,
        ∀ i < 4, ¬ bytes c.start c.size (a.entry.start base start + BitVec.ofNat 64 i) :=
  ?_ -- each assumed function by name lies in code away from `stopPC` and all areas (or `nofun`)

theorem given_ok : header.given base machine start own guard held :=
  ?_ -- registers and memory arguments hold in `start`

theorem allowed_ok : allowed_ (header.seen start) held :=
  ?_ -- the start state satisfies `allowed_` (or `trivial`)

/-- With `points` and `.anywhere`: the call is allowed at every load address, not only at this one. -/
abbrev moved_ : header.Seen → header.Held → Prop :=
  header.HoldsMoved load_ none allowed_ stack_ value_ fun _ _ => []

theorem moved_ok : moved_ (header.seen start) held :=
  allowed_ok -- if this line fails, the header has `points`: `.intro allowed_ok THERE`, see docs/by-hand/joint-claim.md

theorem stack_eq : stack_ (header.seen start) held = {stack_size} :=
  ?_ -- `stack_` equals {stack_size} on this call (often `rfl` or `by decide +kernel`)

theorem apart_ok : ApartAll header.meet (header.allAreas base start guard {stack_size} held ++ header.errnoArea own) :=
  ?_ -- all areas of the call are pairwise disjoint (see `Platform.Linked.apart_known`)

theorem small_ok : load_.anywhere? = true → header.Small base start {stack_size} held (header.handed []) :=
  ?_ -- `header.Small` when `load_` is `.anywhere` (often `nofun` or `fun _ => by unfold Header.Small; decide +kernel`)

theorem apart_roots_ok :
    ApartAll (oneRoot header.blocks header.arrays)
      (⟨true, below start {stack_size}, {stack_size}⟩ ::
        ((header.argumentAreas start held ++ constantAreas 0 (guardData base header.guard guard)).map (fun a => {{ a with written := true }}) ++
          constantAreas base (header.tables base) ++
          (variableAreas base header.vars ++ header.errnoArea own).map (fun a => {{ a with written := true }})) ++
        (Memory.structAreas start header.structs held.structs).map (fun a => {{ a with written := true }}) ++
        (Memory.bufferAreas start header.structs held.structs ++ Memory.textAreas start header.structs held.structs) ++
        (listAreas start header.lists held.lists).map (fun a => {{ a with written := true }})) :=
  ?_ -- all root areas are pairwise disjoint (see `Platform.Linked.apart_known`)

/-- The stack guard lies outside the code. Without `guard` in the header there is nothing to show. -/
theorem outside_ok : OutsideCode 0 (guardData base header.guard guard) (header.code base :: header.reaches base) := by
  unfold OutsideCode; decide +kernel

theorem own_ok :
    ((header.library || header.errno || header.enters) = true →
      (header.allocates = false → own.Steady) ∧ own.Starts (header.handed [])) ∧
    ((header.library || header.enters) = true →
      AwayOr own {stack_size} start (header.handed []) (header.allAreas base start guard {stack_size} held) ∧
      ∀ i < 4, own.bytes [] (own.errno + BitVec.ofNat 64 i)) :=
  ?_ -- `own` is steady, starts right, stays away from the call's areas, and covers `errno` (or `⟨nofun, nofun⟩`)

theorem full_ok :
    (∀ a ∈ header.argumentAreas start held, 0 < a.size) ∧
    Ordinary header.blocks header.arrays start held.blocks held.arrays ∧
    LongStructs header.structs held.structs ∧
    LongLists header.lists held.lists ∧
    ∀ a ∈ header.structAreas start held ++ listAreas start header.lists held.lists, 2^32 ≤ a.start.toNat :=
  ?_ -- every argument area is non-empty and ordinary

/-! ## Assembled example call -/

theorem example_ : Joint.Example header load_ true none none models_ moved_ stack_ {stack_size} value_ :=
  ⟨base, plan, machine, start, own, guard, held, placed_base, placed, safe, det, entered, stop_low, link_eq,
    value_ok, nofun, fun _ => fp_enabled, nofun,
    (by simpa only [stack_eq] using pointers_ok), nofun,
    (by simpa only [stack_eq] using named_ok), given_ok, moved_ok, sp_aligned,
    {stack_term}, stack_eq,
    (by simpa only [stack_eq] using apart_ok),
    (by simpa only [stack_eq] using small_ok), outside_ok,
    (by simpa only [stack_eq] using apart_roots_ok), own_ok.1,
    (by simpa only [stack_eq] using own_ok.2), nofun, fun _ => full_ok, nofun, distinct⟩

theorem example_for_pointer (k : Nat)
    (h_used : Nth (fun a i => ∃ j, ∃ d ∈ a.places j, ∃ h v,
      Comes header.outside (header.fars base own start) own machine start a.entry j
        (base + BitVec.ofNat 64 d) (a.entry.start base start) h v ∧
      Owed machine start a.entry j (a.entry.start base start) a.room v ∧
      (a.contract i header.caller base own h).Owes a.room machine v ∧
      ∀ r, a.outside = .system (.takes r) → arg 64 v r ≠ 0#64) header.assumed models_ k) :
    Joint.Example header load_ false (some k) none models_ moved_ stack_ {stack_size} value_ :=
  ⟨base, plan, machine, start, own, guard, held, placed_base, placed, safe, det, entered, stop_low, link_eq,
    value_ok, nofun, fun _ => fp_enabled, nofun,
    (by simpa only [stack_eq] using pointers_ok),
    (fun k' hk' => by cases hk'; exact h_used),
    (by simpa only [stack_eq] using named_ok), given_ok, moved_ok, sp_aligned,
    {stack_term}, stack_eq,
    (by simpa only [stack_eq] using apart_ok),
    (by simpa only [stack_eq] using small_ok), outside_ok,
    (by simpa only [stack_eq] using apart_roots_ok), own_ok.1,
    (by simpa only [stack_eq] using own_ok.2), nofun, nofun, nofun, distinct⟩

end OpenDoor.{name}.Example

namespace OpenDoor.{name}
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

theorem result : CertifiedJoint header (Choice := Unit) Example.load_ .back
    (fun _ => Example.models_) [] [] Example.allowed_ Example.stack_ {stack_size} none (fun _ => Example.value_) where
  sound := by decide +kernel
  settled := ?_ -- `c.Settled` for each `c ∈ header.coded` (or `nofun`)
  fair := ?_ -- each assumed model is `Fair` and `Possible` (or `fun _ => trivial`)
  outside := ?_ -- `MemoryOutside`, `AssumedOutside`, and `PlacesInside` for `header`
  aligned := Example.aligned_all Example.load_
  byArguments := ?_ -- `by decide +kernel`
  dataAligned := by decide +kernel
  bounded := ?_ -- `Example.stack_` is at most {stack_size} and a multiple of 16
  told := rfl
  shiftsTold := by decide +kernel
  returns := ⟨(), Example.example_⟩
  leaves i := i.elim0
  pointers := ?_ -- for each assumed pointer function, a call reaching it (use `Example.example_for_pointer`, or `fun _ _ hk => by cases hk`)
  works := ?_ -- the `works` proof from `Proof.lean`

theorem Example.can_hold : ∃ _ : Unit, Joint.Example header Example.load_ true none none
    Example.models_ Example.moved_ Example.stack_ {stack_size} Example.value_ := result.returns

theorem Example.runs : CertifiedJoint header (Choice := Unit) Example.load_ .back
    (fun _ => Example.models_) [] [] Example.allowed_ Example.stack_ {stack_size} none (fun _ => Example.value_) := result

end OpenDoor.{name}
end
"""
    )

    return "\n".join(out)


def main(argv=None):
    from tools.open_door import listing, naming, shifted
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0], epilog=FORM, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--elf", type=pathlib.Path, required=True, help="the program file, as for paths")
    parser.add_argument("--function", required=True, help="the name of the function, as for paths")
    parser.add_argument("--start", type=pathlib.Path, required=True, help="the text that says how the machine stands at the call, see below")
    parser.add_argument("--dir", type=pathlib.Path, required=True, help="the file is DIR/OpenDoor/NAME/Example.lean. One that is there already is never overwritten")
    args = parser.parse_args(argv)
    try:
        data = args.elf.read_bytes()
        name, _, _, _ = naming.take(data, args.function)
        at, words = shifted.File(data).read_one(name) if shifted.movable(data) else listing.read(args.elf, name)[1:3]
        text = write(str(name), words, at, args.start.read_text(encoding="utf-8"))
    except (ValueError, OSError) as exc:
        raise SystemExit(f"ERROR: {exc}") from None
    target = args.dir / "OpenDoor" / str(name) / "Example.lean"
    target.parent.mkdir(parents=True, exist_ok=True)
    try:
        with open(target, "x", encoding="utf-8") as file:
            file.write(text)
    except FileExistsError:
        raise SystemExit(f"ERROR: {target} is there already. It may hold your work, so it stays. Move it away or give another --dir") from None
    holes = holes_of(text)
    print(f"wrote {target}\n{len(holes)} holes are yours: lines {', '.join(map(str, holes))}. Lean does not accept the file before they are filled")


def holes_of(text):
    """The numbers of the lines with a hole. The author's own text stands in the comment that begins with /-! and doesn't count."""
    head, own, rest = text.partition("/-!")
    comment, end, proofs = rest.partition("-/")
    if not end:
        head, own, comment, end, proofs = "", "", "", "", text
    before = (head + own + comment + end).count("\n")
    return [before + i for i, line in enumerate(proofs.split("\n"), 1) if "?_" in line.split("--")[0]]


if __name__ == "__main__":
    main()
