# SPDX-License-Identifier: Apache-2.0
"""D2936 Step 1: Generic per-basic-block Region.Contract + symbolic state-transformer emitter.

Given a decoded listing (rows), splits the function into straight-line basic blocks [start, end)
and emits `<Fn>Blocks.lean` containing, for each basic block `k`:
  - Per-step named `def b{k}_g_{i}`, `b{k}_sp_{i}`, `b{k}_fl_{i}`, `b{k}_V_{i}` (O(1) AST size,
    zero zeta-reduction blowup).
  - `structure Block{k}Ok`: named memory side-condition fields (`hRead_i`, `hWr_i`, `hAl_i`, `hSp_i`)
    stated purely on `(E, s₀, g, sp, V)` with O(1) field projection (zero `rcases`).
  - `def block{k}_out : StateSnap`: pure symbolic post-state `(g', sp', fl', V')`.
  - `theorem block{k}` (or `block{k}_taken` / `block{k}_fall` for `condBranch` blocks):
    `Region.Contract` theorem discharging all machine-side obligations via `OpStep` + `Contract.seq`.
"""

from dataclasses import dataclass
from typing import List, Optional, Tuple

from .encodings import INDEXED_LOADS, INDEXED_SIGNED, INDEXED_TRANSFERS, POST_LOADS, require_targets, target_gaps
from .render import EmitConfig, Span, module


SIGNED_OFFSETS = {
    "ldrsbU": "LdrsbImmU", "ldrshU": "LdrshImmU", "ldrswU": "LdrswImmU",
    "ldursb": "Ldursb", "ldursh": "Ldursh", "ldursw": "Ldursw",
}
UNSIGNED_OFFSETS = {"ldurb": "Ldurb", "ldurh": "Ldurh"}
# All loads that go through `OffsetRead`.
OFFSET_LOADS = {**SIGNED_OFFSETS, **UNSIGNED_OFFSETS}
# Of these, and `ldur`, `ldrhU` and `ldrhPost`: the loads of more than one byte whose rule without alignment is in Walk/LoadAnyAddress.lean.
LOOSE_LOADS = frozenset({"ldur", "ldrhPost", "ldrhU", "ldurh", "ldrshU", "ldrswU", "ldursh", "ldursw"})
# The loads of more than one byte with an index register. Their rule without alignment is in Walk/IndexedAnyAddress.lean.
LOOSE_INDEXED = frozenset({"ldrReg", "ldrhReg", "ldrshReg", "ldrswReg"})
# The stores of 2, 4 or 8 bytes with a constant offset. Their rule without alignment is in Walk/StoreAnyAddress.lean.
LOOSE_STORES = frozenset({"strU", "stur", "strhU", "sturh"})
REGISTER_BRANCH_TAGS = frozenset({"cbz", "cbnz", "tbz", "tbnz"})
CONDITIONAL_TAGS = REGISTER_BRANCH_TAGS | {"condBranch"}
BLOCK_END_TAGS = CONDITIONAL_TAGS | {"jump"}


@dataclass(frozen=True)
class BasicBlock:
    idx: int
    start: int
    end: int          # exclusive; for condBranch, end - 1 is the branch instruction
    kind: str         # "fall" or a tag in BLOCK_END_TAGS
    branch_target: Optional[int] = None


def split_basic_blocks(rows) -> List[BasicBlock]:
    """Partition `rows` into straight-line basic blocks, stopping before `ret` / `bl` / `jump`
    and including each conditional branch in its predecessor block."""
    require_targets(rows, "basic blocks")
    n = len(rows)
    if n == 0:
        return []
    leaders = {0}
    for i, r in enumerate(rows):
        if r.flow in ("branch", "jump"):
            for t in r.targets:
                if 0 <= t < n:
                    leaders.add(t)
            if i + 1 < n:
                leaders.add(i + 1)
        elif r.flow in ("call", "ret", "indirect"):
            leaders.add(i)
            if i + 1 < n:
                leaders.add(i + 1)
    sorted_leaders = sorted(leaders)
    blocks: List[BasicBlock] = []
    for li, start in enumerate(sorted_leaders):
        end = sorted_leaders[li + 1] if li + 1 < len(sorted_leaders) else n
        if start >= end:
            continue
        if start + 1 == end and rows[start].flow in ("ret", "call", "indirect"):
            continue
        last = rows[end - 1]
        if last.flow == "branch" and last.tag in CONDITIONAL_TAGS and last.targets:
            blocks.append(BasicBlock(len(blocks), start, end, last.tag, last.targets[0]))
        elif last.flow == "jump" and last.tag == "jump" and last.targets:
            blocks.append(BasicBlock(len(blocks), start, end, "jump", last.targets[0]))
        elif last.flow == "next":
            if end < n:
                blocks.append(BasicBlock(len(blocks), start, end, "fall", None))
        else:
            if end - 1 > start:
                blocks.append(BasicBlock(len(blocks), start, end - 1, "fall", None))
    return blocks



SUPPORTED_BLOCK_TAGS = frozenset({
    "addImm", "subImm", "addsImm", "subsImm",
    "addShift", "subShift", "addsShift", "subsShift",
    "orr", "andShift", "bic", "orn", "eorShift", "andsShift", "bicsShift",
    "andImm", "orrImm", "eorImm",
    "movz", "movk", "movn", "adrp", "extr", "rev", "madd", "umulh",
    "bfm", "sbfm", "ubfm", "lsrv", "adr", "umaddl", "smaddl", "msub", "addExtend", "addsExtend",
    "subExtend", "subsExtend",
    "adc", "adcs", "sbc", "sbcs",
    "csel", "csinc", "csinv", "csneg", "ccmpReg", "ccmpImm", "ccmnImm",
    "ldp", "stp", "stpPre", "stpPost", "ldpPost",
    "ldrU", "ldur", "strU", "stur", "ldrPost", "strPost",
    *OFFSET_LOADS, *INDEXED_TRANSFERS, *POST_LOADS, "sturb", "sturh", "ldrbU", "strbU", "strbPost",
    *BLOCK_END_TAGS,
    "nop", "sb", "mrs", "msr", "msrImm",
})

SYS_BLOCK_TAGS = frozenset({"sb", "mrs", "msr", "msrImm"})
OPSTEPSYS_TAGS = frozenset({"stpPost", "sb", "mrs", "msr", "msrImm"})


def _missing_branch_target(rows):
    return any(r.tag in REGISTER_BRANCH_TAGS and
               (len(r.targets) != 2 or any(t < 0 or t >= len(rows) for t in r.targets))
               for r in rows)


def can_emit_blocks(rows) -> bool:
    """True iff every instruction inside every split basic block is supported by `render_blocks`."""
    if target_gaps(rows) or _missing_branch_target(rows):
        return False
    for blk in split_basic_blocks(rows):
        for i in range(blk.start, blk.end):
            r = rows[i]
            if r.tag not in SUPPORTED_BLOCK_TAGS:
                return False
            if r.tag in SYS_BLOCK_TAGS and blk.kind != "fall":
                return False
            if r.tag in ("stpPre", "ldpPost") and not (r.fields[0] == 1 and r.fields[3] == 31):
                return False
            if r.tag == "stpPost" and r.fields[0] != 1:
                return False
            if r.tag == "mrs" and r.fields[:5] != (1, 3, 4, 2, 5):
                return False
            if r.tag == "msr" and r.fields[:5] != (1, 3, 4, 2, 5):
                return False
            if r.tag == "msrImm" and not (r.fields[0] == 3 and r.fields[2] in (1, 2)):
                return False
    return True


def _fields_ctor(row) -> str:
    return "⟨" + ", ".join(map(str, row.fields)) + "⟩"


def _bv(val: int, width: int) -> str:
    return f"{val}#{width}"


def _needs_concrete_entry_flags(rows, start: int, end: int) -> bool:
    flag_setters = {"addsExtend", "subsExtend", "addsImm", "subsImm", "addsShift", "subsShift", "andsShift", "bicsShift", "adcs", "sbcs"}
    flag_readers = {"adc", "adcs", "sbc", "sbcs", "csel", "csinc", "csinv", "csneg", "condBranch",
                    "ccmpReg", "ccmpImm", "ccmnImm"}
    for i in range(start, end):
        tag = rows[i].tag
        if tag in flag_readers:
            return True
        if tag in flag_setters:
            return False
    return False


def _emit_step_info(
    k: int, i: int, row, g_expr: str, sp_expr: str, fl_expr: str, fl_is_some: bool, V_expr: str,
    has_bl: bool = False,
    dit_expr: str = "dit",
    ssbs_expr: str = "ssbs",
    has_msr_imm: bool = False,
    sys_block: bool = False,
    placed=False,
):
    """Describe instruction `i` inside block `k`.
    Returns:
      - mem_params: list of `(name, type)` load-value parameters introduced at `i`
      - ok_fields: list of `(field_name, prop_expr)` for `Block{k}Ok`
      - g_rhs, sp_rhs, fl_rhs, V_rhs: Optional[str] new expressions if modified
      - fl_is_some_out: bool
      - step_expr(ok_acc, next_idx): Lean term of type `Contract E (pcAt base i) (pcAt base next_idx) ...`
    """
    tag = row.tag
    f = row.fields
    ctor = _fields_ctor(row)
    mem_params: List[Tuple[str, str]] = []
    ok_fields: List[Tuple[str, str]] = []
    g_rhs: Optional[str] = None
    sp_rhs: Optional[str] = None
    fl_rhs: Optional[str] = None
    V_rhs: Optional[str] = None
    dit_rhs: Optional[str] = None
    ssbs_rhs: Optional[str] = None
    is_sys_step: bool = False
    fl_some_out = fl_is_some

    def pc_i():
        if placed:
            return f"(site img {i})"
        return f"(pcAt base {i})"

    def code_i():
        if placed:
            return f"(l.code {i} (by decide))"
        return f"(hCode.1 {i} (by decide))" if has_bl else f"(hCode {i} (by decide))"

    def code_nxt(nxt: int):
        if placed:
            return f"(l.code {nxt} (by decide))"
        return f"(hCode.2 {nxt} (by decide)).choose_spec" if has_bl else f"(hCode {nxt} (by decide))"

    def cont_i():
        if placed:
            return f"(continues_of_ok (by decide +kernel))"
        return f"(continues_of_all all_word_ok {i} (by decide))"

    def nr_i():
        if placed:
            return f"(by decide +kernel)"
        return f"(nonRaiser_of_all all_word_ok {i} (by decide))"

    def hnext_pf():
        if placed:
            return f"(by simp [Layout.pc, BitVec.add_assoc])"
        return "(by simp only [pcAt]; bv_omega)"

    dk = "(by decide +kernel)"

    if tag == "addImm":
        rd = f[1]
        if rd < 31:
            g_rhs = (
                f"{g_expr}.setIfInBounds {rd} "
                f"(IsaWitness.Release.Export.KitL1.addSubImmU false ({ctor} : AddSubImm.Fields) (snapRegs {pc_i()} {g_expr} {sp_expr} 0#4)).1"
            )
            step = lambda _ok, nxt: (
                f"stepAddGpr good det ({ctor}) {code_i()} {code_nxt(nxt)} "
                f"{cont_i()} {nr_i()} {hnext_pf()} {dk} {dk} {dk}"
            )
        else:
            sp_rhs = f"(IsaWitness.Release.Export.KitL1.addSubImmU false ({ctor} : AddSubImm.Fields) (snapRegs {pc_i()} {g_expr} {sp_expr} 0#4)).1"
            step = lambda _ok, nxt: (
                f"stepAddSp good det ({ctor}) {code_i()} {code_nxt(nxt)} "
                f"{cont_i()} {nr_i()} {hnext_pf()} {dk} {dk} {dk}"
            )
    elif tag == "subImm":
        rd = f[1]
        if rd < 31:
            g_rhs = (
                f"{g_expr}.setIfInBounds {rd} "
                f"(IsaWitness.Release.Export.KitL1.addSubImmU true ({ctor} : AddSubImm.Fields) (snapRegs {pc_i()} {g_expr} {sp_expr} 0#4)).1"
            )
            step = lambda _ok, nxt: (
                f"stepSubGpr good det ({ctor}) {code_i()} {code_nxt(nxt)} "
                f"{cont_i()} {nr_i()} {hnext_pf()} {dk} {dk} {dk}"
            )
        else:
            sp_rhs = f"(IsaWitness.Release.Export.KitL1.addSubImmU true ({ctor} : AddSubImm.Fields) (snapRegs {pc_i()} {g_expr} {sp_expr} 0#4)).1"
            step = lambda _ok, nxt: (
                f"stepSubSp good det ({ctor}) {code_i()} {code_nxt(nxt)} "
                f"{cont_i()} {nr_i()} {hnext_pf()} {dk} {dk} {dk}"
            )
    elif tag in ("addsImm", "subsImm"):
        is_sub = "true" if tag == "subsImm" else "false"
        fn_name = "stepSubsImm" if tag == "subsImm" else "stepAddsImm"
        rd = f[1]
        g_rhs = (
            f"{g_expr}.setIfInBounds {rd} "
            f"(IsaWitness.Release.Export.KitL1.addSubImmU {is_sub} ({ctor} : AddSubImm.Fields) (snapRegs {pc_i()} {g_expr} {sp_expr} 0#4)).1"
        )
        fl_rhs = f"(IsaWitness.Release.Export.KitL1.addSubImmU {is_sub} ({ctor} : AddSubImm.Fields) (snapRegs {pc_i()} {g_expr} {sp_expr} 0#4)).2"
        fl_some_out = True
        step = lambda _ok, nxt, _fn=fn_name: (
            f"{_fn} good det ({ctor}) {code_i()} {code_nxt(nxt)} "
            f"{cont_i()} {nr_i()} {hnext_pf()} {dk} {dk}"
        )
    elif tag in ("addShift", "subShift"):
        is_sub = "true" if tag == "subShift" else "false"
        fn_name = "stepSubShift" if tag == "subShift" else "stepAddShift"
        rd = f[5]
        g_rhs = (
            f"{g_expr}.setIfInBounds {rd} "
            f"(AddSubShift.result false {is_sub} ({ctor} : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr {g_expr})).1"
        )
        step = lambda _ok, nxt, _fn=fn_name: (
            f"{_fn} good det ({ctor}) {code_i()} {code_nxt(nxt)} "
            f"{cont_i()} {nr_i()} {hnext_pf()} {dk} {dk} {dk}"
        )
    elif tag in ("addsShift", "subsShift"):
        is_sub = "true" if tag == "subsShift" else "false"
        fn_name = "stepSubsShift" if tag == "subsShift" else "stepAddsShift"
        rd = f[5]
        g_rhs = (
            f"{g_expr}.setIfInBounds {rd} "
            f"(AddSubShift.result true {is_sub} ({ctor} : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr {g_expr})).1"
        )
        fl_rhs = f"(AddSubShift.result true {is_sub} ({ctor} : AddSubShift.Fields) (IsaWitness.Release.Export.KitL1.onGpr {g_expr})).2"
        fl_some_out = True
        step = lambda _ok, nxt, _fn=fn_name: (
            f"{_fn} good det ({ctor}) {code_i()} {code_nxt(nxt)} "
            f"{cont_i()} {nr_i()} {hnext_pf()} {dk} {dk} {dk}"
        )
    elif tag in ("orr", "andShift", "bic", "orn", "eorShift", "eonShift"):
        cfg_map = {
            "orr": ("stepOrr", "LogicalShift.Orr", ".LogicalOp_ORR", "false"),
            "andShift": ("stepAndReg", "LogicalShift.And", ".LogicalOp_AND", "false"),
            "bic": ("stepBic", "LogicalShift.Bic", ".LogicalOp_AND", "true"),
            "orn": ("stepOrn", "LogicalShift.Orn", ".LogicalOp_ORR", "true"),
            "eorShift": ("stepEorReg", "LogicalShift.Eor", ".LogicalOp_EOR", "false"),
            "eonShift": ("stepEonReg", "LogicalShift.Eon", ".LogicalOp_EOR", "true"),
        }
        fn_name, mod_name, lop, inv = cfg_map[tag]
        g_rhs = (
            f"{g_expr}.setIfInBounds ({mod_name}.operands ({ctor})).Rd.toNat "
            f"(LogicalShift.result {lop} {inv} ({mod_name}.operands ({ctor})) (IsaWitness.Release.Export.KitL1.onGpr {g_expr})).1"
        )
        step = lambda _ok, nxt, _fn=fn_name: (
            f"{_fn} good det ({ctor}) {code_i()} {code_nxt(nxt)} "
            f"{cont_i()} {nr_i()} {hnext_pf()} {dk} {dk} {dk}"
        )
    elif placed and tag == "rbit":
        rd = f[-1]
        g_rhs = (f"{g_expr}.setIfInBounds {rd} "
                 f"(Reversal.Bit.result (Reversal.Rbit.operands {ctor}) (IsaWitness.Release.Export.KitL1.onGpr {g_expr}))")
        step = lambda _ok, nxt: (
            f"stepRbit good det ({ctor}) {code_i()} {code_nxt(nxt)} "
            f"{cont_i()} {nr_i()} {hnext_pf()} {dk} {dk}"
        )
    elif placed and tag == "rev16":
        sf, rn, rd = f
        shape = ".X16" if sf else ".W16"
        g_rhs = f"{g_expr}.setIfInBounds {rd} (Reversal.Byte.value {shape} {_bv(rn, 5)} (IsaWitness.Release.Export.KitL1.onGpr {g_expr}))"
        step = lambda _ok, nxt, _sh=shape: (
            f"stepRev16 good det ({ctor}) {code_i()} {code_nxt(nxt)} "
            f"{cont_i()} {nr_i()} {hnext_pf()} {dk} {dk} {_sh} rfl"
        )
    elif placed and tag == "andsImm":
        rn, rd = f[-2:]
        result = (f"(IsaWitness.Release.Export.KitL1.logicalImmG .LogicalOp_AND {_bv(rn, 5)} "
                  f"((LogicalImm.masks ({ctor} : MaskImmediate.Fields)).get {dk}).1 {g_expr})")
        g_rhs = f"{g_expr}.setIfInBounds {rd} (Sail.BitVec.zeroExtend {result} 64)"
        fl_rhs = f"LogicalImm.flags {result}"
        fl_some_out = True
        step = lambda _ok, nxt: (
            f"stepAndsImm good det ({ctor}) {code_i()} {code_nxt(nxt)} "
            f"{cont_i()} {nr_i()} {hnext_pf()} {dk} {dk} {dk} {dk} {dk}"
        )
    elif tag == "andImm":
        rn, rd = f[4], f[5]
        g_rhs = (
            f"{g_expr}.setIfInBounds {rd} "
            f"(Sail.BitVec.zeroExtend (IsaWitness.Release.Export.KitL1.logicalImmG .LogicalOp_AND {_bv(rn, 5)} "
            f"((LogicalImm.masks ({ctor} : MaskImmediate.Fields)).get {dk}).1 {g_expr}) 64)"
        )
        step = lambda _ok, nxt: (
            f"stepAndImm good det ({ctor}) {code_i()} {code_nxt(nxt)} "
            f"{cont_i()} {nr_i()} {hnext_pf()} {dk} {dk} {dk} {dk} {dk} {dk}"
        )
    elif tag in ("movz", "movk"):
        fn_name = "stepMovz" if tag == "movz" else "stepMovk"
        op_kind = ".MoveWideOp_Z" if tag == "movz" else ".MoveWideOp_K"
        rd = f[3]
        g_rhs = f"{g_expr}.setIfInBounds {rd} (IsaWitness.Release.Export.KitL1.moveWideG {op_kind} ({ctor} : MoveWide.Fields) {g_expr})"
        step = lambda _ok, nxt, _fn=fn_name: (
            f"{_fn} good det ({ctor}) {code_i()} {code_nxt(nxt)} "
            f"{cont_i()} {nr_i()} {hnext_pf()} {dk} {dk} {dk}"
        )
    elif tag in ("addExtend", "addsExtend", "subExtend", "subsExtend"):
        sub = tag in ("subExtend", "subsExtend")
        sets = tag in ("addsExtend", "subsExtend")
        form = {"addsExtend": "Adds", "subsExtend": "Subs", "addExtend": "Add", "subExtend": "Sub"}[tag]
        op = f"(AddSubExtend.{form}.operands ({ctor}))"
        value = f"(extendedValue {'true' if sub else 'false'} {op} {g_expr} {sp_expr})"
        rd = f[-1]
        if not sets and rd == 31:
            sp_rhs = f"{value}.1"
            fn_name = f"step{form}ExtendSp"
        else:
            g_rhs = f"{g_expr}.setIfInBounds {rd} {value}.1"
            fn_name = f"step{form}Extend" + ("" if sets else "Gpr")
        if sets:
            fl_rhs = f"{value}.2"
            fl_some_out = True
        step = lambda _ok, nxt: (
            f"{fn_name} good det ({ctor}) {code_i()} {code_nxt(nxt)} "
            f"{cont_i()} {nr_i()} {hnext_pf()} {dk} {dk} {dk}" + ("" if sets else f" {dk}")
        )
    elif tag in ("adrp", "adr"):
        rel = "Adrp" if tag == "adrp" else "Adr"
        page = "true" if tag == "adrp" else "false"
        g_rhs = (
            f"{g_expr}.setIfInBounds (AddressRelative.{rel}.operands ({ctor})).Rd.toNat "
            f"(IsaWitness.Release.Export.KitL1.addrRelU {page} (AddressRelative.{rel}.operands ({ctor})) (snapRegs {pc_i()} {g_expr} {sp_expr} 0#4))"
        )
        step = lambda _ok, nxt: (
            f"step{rel} good det ({ctor}) {code_i()} {code_nxt(nxt)} "
            f"{cont_i()} {nr_i()} {hnext_pf()} {dk} {dk}"
        )
    elif tag == "extr":
        rd = f[5]
        g_rhs = f"{g_expr}.setIfInBounds {rd} (extrVal (Extract.Extr.operands ({ctor})) {g_expr})"
        step = lambda _ok, nxt: (
            f"stepExtr good det ({ctor}) {code_i()} {code_nxt(nxt)} "
            f"{cont_i()} {nr_i()} {hnext_pf()} {dk} {dk} {dk}"
        )
    elif tag == "rev":
        sf, opc0, rn, rd = f
        shape = ".W32" if (sf == 0 and opc0 == 0) else (".X64" if (sf == 1 and opc0 == 1) else ".W16")
        g_rhs = f"{g_expr}.setIfInBounds {rd} (Reversal.Byte.value {shape} {_bv(rn, 5)} (IsaWitness.Release.Export.KitL1.onGpr {g_expr}))"
        step = lambda _ok, nxt, _sh=shape: (
            f"stepRev good det ({ctor}) {code_i()} {code_nxt(nxt)} "
            f"{cont_i()} {nr_i()} {hnext_pf()} {dk} {dk} {_sh} rfl"
        )
    elif placed and tag == "clz":
        g_rhs = f"{g_expr}.setIfInBounds {f[-1]} (IsaWitness.Release.Export.TwoRunClz.clzV {g_expr} {ctor})"
        step = lambda _ok, nxt: (
            f"stepClz good det ({ctor}) {code_i()} {code_nxt(nxt)} "
            f"{cont_i()} {nr_i()} {hnext_pf()} {dk} {dk}"
        )
    elif placed and tag in ("udiv", "sdiv"):
        form = "Divide." + tag.capitalize()
        value = f"Divide.value {str(tag == 'udiv').lower()}"
        g_rhs = f"{g_expr}.setIfInBounds {f[-1]} (CertiFFI.Card.Walk.{value} ({form}.operands {ctor}) {g_expr})"
        step = lambda _ok, nxt: (
            f"step{tag.capitalize()} good det ({ctor}) {code_i()} {code_nxt(nxt)} "
            f"{cont_i()} {nr_i()} {hnext_pf()} {dk} {dk}"
        )
    elif tag in ("madd", "umulh", "smulh", "msub", "umaddl", "smaddl"):
        fn_name = "step" + tag.capitalize()
        mod_name = "Multiply." + tag.capitalize()
        rd = f[-1]
        g_rhs = f"{g_expr}.setIfInBounds {rd} (mulVal ({mod_name}.op ({ctor})) ({mod_name}.operands ({ctor})) {g_expr})"
        step = lambda _ok, nxt, _fn=fn_name: (
            f"{_fn} good det ({ctor}) {code_i()} {code_nxt(nxt)} "
            f"{cont_i()} {nr_i()} {hnext_pf()} {dk} {dk}"
        )
    elif tag in ("bfm", "sbfm"):
        fn_name = "stepBfm" if tag == "bfm" else "stepSbfm"
        b1, b2 = ("false", "false") if tag == "bfm" else ("true", "true")
        rd = f[5]
        g_rhs = (
            f"{g_expr}.setIfInBounds {rd} "
            f"(IsaWitness.Release.Export.KitL1.bitfieldG {b1} {b2} ({ctor} : MaskImmediate.Fields) "
            f"((Bitfield.masks ({ctor} : MaskImmediate.Fields)).get {dk}).1 "
            f"((Bitfield.masks ({ctor} : MaskImmediate.Fields)).get {dk}).2 {g_expr})"
        )
        step = lambda _ok, nxt, _fn=fn_name: (
            f"{_fn} good det ({ctor}) {code_i()} {code_nxt(nxt)} "
            f"{cont_i()} {nr_i()} {hnext_pf()} {dk} {dk} {dk} {dk} {dk}"
        )
    elif tag in ("adc", "sbc"):
        assert fl_is_some, f"{tag} at {i} requires concrete flags"
        is_sub = "true" if tag == "sbc" else "false"
        fn_name = "stepSbc" if tag == "sbc" else "stepAdc"
        mod_name = "AddSubCarry.Sbc" if tag == "sbc" else "AddSubCarry.Adc"
        rd = f[3]
        g_rhs = (
            f"{g_expr}.setIfInBounds {rd} "
            f"(carryVal {is_sub} ({mod_name}.operands ({ctor})) {g_expr} (Sail.BitVec.extractLsb {fl_expr} 1 1)).1"
        )
        step = lambda _ok, nxt, _fn=fn_name: (
            f"{_fn} good det ({ctor}) {code_i()} {code_nxt(nxt)} "
            f"{cont_i()} {nr_i()} {hnext_pf()} {dk} {dk}"
        )
    elif tag in ("adcs", "sbcs"):
        assert fl_is_some, f"{tag} at {i} requires concrete flags"
        is_sub = "true" if tag == "sbcs" else "false"
        fn_name = "stepSbcs" if tag == "sbcs" else "stepAdcs"
        mod_name = "AddSubCarry.Sbcs" if tag == "sbcs" else "AddSubCarry.Adcs"
        rd = f[3]
        g_rhs = (
            f"{g_expr}.setIfInBounds {rd} "
            f"(carryVal {is_sub} ({mod_name}.operands ({ctor})) {g_expr} (Sail.BitVec.extractLsb {fl_expr} 1 1)).1"
        )
        fl_rhs = f"(carryVal {is_sub} ({mod_name}.operands ({ctor})) {g_expr} (Sail.BitVec.extractLsb {fl_expr} 1 1)).2"
        fl_some_out = True
        step = lambda _ok, nxt, _fn=fn_name: (
            f"{_fn} good det ({ctor}) {code_i()} {code_nxt(nxt)} "
            f"{cont_i()} {nr_i()} {hnext_pf()} {dk} {dk}"
        )
    elif tag in ("ccmpReg", "ccmpImm", "ccmnImm"):
        if not fl_is_some:
            raise ValueError(f"{tag} at {i} requires concrete flags")
        form = tag[0].upper() + tag[1:]
        immediate = "false" if tag == "ccmpReg" else "true"
        subtract = "false" if tag == "ccmnImm" else "true"
        fl_rhs = (
            f"compareU {immediate} {subtract} (Conditional.{form}.operands ({ctor})) "
            f"(snapRegs {pc_i()} {g_expr} {sp_expr} {fl_expr})"
        )
        fl_some_out = True
        step = lambda _ok, nxt: (
            f"step{form} good det ({ctor}) {code_i()} {code_nxt(nxt)} "
            f"{cont_i()} {nr_i()} {hnext_pf()} {dk} {dk}"
        )
    elif tag in ("csel", "csinc", "csinv", "csneg"):
        assert fl_is_some, f"{tag} at {i} requires concrete flags"
        cfg_map = {
            "csel": ("stepCsel", "Conditional.Csel", "false", "false"),
            "csinc": ("stepCsinc", "Conditional.Csinc", "true", "false"),
            "csinv": ("stepCsinv", "Conditional.Csinv", "false", "true"),
            "csneg": ("stepCsneg", "Conditional.Csneg", "true", "true"),
        }
        fn_name, mod_name, inc, invt = cfg_map[tag]
        g_rhs = (
            f"{g_expr}.setIfInBounds ({mod_name}.operands ({ctor})).Rd.toNat "
            f"(IsaWitness.Release.Export.KitL1.selectU {inc} {invt} ({mod_name}.operands ({ctor})) (snapRegs {pc_i()} {g_expr} {sp_expr} {fl_expr}))"
        )
        step = lambda _ok, nxt, _fn=fn_name: (
            f"{_fn} good det ({ctor}) {code_i()} {code_nxt(nxt)} "
            f"{cont_i()} {nr_i()} {hnext_pf()} {dk} {dk}"
        )
    elif tag == "ldp":
        sf, imm7, rt2, rn, rt = f
        if sf == 1:
            lo_v, hi_v = f"lo_{i}", f"hi_{i}"
            mem_params.extend([(lo_v, "BitVec 64"), (hi_v, "BitVec 64")])
            va_expr = f"(baseOf {g_expr} {sp_expr} {_bv(rn, 5)} + LoadStore.LdpOffset.offset ({ctor}))"
            ok_fields.append((f"hRead_{i}", f"ReadOK s₀ {V_expr} {va_expr} 16 (IsaWitness.Release.Export.SvebM1b.pair16 {lo_v} {hi_v})"))
            if rn == 31:
                ok_fields.append((f"hSp_{i}", f"stackOK {sp_expr} 31#5"))
            g_rhs = f"({g_expr}.setIfInBounds {rt} {lo_v}).setIfInBounds {rt2} {hi_v}"
            def _step_ldp(ok_acc, nxt, _rn=rn, _ctor=ctor):
                sp_arg = f"{ok_acc}.hSp_{i}" if _rn == 31 else "(fun h => by simp at h)"
                return (
                    f"stepLdpX good det ({_ctor}) {code_i()} {code_nxt(nxt)} "
                    f"{cont_i()} {nr_i()} {hnext_pf()} {dk} {dk} "
                    f"{dk} {dk} {dk} {dk} rfl {sp_arg} {ok_acc}.hRead_{i}"
                )
            step = _step_ldp
        else:
            lo_v, hi_v = f"lo_{i}", f"hi_{i}"
            mem_params.extend([(lo_v, "BitVec 32"), (hi_v, "BitVec 32")])
            va_expr = f"(baseOf {g_expr} {sp_expr} {_bv(rn, 5)} + LoadStore.LdpOffset.offset ({ctor}))"
            ok_fields.append((f"hRead_{i}", f"ReadOK s₀ {V_expr} {va_expr} 8 (Pair32.pair8 {lo_v} {hi_v})"))
            if rn == 31:
                ok_fields.append((f"hSp_{i}", f"stackOK {sp_expr} 31#5"))
            g_rhs = (
                f"({g_expr}.setIfInBounds {rt} (Sail.BitVec.zeroExtend {lo_v} 64)).setIfInBounds "
                f"{rt2} (Sail.BitVec.zeroExtend {hi_v} 64)"
            )
            def _step_ldpw(ok_acc, nxt, _rn=rn, _ctor=ctor):
                sp_arg = f"{ok_acc}.hSp_{i}" if _rn == 31 else "(fun h => by simp at h)"
                return (
                    f"stepLdpW good det ({_ctor}) {code_i()} {code_nxt(nxt)} "
                    f"{cont_i()} {nr_i()} {hnext_pf()} {dk} {dk} "
                    f"{dk} {dk} {dk} {dk} rfl {sp_arg} {ok_acc}.hRead_{i}"
                )
            step = _step_ldpw
    elif tag == "stp":
        sf, imm7, rt2, rn, rt = f
        nbytes = 16 if sf == 1 else 8
        al_bytes = 8 if sf == 1 else 4
        fn_name = "stepStpXHalf" if sf == 1 else "stepStpWHalf"
        le_fn = "IsaWitness.Release.Export.KitStp.stpLE" if sf == 1 else "IsaWitness.Release.Export.KitStp.stpLEW"
        bits = 64 if sf == 1 else 32
        va_expr = f"(baseOf {g_expr} {sp_expr} {_bv(rn, 5)} + LoadStore.StpOffset.offset ({ctor}))"
        ok_fields.append((f"hWr_{i}", f"WriteNormalOK E s₀ {va_expr} {nbytes}"))
        ok_fields.append((f"hAl_{i}", f"Mem.Store.isAligned {va_expr} {al_bytes} = true"))
        if rn == 31:
            ok_fields.append((f"hSp_{i}", f"stackOK {sp_expr} 31#5"))
        V_rhs = (
            f"patch {V_expr} {va_expr} {nbytes} (fun j => "
            f"({le_fn} (IsaWitness.Forms.Impl.LdstKit.storeData {bits} {_bv(rt, 5)} (IsaWitness.Release.Export.KitL1.onGpr {g_expr})) "
            f"(IsaWitness.Forms.Impl.LdstKit.storeData {bits} {_bv(rt2, 5)} (IsaWitness.Release.Export.KitL1.onGpr {g_expr}))).extractLsb' (8 * j) 8)"
        )
        def _step_stp(ok_acc, nxt, _rn=rn, _ctor=ctor, _fn=fn_name):
            sp_arg = f"{ok_acc}.hSp_{i}" if _rn == 31 else "(fun h => by simp at h)"
            return (
                f"{_fn} good det ({_ctor}) {code_i()} {code_nxt(nxt)} "
                f"{cont_i()} {nr_i()} {hnext_pf()} {dk} {dk} "
                f"{dk} {dk} rfl {sp_arg} {ok_acc}.hWr_{i} {ok_acc}.hAl_{i}"
            )
        step = _step_stp
    elif tag == "stpPre":
        sf, imm7, rt2, rn, rt = f
        assert sf == 1 and rn == 31
        va_expr = f"({sp_expr} + LoadStore.StpPre.offset ({ctor}))"
        ok_fields.append((f"hSp_{i}", f"({sp_expr} != ArmFull.Functions.Align_bits {sp_expr} 16) = false"))
        ok_fields.append((f"hWr_{i}", f"WriteOK E s₀ {va_expr} 16"))
        ok_fields.append((f"hAl_{i}", f"Mem.Store.isAligned {va_expr} 16 = true"))
        sp_rhs = va_expr
        V_rhs = (
            f"patch {V_expr} {va_expr} 16 (fun j => "
            f"(IsaWitness.Release.Export.KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 {_bv(rt, 5)} (IsaWitness.Release.Export.KitL1.onGpr {g_expr})) "
            f"(IsaWitness.Forms.Impl.LdstKit.storeData 64 {_bv(rt2, 5)} (IsaWitness.Release.Export.KitL1.onGpr {g_expr}))).extractLsb' (8 * j) 8)"
        )
        fl_rhs = "none"
        fl_some_out = False
        step = lambda ok_acc, nxt, _ctor=ctor: (
            f"stepStpPre good det ({_ctor}) {code_i()} {code_nxt(nxt)} "
            f"{cont_i()} {nr_i()} {hnext_pf()} {dk} {dk} "
            f"{dk} {dk} rfl rfl {ok_acc}.hSp_{i} {ok_acc}.hWr_{i} {ok_acc}.hAl_{i}"
        )
    elif tag == "stpPost":
        sf, imm7, rt2, rn, rt = f
        assert sf == 1
        va_expr = f"(baseOf {g_expr} {sp_expr} {_bv(rn, 5)})"
        if rn == 31:
            ok_fields.append((f"hSp_{i}", f"stackOK {sp_expr} {_bv(rn, 5)}"))
            sp_rhs = f"{va_expr} + LoadStore.StpPost.offset ({ctor})"
        else:
            g_rhs = f"{g_expr}.setIfInBounds {rn} ({va_expr} + LoadStore.StpPost.offset ({ctor}))"
        ok_fields.append((f"hWr_{i}", f"WriteNormalOK E s₀ {va_expr} 16"))
        ok_fields.append((f"hAl_{i}", f"Mem.Store.isAligned {va_expr} 8 = true"))
        V_rhs = (
            f"patch {V_expr} {va_expr} 16 (fun j => "
            f"(IsaWitness.Release.Export.KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 {_bv(rt, 5)} (IsaWitness.Release.Export.KitL1.onGpr {g_expr})) "
            f"(IsaWitness.Forms.Impl.LdstKit.storeData 64 {_bv(rt2, 5)} (IsaWitness.Release.Export.KitL1.onGpr {g_expr}))).extractLsb' (8 * j) 8)"
        )
        step = lambda ok_acc, nxt, _ctor=ctor, _rn=rn: (
            f"stepStpPost good det ({_ctor}) {code_i()} {code_nxt(nxt)} "
            f"{cont_i()} {nr_i()} {hnext_pf()} {dk} {dk} "
            f"{dk} {dk} rfl "
            + (f"{ok_acc}.hSp_{i}" if _rn == 31 else "(fun h => by cases h)")
            + f" {ok_acc}.hWr_{i} {ok_acc}.hAl_{i}"
        )
    elif tag == "nop":
        step = lambda _ok, nxt: (
            f"stepNop good det {code_i()} {code_nxt(nxt)} {dk} {hnext_pf()} {dk}"
        )
    elif tag == "bti":
        step = lambda _ok, nxt: (
            f"stepBti good det ({ctor}) {code_i()} {code_nxt(nxt)} {dk} {hnext_pf()} {dk} {dk}"
        )
    elif tag == "sb":
        is_sys_step = True
        ok_fields.append((f"hFeatSb_{i}", "featureAt s₀.regs .FEAT_SB = true"))
        step = lambda ok_acc, nxt: (
            f"stepSbSys good det {code_i()} {code_nxt(nxt)} (by decide) {hnext_pf()} {dk} {dk} {ok_acc}.hFeatSb_{i}"
        )
    elif tag == "mrs":
        o0, op1, crn, crm, op2, rt = f
        assert (o0, op1, crn, crm, op2) == (1, 3, 4, 2, 5)
        is_sys_step = True
        if rt < 31:
            g_rhs = f"{g_expr}.setIfInBounds {rt} (0#39 +++ {dit_expr} +++ 0#24)"
        step = lambda ok_acc, nxt, _rt=rt: (
            f"stepMrsDitSys good det {_bv(_rt, 5)} {code_i()} {code_nxt(nxt)} (by decide) {hnext_pf()} {dk} {dk}"
        )
    elif tag == "msrImm":
        op1, crm, op2 = f
        is_sys_step = True
        if (op1, op2) == (3, 2):
            ok_fields.append((f"hFeatDit_{i}", "featureAt s₀.regs .FEAT_DIT = true"))
            dit_rhs = f"Sail.BitVec.access {_bv(crm, 4)} 0"
            step = lambda ok_acc, nxt, _crm=crm: (
                f"stepMsrImmDitSys good det {_bv(_crm, 4)} {code_i()} {code_nxt(nxt)} (by decide) {hnext_pf()} {dk} {dk} {ok_acc}.hFeatDit_{i}"
            )
        elif (op1, op2) == (3, 1):
            ok_fields.append((f"hFeatSsbs_{i}", "featureAt s₀.regs .FEAT_SSBS = true"))
            ssbs_rhs = f"Sail.BitVec.access {_bv(crm, 4)} 0"
            step = lambda ok_acc, nxt, _crm=crm: (
                f"stepMsrImmSsbsSys good det {_bv(_crm, 4)} {code_i()} {code_nxt(nxt)} (by decide) {hnext_pf()} {dk} {dk} {ok_acc}.hFeatSsbs_{i}"
            )
        else:
            raise NotImplementedError(f"msrImm {f}")
    elif tag == "msr":
        o0, op1, crn, crm, op2, rt = f
        assert (o0, op1, crn, crm, op2) == (1, 3, 4, 2, 5)
        is_sys_step = True
        dit_rhs = f"BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access (IsaWitness.Release.Export.KitL1.rd64G {_bv(rt, 5)} {g_expr}) 24])"
        step = lambda ok_acc, nxt, _rt=rt: (
            f"stepMsrDitSys good det {_bv(_rt, 5)} {code_i()} {code_nxt(nxt)} (by decide) {hnext_pf()} {dk} {dk}"
        )
    elif tag == "ldpPost":
        sf, imm7, rt2, rn, rt = f
        assert sf == 1 and rn == 31
        lo_v, hi_v = f"lo_{i}", f"hi_{i}"
        mem_params.extend([(lo_v, "BitVec 64"), (hi_v, "BitVec 64")])
        ok_fields.append((f"hSp_{i}", f"({sp_expr} != ArmFull.Functions.Align_bits {sp_expr} 16) = false"))
        ok_fields.append((f"hRead_{i}", f"ReadOK s₀ {V_expr} {sp_expr} 16 (IsaWitness.Release.Export.SvebM1b.pair16 {lo_v} {hi_v})"))
        g_rhs = f"({g_expr}.setIfInBounds {rt} {lo_v}).setIfInBounds {rt2} {hi_v}"
        sp_rhs = f"{sp_expr} + LoadStore.LdpPost.offset ({ctor})"
        # A system epilogue can expose the final NZCV through the register restore.
        step_name = "stepLdpPostFlags" if sys_block else "stepLdpPost"
        if not sys_block:
            fl_rhs = "none"
            fl_some_out = False
        step = lambda ok_acc, nxt, _ctor=ctor: (
            f"{step_name} good det ({_ctor}) {code_i()} {code_nxt(nxt)} "
            f"{cont_i()} {nr_i()} {hnext_pf()} {dk} {dk} "
            f"{dk} {dk} {dk} rfl {dk} {dk} {ok_acc}.hSp_{i} {ok_acc}.hRead_{i}"
        )
    elif tag in ("ldrU", "ldur") or tag in OFFSET_LOADS:
        rn, rt = f[-2:]
        signed = tag in SIGNED_OFFSETS
        offset_read = tag in OFFSET_LOADS
        if offset_read:
            mod_name = "LoadStore." + OFFSET_LOADS[tag]
            fn_name = "stepOffsetLoad"
        else:
            mod_name = "LoadStore.LdrImmU" if tag == "ldrU" else "LoadStore.Ldur"
            fn_name = "stepLdrU" if tag == "ldrU" else "stepLdur"
        d_v = f"d_{i}"
        d_ty = f"BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes ({mod_name}.dsz ({ctor})) * 8)"
        mem_params.append((d_v, d_ty))
        va_expr = f"(baseOf {g_expr} {sp_expr} {_bv(rn, 5)} + {mod_name}.offset ({ctor}))"
        n_expr = f"(IsaWitness.Forms.Impl.LdstKit.dbytes ({mod_name}.dsz ({ctor})))"
        ok_fields.append((f"hRead_{i}", f"ReadOK s₀ {V_expr} {va_expr} {n_expr} {d_v}"))
        byte = tag in ("ldrsbU", "ldursb", "ldurb")
        if not byte:
            ok_fields.append((f"hAl_{i}", f"Mem.Store.isAligned {va_expr} {n_expr} = true"))
        if rn == 31:
            ok_fields.append((f"hSp_{i}", f"stackOK {sp_expr} 31#5"))
        g_rhs = (
            f"{g_expr}.setIfInBounds {rt} "
            f"(IsaWitness.Forms.Impl.LdstKit.loadVal ({mod_name}.dsz ({ctor})) ({mod_name}.regsz ({ctor})) "
            f"{'true' if signed else 'false'} (Sail.BitVec.castWidth {d_v}))"
        )
        def _step_ldr(ok_acc, nxt, _rn=rn, _ctor=ctor, _fn=fn_name, _dv=d_v):
            if _rn == 31:
                sp_arg = f"{ok_acc}.hSp_{i}"
            elif offset_read:
                sp_arg = f"(fun h => by change {_rn} = 31 at h; contradiction)"
            else:
                sp_arg = "(fun h => by simp at h)"
            align = ("(IsaWitness.Release.Export.Walk.Table.alignedByte _)"
                     if byte else f"{ok_acc}.hAl_{i}")
            operand = f"({_ctor})"
            if offset_read:
                operand = f"(OffsetRead.{tag} ({_ctor}))"
            rt_arg = "" if offset_read else f"{dk} "
            return (
                f"{_fn} good det {operand} {_dv} {code_i()} {code_nxt(nxt)} "
                f"{cont_i()} {nr_i()} {hnext_pf()} {dk} {dk} "
                f"{rt_arg}rfl {sp_arg} (by unfold Table.Width; decide) {ok_acc}.hRead_{i} {align}"
            )
        step = _step_ldr
    elif tag in ("strU", "stur"):
        sf, imm, rn, rt = f
        mod_name = "LoadStore.StrImmU" if tag == "strU" else "LoadStore.Stur"
        fn_name = "stepStrU" if tag == "strU" else "stepStur"
        va_expr = f"(baseOf {g_expr} {sp_expr} {_bv(rn, 5)} + {mod_name}.offset ({ctor}))"
        n_expr = f"(IsaWitness.Forms.Impl.LdstKit.dbytes ({mod_name}.dsz ({ctor})))"
        ok_fields.append((f"hWr_{i}", f"WriteOK E s₀ {va_expr} {n_expr}"))
        ok_fields.append((f"hAl_{i}", f"Mem.Store.isAligned {va_expr} {n_expr} = true"))
        if rn == 31:
            ok_fields.append((f"hSp_{i}", f"stackOK {sp_expr} 31#5"))
        V_rhs = (
            f"patch {V_expr} {va_expr} {n_expr} (fun j => "
            f"(Sail.BitVec.castWidth (m := {n_expr} * 8) "
            f"(IsaWitness.Forms.Impl.LdstKit.storeData ({mod_name}.dsz ({ctor})) {_bv(rt, 5)} (IsaWitness.Release.Export.KitL1.onGpr {g_expr}))).extractLsb' (8 * j) 8)"
        )
        def _step_str(ok_acc, nxt, _rn=rn, _ctor=ctor, _fn=fn_name):
            sp_arg = f"{ok_acc}.hSp_{i}" if _rn == 31 else "(fun h => by simp at h)"
            return (
                f"{_fn} good det ({_ctor}) {code_i()} {code_nxt(nxt)} "
                f"{cont_i()} {nr_i()} {hnext_pf()} {dk} {dk} "
                f"rfl {sp_arg} (by unfold Table.Width; decide) {ok_acc}.hWr_{i} {ok_acc}.hAl_{i}"
            )
        step = _step_str
    elif tag == "ldrPost":
        sf, imm9, rn, rt = f
        d_v = f"d_{i}"
        d_ty = f"BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrImmPost.dsz ({ctor})) * 8)"
        mem_params.append((d_v, d_ty))
        va_expr = f"(baseOf {g_expr} {sp_expr} {_bv(rn, 5)})"
        n_expr = f"(IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrImmPost.dsz ({ctor})))"
        ok_fields.append((f"hRead_{i}", f"ReadOK s₀ {V_expr} {va_expr} {n_expr} {d_v}"))
        if rn == 31:
            ok_fields.append((f"hSp_{i}", f"stackOK {sp_expr} 31#5"))
        val_expr = (
            f"(IsaWitness.Forms.Impl.LdstKit.loadVal (LoadStore.LdrImmPost.dsz ({ctor})) "
            f"(LoadStore.LdrImmPost.regsz ({ctor})) false (Sail.BitVec.castWidth {d_v}))"
        )
        upd_addr = f"({va_expr} + LoadStore.LdrImmPost.offset ({ctor}))"
        if rn == 31:
            g_rhs = f"{g_expr}.setIfInBounds {rt} {val_expr}"
            sp_rhs = upd_addr
        else:
            g_rhs = f"({g_expr}.setIfInBounds {rt} {val_expr}).setIfInBounds {rn} {upd_addr}"
        def _step_ldrpost(ok_acc, nxt, _rn=rn, _ctor=ctor, _dv=d_v):
            sp_arg = f"{ok_acc}.hSp_{i}" if _rn == 31 else "(fun h => by simp at h)"
            return (
                f"stepLdrPostNormal good det ({_ctor}) {_dv} {code_i()} {code_nxt(nxt)} "
                f"{cont_i()} {nr_i()} {hnext_pf()} {dk} {dk} "
                f"{dk} rfl {sp_arg} (by unfold Table.Width; decide) {ok_acc}.hRead_{i}"
            )
        step = _step_ldrpost
    elif tag == "strPost":
        sf, imm9, rn, rt = f
        va_expr = f"(baseOf {g_expr} {sp_expr} {_bv(rn, 5)})"
        n_expr = f"(IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.StrImmPost.dsz ({ctor})))"
        ok_fields.append((f"hWr_{i}", f"WriteOK E s₀ {va_expr} {n_expr}"))
        ok_fields.append((f"hAl_{i}", f"Mem.Store.isAligned {va_expr} {n_expr} = true"))
        if rn == 31:
            ok_fields.append((f"hSp_{i}", f"stackOK {sp_expr} 31#5"))
        upd_addr = f"({va_expr} + LoadStore.StrImmPost.offset ({ctor}))"
        if rn == 31:
            sp_rhs = upd_addr
        else:
            g_rhs = f"{g_expr}.setIfInBounds {rn} {upd_addr}"
        V_rhs = (
            f"patch {V_expr} {va_expr} {n_expr} (fun j => "
            f"(Sail.BitVec.castWidth (m := {n_expr} * 8) "
            f"(IsaWitness.Forms.Impl.LdstKit.storeData (LoadStore.StrImmPost.dsz ({ctor})) {_bv(rt, 5)} (IsaWitness.Release.Export.KitL1.onGpr {g_expr}))).extractLsb' (8 * j) 8)"
        )
        def _step_strpost(ok_acc, nxt, _rn=rn, _ctor=ctor):
            sp_arg = f"{ok_acc}.hSp_{i}" if _rn == 31 else "(fun h => by simp at h)"
            return (
                f"stepStrPost good det ({_ctor}) {code_i()} {code_nxt(nxt)} "
                f"{cont_i()} {nr_i()} {hnext_pf()} {dk} {dk} "
                f"{dk} rfl {sp_arg} (by unfold Table.Width; decide) {ok_acc}.hWr_{i} {ok_acc}.hAl_{i}"
            )
        step = _step_strpost
    elif tag == "movn":
        rd = f[3]
        g_rhs = f"{g_expr}.setIfInBounds {rd} (IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_N ({ctor}) {g_expr})"
        step = lambda ok_acc, nxt: (
            f"stepMovn good det ({ctor}) {code_i()} {code_nxt(nxt)} "
            f"{cont_i()} {nr_i()} {hnext_pf()} {dk} {dk} {dk}"
        )
    elif tag == "ubfm":
        rd = f[5]
        g_rhs = (
            f"{g_expr}.setIfInBounds {rd} "
            f"(IsaWitness.Release.Export.KitL1.bitfieldG false true ({ctor}) "
            f"((Bitfield.masks ({ctor})).get (by decide +kernel)).1 "
            f"((Bitfield.masks ({ctor})).get (by decide +kernel)).2 {g_expr})"
        )
        step = lambda ok_acc, nxt: (
            f"stepUbfm good det ({ctor}) {code_i()} {code_nxt(nxt)} "
            f"{cont_i()} {nr_i()} {hnext_pf()} {dk} {dk} {dk} {dk} {dk}"
        )
    elif tag in ("orrImm", "eorImm"):
        rn, rd = f[4], f[5]
        op_kind = ".LogicalOp_ORR" if tag == "orrImm" else ".LogicalOp_EOR"
        fn_name = "stepOrrImm" if tag == "orrImm" else "stepEorImm"
        g_rhs = (
            f"{g_expr}.setIfInBounds {rd} "
            f"(Sail.BitVec.zeroExtend (IsaWitness.Release.Export.KitL1.logicalImmG {op_kind} {_bv(rn, 5)} "
            f"((LogicalImm.masks ({ctor})).get (by decide +kernel)).1 {g_expr}) 64)"
        )
        step = lambda ok_acc, nxt, _fn=fn_name: (
            f"{_fn} good det ({ctor}) {code_i()} {code_nxt(nxt)} "
            f"{cont_i()} {nr_i()} {hnext_pf()} {dk} {dk} {dk} {dk} {dk} {dk}"
        )
    elif tag in ("andsShift", "bicsShift"):
        form, inv = ("Bics", "true") if tag == "bicsShift" else ("Ands", "false")
        rd = f[5]
        res_expr = f"(LogicalShift.result .LogicalOp_AND {inv} (LogicalShift.{form}.operands ({ctor})) (IsaWitness.Release.Export.KitL1.onGpr {g_expr}))"
        g_rhs = f"{g_expr}.setIfInBounds {rd} {res_expr}.1"
        fl_rhs = f"{res_expr}.2"
        fl_some_out = True
        step = lambda ok_acc, nxt: (
            f"step{form}Shift good det ({ctor}) {code_i()} {code_nxt(nxt)} "
            f"{cont_i()} {nr_i()} {hnext_pf()} {dk} {dk} {dk}"
        )
    elif tag in ("lslv", "lsrv", "asrv", "rorv"):
        form = tag.capitalize()
        shift = tag[:3].upper()
        rd = f[3]
        g_rhs = (
            f"{g_expr}.setIfInBounds {rd} "
            f"(VariableShift.result .ShiftType_{shift} (VariableShift.{form}.operands ({ctor})) (IsaWitness.Release.Export.KitL1.onGpr {g_expr}))"
        )
        step = lambda ok_acc, nxt: (
            f"step{form} good det ({ctor}) {code_i()} {code_nxt(nxt)} "
            f"{cont_i()} {nr_i()} {hnext_pf()} {dk} {dk}"
        )
    elif tag in INDEXED_TRANSFERS:
        rm, opt, _, rn, rt = f[-5:]
        load = tag in INDEXED_LOADS
        signed = "true" if tag in INDEXED_SIGNED else "false"
        byte = tag in ("ldrbReg", "ldrsbReg", "strbReg")
        form = tag[0].upper() + tag[1:]
        # Read the index from the incoming GPRs even when Rt aliases Rn or Rm.
        offset = f"indexOffset {_bv(rm, 5)} {_bv(opt, 3)} (LoadStore.{form}.shiftOf ({ctor})) {g_expr}"
        va = f"(baseOf {g_expr} {sp_expr} {_bv(rn, 5)} + {offset})"
        dsz = f"(LoadStore.{form}.dsz ({ctor}))"
        size = f"(IsaWitness.Forms.Impl.LdstKit.dbytes {dsz})"
        if load:
            mem_params.append((f"d_{i}", f"BitVec ({size} * 8)"))
            ok_fields.append((f"hRead_{i}", f"ReadOK s₀ {V_expr} {va} {size} d_{i}"))
            g_rhs = (
                f"{g_expr}.setIfInBounds {rt} (IsaWitness.Forms.Impl.LdstKit.loadVal {dsz} "
                f"(LoadStore.{form}.regsz ({ctor})) {signed} (Sail.BitVec.castWidth d_{i}))"
            )
        else:
            ok_fields.append((f"hWr_{i}", f"WriteOK E s₀ {va} {size}"))
            V_rhs = (
                f"patch {V_expr} {va} {size} (fun j => (Sail.BitVec.castWidth (m := {size} * 8) "
                f"(IsaWitness.Forms.Impl.LdstKit.storeData {dsz} {_bv(rt, 5)} (IsaWitness.Release.Export.KitL1.onGpr {g_expr})))"
                f".extractLsb' (8 * j) 8)"
            )
        if rn == 31:
            ok_fields.append((f"hSp_{i}", f"stackOK {sp_expr} 31#5"))
        if not byte:
            ok_fields.append((f"hAl_{i}", f"Mem.Store.isAligned {va} {size} = true"))

        def _step_indexed(ok_acc, nxt):
            sp = f"{ok_acc}.hSp_{i}" if rn == 31 else f"(fun h => by change {rn} = 31 at h; contradiction)"
            args = f"{dk} {sp} rfl"
            if not byte:
                args += f" (by unfold Table.Width; decide) {ok_acc}.hAl_{i}"
            if load:
                fn = "stepIndexedLoad"
                operands = f"(IndexedRead.{tag} ({ctor})) d_{i}"
                if byte:
                    args += " (by unfold Table.Width; decide) (IsaWitness.Release.Export.Walk.Table.alignedByte _)"
                args += f" {ok_acc}.hRead_{i}"
            else:
                fn = "stepStrbRegExt" if byte else f"step{form}"
                operands = f"({ctor})"
                args += f" {ok_acc}.hWr_{i}"
            return (
                f"{fn} good det {operands} {code_i()} {code_nxt(nxt)} "
                f"{cont_i()} {nr_i()} {hnext_pf()} {dk} {dk} {args}"
            )
        step = _step_indexed
    elif tag == "ldrbU":
        imm12, rn, rt = f
        d_v = f"d_{i}"
        d_ty = f"BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrbImmU.dsz ({ctor})) * 8)"
        mem_params.append((d_v, d_ty))
        va_expr = f"(baseOf {g_expr} {sp_expr} {_bv(rn, 5)} + LoadStore.LdrbImmU.offset ({ctor}))"
        n_expr = f"(IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrbImmU.dsz ({ctor})))"
        ok_fields.append((f"hRead_{i}", f"ReadOK s₀ {V_expr} {va_expr} {n_expr} {d_v}"))
        if rn == 31:
            ok_fields.append((f"hSp_{i}", f"stackOK {sp_expr} 31#5"))
        g_rhs = (
            f"{g_expr}.setIfInBounds {rt} "
            f"(IsaWitness.Forms.Impl.LdstKit.loadVal (LoadStore.LdrbImmU.dsz ({ctor})) "
            f"(LoadStore.LdrbImmU.regsz ({ctor})) false (Sail.BitVec.castWidth {d_v}))"
        )
        def _step_ldrbu(ok_acc, nxt, _rn=rn, _ctor=ctor, _dv=d_v):
            sp_arg = f"{ok_acc}.hSp_{i}" if _rn == 31 else "(fun h => by simp at h)"
            return (
                f"stepLdrbU good det ({_ctor}) {_dv} {code_i()} {code_nxt(nxt)} "
                f"{cont_i()} {nr_i()} {hnext_pf()} {dk} {dk} {dk} rfl {sp_arg} {ok_acc}.hRead_{i}"
            )
        step = _step_ldrbu
    elif tag in ("strbU", "sturb", "sturh"):
        _, rn, rt = f
        form = {"strbU": "StrbImmU", "sturb": "Sturb", "sturh": "Sturh"}[tag]
        fn = "step" + tag[0].upper() + tag[1:]
        half = tag == "sturh"
        va_expr = f"(baseOf {g_expr} {sp_expr} {_bv(rn, 5)} + LoadStore.{form}.offset ({ctor}))"
        n_expr = f"(IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.{form}.dsz ({ctor})))"
        ok_fields.append((f"hWr_{i}", f"WriteOK E s₀ {va_expr} {n_expr}"))
        if rn == 31:
            ok_fields.append((f"hSp_{i}", f"stackOK {sp_expr} 31#5"))
        V_rhs = (
            f"patch {V_expr} {va_expr} {n_expr} (fun j => "
            f"(Sail.BitVec.castWidth (m := {n_expr} * 8) "
            f"(IsaWitness.Forms.Impl.LdstKit.storeData (LoadStore.{form}.dsz ({ctor})) {_bv(rt, 5)} (IsaWitness.Release.Export.KitL1.onGpr {g_expr}))).extractLsb' (8 * j) 8)"
        )
        if half:
            ok_fields.append((f"hAl_{i}", f"Mem.Store.isAligned {va_expr} {n_expr} = true"))
        def _step_strbu(ok_acc, nxt, _rn=rn, _ctor=ctor):
            sp_arg = f"{ok_acc}.hSp_{i}" if _rn == 31 else "(fun h => by simp at h)"
            width = "(by unfold Table.Width; decide) " if half else ""
            align = f" {ok_acc}.hAl_{i}" if half else ""
            return (
                f"{fn} good det ({_ctor}) {code_i()} {code_nxt(nxt)} "
                f"{cont_i()} {nr_i()} {hnext_pf()} {dk} {dk} rfl {sp_arg} {width}{ok_acc}.hWr_{i}{align}"
            )
        step = _step_strbu
    elif tag in POST_LOADS:
        bits, form, sign = POST_LOADS[tag]
        half = bits > 8
        imm9, rn, rt = f[-3:]
        d_v = f"d_{i}"
        d_ty = f"BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes {bits} * 8)"
        mem_params.append((d_v, d_ty))
        va_expr = f"(baseOf {g_expr} {sp_expr} {_bv(rn, 5)})"
        n_expr = f"(IsaWitness.Forms.Impl.LdstKit.dbytes {bits})"
        ok_fields.append((f"hRead_{i}", f"ReadOK s₀ {V_expr} {va_expr} {n_expr} {d_v}"))
        if rn == 31:
            ok_fields.append((f"hSp_{i}", f"stackOK {sp_expr} 31#5"))
        regsz = f"(LoadStore.{form}ImmPost.regsz ({ctor}))" if sign else "32"
        val_expr = (f"(IsaWitness.Forms.Impl.LdstKit.loadVal {bits} {regsz} {str(sign).lower()} "
                    f"(Sail.BitVec.castWidth {d_v}))")
        upd_addr = f"({va_expr} + LoadStore.{form}ImmPost.offset ({ctor}))"
        if rn == 31:
            g_rhs = f"{g_expr}.setIfInBounds {rt} {val_expr}"
            sp_rhs = upd_addr
        else:
            g_rhs = f"({g_expr}.setIfInBounds {rt} {val_expr}).setIfInBounds {rn} {upd_addr}"
        if half:
            ok_fields.append((f"hAl_{i}", f"Mem.Store.isAligned {va_expr} {n_expr} = true"))

        def _step_load_post(ok_acc, nxt, _rn=rn, _ctor=ctor, _dv=d_v):
            sp_arg = f"{ok_acc}.hSp_{i}" if _rn == 31 else "(fun h => by simp at h)"
            proof = f"{dk} {ok_acc}.hRead_{i} {ok_acc}.hAl_{i}" if half else f"{ok_acc}.hRead_{i}"
            return (
                f"step{form}Post good det ({_ctor}) {_dv} {code_i()} {code_nxt(nxt)} "
                f"{cont_i()} {nr_i()} {hnext_pf()} {dk} {dk} {dk} rfl {sp_arg} {proof}"
            )
        step = _step_load_post
    elif tag == "strbPost":
        imm9, rn, rt = f
        va_expr = f"(baseOf {g_expr} {sp_expr} {_bv(rn, 5)})"
        n_expr = "(IsaWitness.Forms.Impl.LdstKit.dbytes 8)"
        ok_fields.append((f"hWr_{i}", f"WriteOK E s₀ {va_expr} {n_expr}"))
        if rn == 31:
            ok_fields.append((f"hSp_{i}", f"stackOK {sp_expr} 31#5"))
        upd_addr = f"({va_expr} + LoadStore.StrbImmPost.offset ({ctor}))"
        if rn == 31:
            sp_rhs = upd_addr
        else:
            g_rhs = f"{g_expr}.setIfInBounds {rn} {upd_addr}"
        V_rhs = (
            f"patch {V_expr} {va_expr} {n_expr} (fun j => "
            f"(Sail.BitVec.castWidth (m := {n_expr} * 8) "
            f"(IsaWitness.Forms.Impl.LdstKit.storeData 8 {_bv(rt, 5)} (IsaWitness.Release.Export.KitL1.onGpr {g_expr}))).extractLsb' (8 * j) 8)"
        )
        def _step_strbpost(ok_acc, nxt, _rn=rn, _ctor=ctor):
            sp_arg = f"{ok_acc}.hSp_{i}" if _rn == 31 else "(fun h => by simp at h)"
            return (
                f"stepStrbPost good det ({_ctor}) {code_i()} {code_nxt(nxt)} "
                f"{cont_i()} {nr_i()} {hnext_pf()} {dk} {dk} {dk} rfl {sp_arg} {ok_acc}.hWr_{i}"
            )
        step = _step_strbpost
    elif tag in BLOCK_END_TAGS:
        if tag == "condBranch":
            assert fl_is_some, f"condBranch at {i} requires concrete flags"
        step = None
    else:
        raise NotImplementedError(f"Unsupported op tag '{tag}' at index {i}")

    return {
        "mem_params": mem_params,
        "ok_fields": ok_fields,
        "g_rhs": g_rhs,
        "sp_rhs": sp_rhs,
        "fl_rhs": fl_rhs,
        "V_rhs": V_rhs,
        "dit_rhs": dit_rhs,
        "ssbs_rhs": ssbs_rhs,
        "is_sys_step": is_sys_step,
        "fl_is_some_out": fl_some_out,
        "step": step,
    }


def render_blocks(cfg: EmitConfig, span: Span, pc: int, rows, *, segments=None, records=None, snapshot_fields=None,
                  segment_body=False, body_only=False, segments_only=False, snapshot_steps=None) -> str:
    """Emit `<Fn>Blocks.lean`: per-basic-block `Region.Contract` + O(1)-AST symbolic state transformers."""
    if _missing_branch_target(rows):
        raise ValueError("register branch requires both successors in the listing")
    blocks = split_basic_blocks(rows)
    all_idxs = [i for blk in blocks for i in range(blk.start, blk.end)]
    uses_opstepsys = any(rows[i].tag in OPSTEPSYS_TAGS for i in all_idxs)
    has_sys_ops = any(rows[i].tag in SYS_BLOCK_TAGS for i in all_idxs)
    # NOP proves HINT #0 directly, so it needs no family-wide NonRaiserWord.
    non_sys_idxs = [i for i in all_idxs if rows[i].tag not in SYS_BLOCK_TAGS and rows[i].tag != "nop"]
    imports = [
        cfg.import_prefix + "." + span.name,
        "CertiFFI.Card.Walk.OpStepSys" if uses_opstepsys else "CertiFFI.Card.Walk.OpStepMem",
    ]
    if any(rows[i].tag in REGISTER_BRANCH_TAGS - {"cbz"} for i in all_idxs):
        imports.append("CertiFFI.Card.Walk.OpStepBranch")
    if any(rows[i].tag in ("ccmpReg", "ccmpImm", "ccmnImm") for i in all_idxs):
        imports.append("CertiFFI.Card.Walk.OpStepCompare")
    if any(rows[i].tag == "nop" for i in all_idxs):
        imports.append("CertiFFI.Card.Walk.OpStepNop")
    if any(rows[i].tag in ("adr", "addExtend", "addsExtend", "subExtend", "subsExtend", "umaddl", "smaddl", "msub") for i in all_idxs):
        imports.append("CertiFFI.Card.Walk.OpStepScalar")
    if any(rows[i].tag in OFFSET_LOADS or POST_LOADS.get(rows[i].tag, (0, 0, False))[2] for i in all_idxs):
        imports.append("CertiFFI.Card.Walk.OpStepSigned")
    if any(rows[i].tag in INDEXED_TRANSFERS or rows[i].tag in ("sturb", "sturh") for i in all_idxs):
        imports.append("CertiFFI.Card.Walk.OpStepIndexed")
    body = [
        f"open {cfg.ns}.{span.name}",
        "open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep",
        "open CertiFFI.Card.Rules.Release.Export",
        "open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView",
        "open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms",
        "set_option linter.unusedVariables false",
        "",
        "def pcAt (base : BitVec 64) (i : Nat) : BitVec 64 := base + entry + BitVec.ofNat 64 (4 * i)",
        f"abbrev blockIndices : List Nat := {all_idxs}",
        (
            "def CodeAt (E : Env) (base : BitVec 64) : Prop := "
            "(∀ i ∈ blockIndices, E.code (pcAt base i) (words i)) ∧ "
            "(∀ i < count, ∃ w, E.code (pcAt base i) w)"
            if any(r.tag == "bl" for r in rows)
            else "def CodeAt (E : Env) (base : BitVec 64) : Prop := ∀ i < count, E.code (pcAt base i) (words i)"
        ),
        "",
        *(
            [
                f"abbrev nonSysIndices : List Nat := {non_sys_idxs}",
                "private theorem all_word_ok :",
                "    nonSysIndices.all (fun i => wordContinuesOk (words i) && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (words i)) = true := by",
                "  decide +kernel",
                "",
            ]
            if len(non_sys_idxs) != len(all_idxs)
            else [
                "private theorem all_word_ok :",
                "    blockIndices.all (fun i => wordContinuesOk (words i) && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (words i)) = true := by",
                "  decide +kernel",
                "",
            ]
        ),
    ]

    has_bl = any(r.tag == "bl" for r in rows)
    for blk in blocks:
        k = blk.idx
        is_sys_blk = any(rows[i].tag in SYS_BLOCK_TAGS for i in range(blk.start, blk.end))
        concrete_fl = _needs_concrete_entry_flags(rows, blk.start, blk.end)
        fl_ty = "BitVec 4" if concrete_fl else "Option (BitVec 4)"
        fl_init_term = "(some fl)" if concrete_fl else "fl"

        body_end = blk.end - 1 if blk.kind in BLOCK_END_TAGS else blk.end

        # First pass: collect all mem_params so every per-step def shares a uniform signature.
        g_cur, sp_cur, fl_cur, fl_some, V_cur = "g", "sp", "fl", concrete_fl, "V"
        dit_cur, ssbs_cur = "dit", "ssbs"
        all_mem_params: List[Tuple[str, str]] = []
        raw_steps = []
        for i in range(blk.start, body_end):
            info = _emit_step_info(
                k, i, rows[i], g_cur, sp_cur, fl_cur, fl_some, V_cur,
                has_bl=has_bl, dit_expr=dit_cur, ssbs_expr=ssbs_cur, has_msr_imm=False, sys_block=is_sys_blk,
            )
            all_mem_params.extend(info["mem_params"])
            raw_steps.append((i, info))
            if info["g_rhs"] is not None:
                g_cur = f"b{k}_g_{i+1}"
            if info["sp_rhs"] is not None:
                sp_cur = f"b{k}_sp_{i+1}"
            if info["fl_rhs"] is not None:
                fl_cur = "none" if info["fl_rhs"] == "none" else f"b{k}_fl_{i+1}"
            fl_some = info["fl_is_some_out"]
            if info["V_rhs"] is not None:
                V_cur = f"b{k}_V_{i+1}"
            if info["dit_rhs"] is not None:
                dit_cur = f"b{k}_dit_{i+1}"
            if info["ssbs_rhs"] is not None:
                ssbs_cur = f"b{k}_ssbs_{i+1}"

        mem_binders = "".join(f" ({n} : {t})" for n, t in all_mem_params)
        mem_args = "".join(f" {n}" for n, _ in all_mem_params)
        if is_sys_blk:
            base_binders = f"(base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64) (fl : {fl_ty}) (dit ssbs : BitVec 1) (V : Bytes){mem_binders}"
            base_args = f"base g sp fl dit ssbs V{mem_args}"
        else:
            base_binders = f"(base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64) (fl : {fl_ty}) (V : Bytes){mem_binders}"
            base_args = f"base g sp fl V{mem_args}"

        # Second pass: emit named O(1) defs with full application arguments!
        g_expr, sp_expr, fl_expr, fl_some, V_expr = "g", "sp", "fl", concrete_fl, "V"
        dit_expr, ssbs_expr = "dit", "ssbs"
        steps_info = []
        ok_fields_all: List[Tuple[str, str]] = []
        for i in range(blk.start, body_end):
            fl_pre = f"(some {fl_expr})" if (fl_some and fl_expr != "none") else fl_expr
            pre_state = (g_expr, sp_expr, fl_pre, dit_expr, ssbs_expr, V_expr) if is_sys_blk else (g_expr, sp_expr, fl_pre, V_expr)
            info = _emit_step_info(
                k, i, rows[i], g_expr, sp_expr, fl_expr, fl_some, V_expr,
                has_bl=has_bl, dit_expr=dit_expr, ssbs_expr=ssbs_expr, has_msr_imm=False, sys_block=is_sys_blk,
            )
            ok_fields_all.extend(info["ok_fields"])
            if info["g_rhs"] is not None:
                body.append(f"def b{k}_g_{i+1} {base_binders} : Vector (BitVec 64) 31 :=\n  {info['g_rhs']}")
                g_expr = f"(b{k}_g_{i+1} {base_args})"
            if info["sp_rhs"] is not None:
                body.append(f"def b{k}_sp_{i+1} {base_binders} : BitVec 64 :=\n  {info['sp_rhs']}")
                sp_expr = f"(b{k}_sp_{i+1} {base_args})"
            if info["fl_rhs"] is not None:
                if info["fl_rhs"] == "none":
                    fl_expr = "none"
                else:
                    body.append(f"def b{k}_fl_{i+1} {base_binders} : BitVec 4 :=\n  {info['fl_rhs']}")
                    fl_expr = f"(b{k}_fl_{i+1} {base_args})"
            fl_some = info["fl_is_some_out"]
            if info["V_rhs"] is not None:
                body.append(f"def b{k}_V_{i+1} {base_binders} : Bytes :=\n  {info['V_rhs']}")
                V_expr = f"(b{k}_V_{i+1} {base_args})"
            if info["dit_rhs"] is not None:
                body.append(f"def b{k}_dit_{i+1} {base_binders} : BitVec 1 :=\n  {info['dit_rhs']}")
                dit_expr = f"(b{k}_dit_{i+1} {base_args})"
            if info["ssbs_rhs"] is not None:
                body.append(f"def b{k}_ssbs_{i+1} {base_binders} : BitVec 1 :=\n  {info['ssbs_rhs']}")
                ssbs_expr = f"(b{k}_ssbs_{i+1} {base_args})"
            fl_post = f"(some {fl_expr})" if (fl_some and fl_expr != "none") else fl_expr
            post_state = (g_expr, sp_expr, fl_post, dit_expr, ssbs_expr, V_expr) if is_sys_blk else (g_expr, sp_expr, fl_post, V_expr)
            steps_info.append((i, info, pre_state, post_state))

        body.append("")
        fl_ret_term = "none" if blk.kind in REGISTER_BRANCH_TAGS or blk.kind == "jump" else (f"(some {fl_expr})" if (fl_some and fl_expr != "none") else fl_expr)
        if is_sys_blk:
            body.extend([
                f"/-- Symbolic post-state of system basic block {k} (`[{blk.start} .. {body_end})`). -/",
                f"def block{k}_out {base_binders} : SysSnap :=",
                f"  ⟨{g_expr}, {sp_expr}, {fl_ret_term}, {dit_expr}, {ssbs_expr}, {V_expr}⟩",
                "",
            ])
        else:
            body.extend([
                f"/-- Symbolic post-state of basic block {k} (`[{blk.start} .. {body_end})`). -/",
                f"def block{k}_out {base_binders} : StateSnap :=",
                f"  ⟨{g_expr}, {sp_expr}, {fl_ret_term}, {V_expr}⟩",
                "",
            ])

        if snapshot_steps is not None and not is_sys_blk:
            snapshot_steps[k] = tuple(steps_info)
        if snapshot_fields is not None and not is_sys_blk:
            snapshot_fields[k] = (dict(ok_fields_all), tuple(all_mem_params))
        if records is not None and is_sys_blk:
            from .record_segments import ordinary_runs, render_segment
            for run in ordinary_runs(steps_info):
                start, end = run[0][0], run[-1][0] + 1
                records[f"{span.name}Record{k}At{start}.lean"] = render_segment(
                    span.name, k, start, end, base_binders, base_args,
                    dict(ok_fields_all), rows, has_bl, rollout=True, anchored=True, mixed=run,
                    segments_only=segments_only,
                )
        elif records is not None and (not segments_only or body_end > blk.start):
            from .record_segments import render_segment
            records[f"{span.name}Record{k}.lean"] = render_segment(
                span.name, k, blk.start, body_end, base_binders, base_args,
                dict(ok_fields_all), rows, has_bl, rollout=True, concrete_fl=concrete_fl,
                # All blocks in a system listing use the same entry anchor
                # and restrict ordinary steps to nonSysIndices.
                segment_body=(segment_body or segments_only) and not has_sys_ops,
                segments_only=segments_only,
                body_only=body_only and not has_sys_ops, anchored=has_sys_ops,
            )

        if segments is not None:
            from .record_segments import render_segment
            segments[f"{span.name}Seg{k}.lean"] = render_segment(
                span.name, k, blk.start, body_end, base_binders, base_args,
                dict(ok_fields_all), rows, has_bl,
            )

        # Structure Block{k}Ok with O(1) named fields
        body.extend([
            f"/-- Memory side-conditions for basic block {k} (`[{blk.start} .. {body_end})`), stated purely on `(E, s₀, g, sp, V)`. -/",
            f"structure Block{k}Ok (E : Env) (s₀ : State) {base_binders} : Prop where",
        ])
        if ok_fields_all:
            for fn, prop in ok_fields_all:
                body.append(f"  {fn} : {prop}")
        else:
            body.append("  trivial : True := trivial")
        body.append("")

        c_ty = "Region.SysContract" if is_sys_blk else "Contract"
        c_seq = "Region.SysContract.seq" if is_sys_blk else "Contract.seq"

        def _fmt_st(st) -> str:
            if is_sys_blk:
                return f"(atSysState s₀ {st[0]} {st[1]} {st[2]} {st[3]} {st[4]} {st[5]})"
            return f"(atState s₀ {st[0]} {st[1]} {st[2]} {st[3]})"

        def _fmt_term(info, i: int) -> str:
            raw = info["step"]("hOk", i + 1)
            if is_sys_blk and not info["is_sys_step"]:
                return f"toSysContract ({raw})"
            if c_ty == "Timed 1":
                op, args = raw.split(" ", 1)
                return f"{op}Timed {args}"
            return raw

        def _emit_steps(chunk) -> List[str]:
            lines: List[str] = []
            prev_c: Optional[str] = None
            for idx_s, (i, info, pre_st, post_st) in enumerate(chunk):
                term = _fmt_term(info, i)
                sname = f"s_{idx_s}"
                cname = f"c_{idx_s}"
                lines.append(
                    f"  have {sname} : {c_ty} E (pcAt base {i}) (pcAt base {i+1}) "
                    f"{_fmt_st(pre_st)} {_fmt_st(post_st)} := {term}"
                )
                if prev_c is None:
                    prev_c = sname
                else:
                    lines.append(f"  have {cname} := {c_seq} {prev_c} {sname}")
                    prev_c = cname
            assert prev_c is not None
            lines.append(f"  exact {prev_c}")
            return lines

        timed_ops = {
            "stepMadd", "stepUmulh", "stepAndsShift", "stepBicsShift", "stepBfm", "stepBic", "stepEorImm",
            "stepEorReg", "stepExtr", "stepLsrv", "stepOrrImm", "stepAdrp", "stepLdpPost",
            "stepStpPre", "stepLdpW", "stepStpWHalf", "stepLdrPostNormal", "stepLdrbPost", "stepLdrhPost",
            "stepLdrsbPost", "stepLdrshPost", "stepLdrswPost",
            "stepCcmpReg", "stepCcmpImm", "stepCcmnImm",
            "stepNop", "stepAdr", "stepMsub", "stepUmaddl", "stepSmaddl",
            "stepAddExtendGpr", "stepAddExtendSp", "stepSubExtendGpr", "stepSubExtendSp", "stepSubsExtend", "stepAddsExtend",
            "stepIndexedLoad", "stepStrbRegExt", "stepStrhReg", "stepStrReg", "stepSturb", "stepSturh", "stepLdrbU", "stepLdur", "stepStpPost", "stepStrPost", "stepStrbPost",
            "stepLdpX", "stepOrr", "stepSubsImm", "stepCsinc",
            "stepMovk", "stepAddsShift", "stepSbc", "stepSbfm",
            "stepMovz", "stepAddsImm", "stepUbfm",
            "stepSubsShift", "stepOrn", "stepCsinv", "stepMovn",
            "stepAndImm", "stepSubShift", "stepSubGpr", "stepAndReg", "stepStpXHalf",
            "stepAdc", "stepAdcs", "stepAddShift", "stepAddGpr",
            "stepCsel", "stepRev", "stepSbcs",
            "stepOffsetLoad", "stepLdrU", "stepStrU", "stepStrbU", "stepAddSp", "stepSubSp",
        }
        supported = bool(steps_info) and all(
            _fmt_term(info, i).split()[0] in timed_ops for i, info, _, _ in steps_info
        )
        SEG_LIMIT = 24
        # Segment proofs, not the state index. Each segment proves exactly
        # one cycle at any of its indices. prefixOfSteps then joins arbitrary
        # prefixes, including those straddling one or more segment boundaries.
        timed = supported and not is_sys_blk
        n = len(steps_info)
        if timed:
            c_ty = "Timed 1"
            state = f"block{k}State s₀ {base_args}"
            initial = _fmt_st(steps_info[0][2])
            pc = f"(fun i => pcAt base ({blk.start} + i))"
            params = [
                f"    {base_binders}",
                f"    (hCode : CodeAt E base) (hOk : Block{k}Ok E s₀ {base_args})",
            ]
            bind = "(E : Env) (good : E.Safe) (det : CodeDet E.code) (s₀ : State)"
            args = f"E good det s₀ {base_args} hCode hOk"
            # Bound the depth of the Nat matcher and its Lean equation lemmas.
            # Each part uses one-based local indices. Zero and out-of-range
            # indices still select the initial state via the default arm.
            state_limit = 128
            cases = []
            for off in range(0, n, state_limit):
                chunk = steps_info[off:off + state_limit]
                name = f"block{k}State"
                if n > state_limit:
                    name += f"Part{off}"
                    call = f"{name} s₀ {base_args} (i - {off})"
                    stop = off + len(chunk)
                    cases.append(f"if i ≤ {stop} then {call} else" if stop < n else call)
                body.append(f"def {name} (s₀ : State) {base_binders} : Nat → State → Prop")
                for j, (_, _, _, post) in enumerate(chunk, 1):
                    body.append(f"  | {j} => {_fmt_st(post)}")
                body.extend([f"  | _ => {initial}", ""])
            if cases:
                body.append(f"def block{k}State (s₀ : State) {base_binders} (i : Nat) : State → Prop :=")
                body.extend("  " + case for case in cases)
                body.append("")
            dispatch = []
            for off in range(0, n, SEG_LIMIT):
                stop = min(off + SEG_LIMIT, n)
                name = f"block{k}_step{off}"
                body.extend([
                    f"private theorem {name} {bind}", *params,
                    f"    (i : Nat) (lo : {off} ≤ i) (hi : i < {stop}) :",
                    f"    Timed 1 E (pcAt base ({blk.start} + i)) (pcAt base ({blk.start} + (i+1)))",
                    f"      ({state} i) ({state} (i+1)) := by",
                ])
                for j in range(off, stop):
                    i, info, pre, post = steps_info[j]
                    body.extend([
                        f"  by_cases h{j} : i = {j}",
                        f"  · subst i",
                        f"    exact (show Timed 1 E (pcAt base {i}) (pcAt base {i+1})",
                        f"      {_fmt_st(pre)} {_fmt_st(post)} from {_fmt_term(info, i)})",
                    ])
                body.extend(["  omega", ""])
                dispatch.extend([
                    f"  by_cases h{stop} : i < {stop}",
                    f"  · exact {name} {args} i (by omega) h{stop}",
                ])
            # Keep the named post-state for returnRun and other callers that
            # infer a StateSnap. A branch body ends before the branch itself.
            endpoint = (f"(atSnap s₀ (block{k}_out {base_args}))" if blk.kind == "fall"
                        else _fmt_st(steps_info[-1][3]))
            body.extend([
                f"theorem block{k}Prefix {bind}", *params,
                f"    (j : Nat) (hj : 0 < j) (hb : j ≤ {n}) :",
                f"    Timed j E (pcAt base {blk.start}) (pcAt base ({blk.start} + j))",
                f"      {initial} ({state} j) := by",
                f"  refine Timed.prefixOfSteps {pc} ({state}) ?_ j hb",
                "  intro i hi", *dispatch, "  omega", "",
                f"theorem block{k}Timed {bind}", *params[:-1], params[-1] + " :",
                f"    Timed {n} E (pcAt base {blk.start}) (pcAt base {body_end})",
                f"      {initial} {endpoint} :=",
                f"  block{k}Prefix {args} {n} (by decide) (by decide)", "",
            ])
            c_ty = "Contract"
        seg_calls: Optional[List[str]] = None
        if not timed and len(steps_info) > SEG_LIMIT:
            seg_calls = []
            for seg_idx, off in enumerate(range(0, len(steps_info), SEG_LIMIT)):
                chunk = steps_info[off:off + SEG_LIMIT]
                i0, _, pre0, _ = chunk[0]
                i1, _, _, post1 = chunk[-1]
                seg_name = f"block{k}_seg{seg_idx}"
                body.extend([
                    f"private theorem {seg_name} (E : Env) (good : E.Safe) (det : CodeDet E.code) (s₀ : State)",
                    f"    {base_binders}",
                    f"    (hCode : CodeAt E base) (hOk : Block{k}Ok E s₀ {base_args}) :",
                    f"    {c_ty} E (pcAt base {i0}) (pcAt base {i1 + 1})",
                    f"      {_fmt_st(pre0)}",
                    f"      {_fmt_st(post1)} := by",
                    *_emit_steps(chunk),
                    "",
                ])
                seg_calls.append(f"{seg_name} E good det s₀ {base_args} hCode hOk")

        def _emit_chain(final_step_code: Optional[str] = None) -> List[str]:
            if timed:
                proof = f"Timed.forget (block{k}Timed {args})"
                if final_step_code is not None:
                    proof = f"Contract.seq ({proof}) ({final_step_code})"
                return [f"  exact {proof}"]
            if seg_calls is not None:
                lines: List[str] = []
                prev_c: Optional[str] = None
                for idx_s, call in enumerate(seg_calls):
                    cname = f"c_{idx_s}"
                    if prev_c is None:
                        lines.append(f"  have {cname} := {call}")
                    else:
                        lines.append(f"  have {cname} := {c_seq} {prev_c} ({call})")
                    prev_c = cname
                if final_step_code is not None:
                    lines.append(f"  exact {c_seq} {prev_c} ({final_step_code})")
                else:
                    lines.append(f"  exact {prev_c}")
                return lines
            lines = []
            prev_c = None
            for idx_s, (i, info, pre_st, post_st) in enumerate(steps_info):
                term = _fmt_term(info, i)
                sname = f"s_{idx_s}"
                cname = f"c_{idx_s}"
                lines.append(
                    f"  have {sname} : {c_ty} E (pcAt base {i}) (pcAt base {i+1}) "
                    f"{_fmt_st(pre_st)} {_fmt_st(post_st)} := {term}"
                )
                if prev_c is None:
                    prev_c = sname
                else:
                    lines.append(f"  have {cname} := {c_seq} {prev_c} {sname}")
                    prev_c = cname
            if final_step_code is not None:
                if prev_c is None:
                    lines.append(f"  exact {final_step_code}")
                else:
                    lines.append(f"  exact {c_seq} {prev_c} ({final_step_code})")
            else:
                assert prev_c is not None
                lines.append(f"  exact {prev_c}")
            return lines

        if blk.kind == "fall":
            if is_sys_blk:
                body.extend([
                    f"/-- Machine-side `Region.SysContract` for straight-line system basic block {k} (`[{blk.start} .. {blk.end})`). -/",
                    f"theorem block{k} (E : Env) (good : E.Safe) (det : CodeDet E.code) (s₀ : State)",
                    f"    {base_binders}",
                    f"    (hCode : CodeAt E base) (hOk : Block{k}Ok E s₀ {base_args}) :",
                    f"    Region.SysContract E (pcAt base {blk.start}) (pcAt base {blk.end})",
                    f"      (atSysState s₀ g sp {fl_init_term} dit ssbs V) (atSysSnap s₀ (block{k}_out {base_args})) := by",
                    *_emit_chain(),
                    "",
                ])
            else:
                body.extend([
                    f"/-- Machine-side contract for straight-line block {k}. -/",
                    f"theorem block{k} (E : Env) (good : E.Safe) (det : CodeDet E.code) (s₀ : State)",
                    f"    {base_binders}",
                    f"    (hCode : CodeAt E base) (hOk : Block{k}Ok E s₀ {base_args}) :",
                    f"    Contract E (pcAt base {blk.start}) (pcAt base {blk.end})",
                    f"      (atState s₀ g sp {fl_init_term} V) (atSnap s₀ (block{k}_out {base_args})) := by",
                    *_emit_chain(), "",
                ])
        elif blk.kind == "jump":
            assert blk.branch_target is not None
            bi = blk.end - 1
            brow = rows[bi]
            imm26 = brow.fields[0]
            tgt = blk.branch_target
            j_step = (
                f"stepJump good det {_bv(imm26, 26)} {'(hCode.1 ' + str(bi) + ' (by decide))' if has_bl else '(hCode ' + str(bi) + ' (by decide))'} {'(hCode.2 ' + str(tgt) + ' (by decide)).choose_spec' if has_bl else '(hCode ' + str(tgt) + ' (by decide))'} "
                f"(continues_of_all all_word_ok {bi} (by decide)) (nonRaiser_of_all all_word_ok {bi} (by decide)) "
                f"(by decide +kernel) (by decide +kernel) hLow "
                f"(by simp only [pcAt]; exact jump_taken_eq base entry {bi} {tgt} {_bv(imm26, 26)} (by decide))"
            )
            body.extend([
                f"/-- Machine-side `Region.Contract` for block {k} (`[{blk.start} .. {bi}]`) jumping unconditionally to `{tgt}`. -/",
                f"theorem block{k} (E : Env) (good : E.Safe) (det : CodeDet E.code) (s₀ : State)",
                f"    {base_binders}",
                f"    (hCode : CodeAt E base) (hOk : Block{k}Ok E s₀ {base_args})",
                f"    (hLow : (Table.destination (pcAt base {bi}) {_bv(imm26, 26)}).toNat < 2 ^ 55) :",
                f"    Contract E (pcAt base {blk.start}) (pcAt base {tgt})",
                f"      (atState s₀ g sp {fl_init_term} V) (atSnap s₀ (block{k}_out {base_args})) := by",
                *_emit_chain(j_step),
                "",
            ])
        elif blk.kind in REGISTER_BRANCH_TAGS:
            assert blk.branch_target is not None
            bi = blk.end - 1
            brow = rows[bi]
            bctor = _fields_ctor(brow)
            tag = blk.kind
            field = f"({bctor} : Branch.{tag.upper()}.Fields)"
            if tag in ("tbz", "tbnz"):
                imm, target_eq = "imm14", "tbz_taken_eq"
                cond = f"tbzIsZero {field}.b5 {field}.b40 {field}.Rt {g_expr}"
            else:
                imm, target_eq = "imm19", "cbz_taken_eq"
                cond = f"cbzIsZero {field}.sf {field}.Rt {g_expr}"
            if tag in ("cbnz", "tbnz"):
                cond = f"(!{cond})"
            tgt = blk.branch_target
            fall = blk.end
            for suffix, dest, cond_bool in [("taken", tgt, "true"), ("fall", fall, "false")]:
                br_pf = (
                    f"(by rw [hCond]; simp only [↓reduceIte, pcAt]; exact {target_eq} base entry {bi} {dest} _ (by decide))"
                    if suffix == "taken"
                    else "(by rw [hCond]; simp only [Bool.false_eq_true, ↓reduceIte, pcAt]; bv_omega)"
                )
                br_step = (
                    f"step{tag.capitalize()} good det ({bctor}) {'(hCode.1 ' + str(bi) + ' (by decide))' if has_bl else '(hCode ' + str(bi) + ' (by decide))'} {'(hCode.2 ' + str(dest) + ' (by decide)).choose_spec' if has_bl else '(hCode ' + str(dest) + ' (by decide))'} "
                    f"(continues_of_all all_word_ok {bi} (by decide)) (nonRaiser_of_all all_word_ok {bi} (by decide)) "
                    f"(by decide +kernel) (by decide +kernel) hLow "
                    + br_pf
                )
                body.extend([
                    f"/-- Machine-side `Region.Contract` for block {k} (`[{blk.start} .. {bi}]`) taking the `{tag}` `{suffix}` branch to `{dest}`. -/",
                    f"theorem block{k}_{suffix} (E : Env) (good : E.Safe) (det : CodeDet E.code) (s₀ : State)",
                    f"    {base_binders}",
                    f"    (hCode : CodeAt E base) (hOk : Block{k}Ok E s₀ {base_args})",
                    f"    (hLow : (Table.destination (pcAt base {bi}) {field}.{imm}).toNat < 2 ^ 55)",
                    f"    (hCond : {cond} = {cond_bool}) :",
                    f"    Contract E (pcAt base {blk.start}) (pcAt base {dest})",
                    f"      (atState s₀ g sp {fl_init_term} V) (atSnap s₀ (block{k}_out {base_args})) := by",
                    *_emit_chain(br_step),
                    "",
                ])
        else:
            assert blk.kind == "condBranch" and blk.branch_target is not None
            bi = blk.end - 1
            brow = rows[bi]
            bctor = _fields_ctor(brow)
            cond_val = brow.fields[1]
            tgt = blk.branch_target
            fall = blk.end
            assert fl_some, f"condBranch block {k} must have concrete flags at branch {bi}"

            for suffix, dest, cond_bool in [("taken", tgt, "true"), ("fall", fall, "false")]:
                br_pf = f"(by rw [hCond]; simp only [↓reduceIte, pcAt]; exact bcond_taken_eq base entry {bi} {dest} _ (by decide))" if suffix == "taken" else "(by rw [hCond]; simp only [Bool.false_eq_true, ↓reduceIte, pcAt]; bv_omega)"
                br_step = (
                    f"stepBcond good det ({bctor}) {'(hCode.1 ' + str(bi) + ' (by decide))' if has_bl else '(hCode ' + str(bi) + ' (by decide))'} {'(hCode.2 ' + str(dest) + ' (by decide)).choose_spec' if has_bl else '(hCode ' + str(dest) + ' (by decide))'} "
                    f"(continues_of_all all_word_ok {bi} (by decide)) (nonRaiser_of_all all_word_ok {bi} (by decide)) "
                    f"(by decide +kernel) (by decide +kernel) hLow "
                    + br_pf
                )
                body.extend([
                    f"/-- Machine-side `Region.Contract` for block {k} (`[{blk.start} .. {bi}]`) taking the `{suffix}` branch to `{dest}`. -/",
                    f"theorem block{k}_{suffix} (E : Env) (good : E.Safe) (det : CodeDet E.code) (s₀ : State)",
                    f"    {base_binders}",
                    f"    (hCode : CodeAt E base) (hOk : Block{k}Ok E s₀ {base_args})",
                    f"    (hLow : (Table.destination (pcAt base {bi}) ({bctor} : Branch.BCond.Fields).imm19).toNat < 2 ^ 55)",
                    f"    (hCond : condHolds ({bctor} : Branch.BCond.Fields).cond {fl_expr} = {cond_bool}) :",
                    f"    Contract E (pcAt base {blk.start}) (pcAt base {dest})",
                    f"      (atState s₀ g sp {fl_init_term} V) (atSnap s₀ (block{k}_out {base_args})) := by",
                    *_emit_chain(br_step),
                    "",
                ])

    return module(cfg.ns, span.name + "Blocks", imports, "\n".join(body))
