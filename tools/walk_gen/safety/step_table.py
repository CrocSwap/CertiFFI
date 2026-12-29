# SPDX-License-Identifier: Apache-2.0
"""Instruction effects and OpStep families keyed by Listing.Op constructor.

Indices address the decoder's field tuple. GPR 31 denotes zero unless
explicitly SP. Memory lanes and writeback come from the addressing mode.
"""
from dataclasses import dataclass
from types import MappingProxyType


@dataclass(frozen=True)
class Entry:
    rules: tuple
    sources: tuple
    destination: int | None
    flags_in: bool
    flags_out: bool
    mode: str
    sp_source: int | None
    sp_dest: bool

    def reads(self, row, mem):
        if self.mode == "sign":
            return frozenset({30, 31})
        f = row.fields
        regs = {f[i] for i in self.sources} - {31}
        if self.sp_source is not None:
            regs.add(f[self.sp_source])
        if self.mode == "memory":
            rn, _, lanes, offset, _ = mem
            regs.add(rn)
            if offset is None and f[-5] != 31:
                regs.add(f[-5])
            if row.tag.startswith("st"):
                regs.update(set(lanes) - {31})
        return frozenset(regs)

    def writes(self, row, mem, preserved=()):
        if self.mode == "call":
            return (frozenset(range(32)) - set(preserved)) | {30}
        if self.mode == "sign":
            return frozenset({30})
        if self.mode == "memory":
            rn, _, lanes, _, wb = mem
            regs = set(lanes) - {31} if row.tag.startswith("ld") else set()
            if wb is not None:
                regs.add(rn)
            return frozenset(regs)
        if self.destination is None:
            return frozenset()
        rd = row.fields[self.destination]
        return frozenset({rd} if self.sp_dest or rd != 31 else ())


def _entries():
    entries = {}

    def add(names, sources=(), dest=-1, *, flags="", mode="scalar",
            sp=None, sp_dest=False, rules=None):
        for tag in names.split():
            if tag in entries:
                raise ValueError(f"duplicate instruction {tag}")
            names_for_rule = rules or tag[0].upper() + tag[1:]
            entries[tag] = Entry(tuple("step" + r for r in names_for_rule.split()),
                                 sources, dest, "r" in flags, "w" in flags,
                                 mode, sp, sp_dest)

    add("movz movn adr adrp")
    add("movk", (-1,))
    add("addImm", dest=1, sp=2, sp_dest=True, rules="AddGpr AddSp")
    add("subImm", dest=1, sp=2, sp_dest=True, rules="SubGpr SubSp")
    add("addsImm subsImm", dest=1, sp=2, flags="w")
    add("addExtend", (1,), sp=4, sp_dest=True, rules="AddExtend AddExtendGpr AddExtendSp")
    add("subExtend", (1,), sp=4, sp_dest=True, rules="SubExtendGpr SubExtendSp")
    add("addsExtend subsExtend", (1,), sp=4, flags="w")
    add("addShift subShift bic orn orr extr", (2, 4))
    add("andShift", (2, 4), rules="AndReg")
    add("eorShift", (2, 4), rules="EorReg")
    add("eonShift", (2, 4), rules="EonReg")
    add("addsShift subsShift andsShift bicsShift", (2, 4), flags="w")
    add("andsImm", (-2,), flags="w")
    add("sbfm ubfm rev rbit rev16 clz", (-2,))
    add("bfm", (-2, -1))
    add("andImm orrImm eorImm", (-2,), sp_dest=True)
    add("madd msub smaddl umaddl", (-4, -3, -2))
    add("umulh smulh udiv sdiv lslv lsrv asrv rorv", (-3, -2))
    add("adc sbc", (-3, -2), flags="r")
    add("adcs sbcs", (-3, -2), flags="rw")
    add("csinc csneg csel csinv", (1, 3), flags="r")
    add("ccmpReg", (1, 3), None, flags="rw", mode="compare")
    add("ccmpImm ccmnImm", (3,), None, flags="rw", mode="compare")
    add("nop bti", dest=None, mode="nop")
    # The return address in X30 is signed or checked with SP and the kernel's key.
    add("paciasp autiasp", dest=None, mode="sign")
    add("ret cbz cbnz tbz tbnz", (-1,), None, mode="control")
    add("condBranch", dest=None, flags="r", mode="control", rules="Bcond")
    add("jump", dest=None, mode="control")
    add("bl", dest=None, mode="call", flags="w", rules="Bl BlCall")
    add("mrs", mode="system", rules="MrsDitSys")
    add("msr", (-1,), None, mode="system", rules="MsrDitSys")
    add("msrImm", dest=None, mode="system", rules="MsrImmDitSys MsrImmSsbsSys")
    add("sb", dest=None, mode="system", rules="SbSys")

    def memory(tags, rules=None):
        add(tags, dest=None, mode="memory", rules=rules)

    memory("ldp", "LdpW LdpX")
    memory("stp", "StpW StpX StpWHalf StpXHalf")
    memory("ldpPost", "LdpPost LdpPostFlags")
    memory("stpPost stpPre ldur stur sturb sturh strPost strPre ldrbPost ldrhPost strbPost")
    memory("ldpPre ldrPre ldrbPre ldrhPre strbPre strhPre strhPost")
    memory("ldrsbPost ldrshPost ldrswPost")
    memory("ldrPost", "LdrPost LdrPostNormal")
    memory("ldrU", "LdrU LdrUNormal")
    memory("strU ldrhU strhU ldrbU strbU strReg strhReg")
    memory("ldrReg", "LdrReg IndexedLoad")
    memory("ldrbReg", "LdrbReg LdrbRegExt IndexedLoad")
    memory("strbReg", "StrbReg StrbRegExt")
    memory("ldrhReg ldrsbReg ldrshReg ldrswReg", "IndexedLoad")
    memory("ldrsbU ldrshU ldrswU ldursb ldursh ldursw ldurb ldurh", "OffsetLoad")
    return MappingProxyType(entries)


TABLE = _entries()
