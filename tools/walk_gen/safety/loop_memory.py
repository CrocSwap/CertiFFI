# SPDX-License-Identifier: Apache-2.0
"""One recorded scalar memory step. No loop or instruction-order assumptions."""
from ..emit_block import LOOSE_INDEXED, LOOSE_LOADS, LOOSE_STORES, OFFSET_LOADS, SIGNED_OFFSETS
from .transfer import memory
from .loop_skeleton import Unsupported
from . import word_checks


INDEX_LOAD = frozenset(("ldrhReg", "ldrsbReg", "ldrshReg", "ldrswReg"))
INDEX_STORE = frozenset(("strhReg", "strReg"))
EXTENDED = INDEX_LOAD | INDEX_STORE
SIGNED_POST = frozenset(("ldrsbPost", "ldrshPost", "ldrswPost"))
SIGNED = frozenset(SIGNED_OFFSETS) | {"ldrsbReg", "ldrshReg", "ldrswReg"} | SIGNED_POST
EXTENDS = ("extends an element with its sign. Loops of this form support only loads that extend with zeros, even if the "
           "model extends with the sign. In C this comes from a signed element type, for example int8_t")
# The array fold accepts LDRSB, LDRSH and LDRSW that advance the pointer (R3, D3781).
EXTENDS_FOLD = ("extends an element with its sign, and the load does not advance the pointer. A loop of this form "
                "supports such a load only if it also advances the pointer (post-index). In C this comes from a "
                "signed element type, for example int8_t")
# A signed load that moves the pointer before it reads (pre-index) decodes nowhere.
EXTENDS_PRE = ("extends an element with its sign and moves the pointer before it reads (pre-index). This form is not "
               "supported. A sum or a search over the same elements is supported if the load advances the pointer "
               "after it reads (post-index). In C this comes from a signed element type, for example int8_t")
SUPPORTED = EXTENDED | SIGNED | frozenset(OFFSET_LOADS) | {"sturb", "sturh"} | frozenset(("ldrbReg", "strbReg", "ldrbPost", "ldrhPost", "strbPost", "ldrbU", "strbU",
                       "ldrhU", "strhU", "ldrU", "strU", "ldur", "stur", "ldrReg", "ldrPost", "strPost", "strPre",
                       "ldrPre", "ldrbPre", "ldrhPre", "strbPre", "strhPre", "strhPost"))
# The common prologue and epilogue of a function that saves only its return address.
LINK = {"strPre": (1, 496, 31, 30), "ldrPost": (1, 16, 31, 30)}
# Only for proofs by hand (tools.open_door): any register and distance in LINK's two forms, and 32-bit slots. Also STR with
# pre-index on an ordinary base, and STR with post-index on SP.
OPEN_FRAME = "open"


def _extended(row):
    # Preserve the simple full-width byte offset for existing loop reductions.
    # A byte of the zero register has only the rule for extended indices, also with a plain one.
    return row.tag in EXTENDED or (row.tag in ("ldrbReg", "strbReg") and (row.fields[1:3] != (3, 0) or row.fields[-1] == 31))


def access(row, *, frame=False):
    """Validate execution operands and return base, bytes, register, offset and writeback.

    Only a declared frame permits a fixed offset from SP. Its proof supplies the SP alignment.
    With SP writeback only the pair in LINK is accepted, unless `frame` is OPEN_FRAME.
    """
    if row.tag not in SUPPORTED:
        raise Unsupported(f"no recorded scalar step for {row.tag}")
    rn, size, (rt,), off, wb = memory(row)
    if row.tag in EXTENDED | frozenset(OFFSET_LOADS) | SIGNED - SIGNED_POST | {"sturb", "sturh"}:
        if off is None and row.fields[-4] not in (2, 3, 6, 7):
            raise Unsupported("reserved register offset")
        return rn, size, rt, off, wb
    if row.tag == "ldrhPost" or row.tag in SIGNED_POST:
        return rn, size, rt, off, wb
    wide = frame == OPEN_FRAME
    # The rules of STUR and of STRB with an index register hold for the zero register, too. Only proofs by hand use that.
    zero = rt == 31 and (row.tag in ("strPost", "strU", "strhU", "strbU", "strbPost", "strbPre", "strhPre", "strhPost") or wide and row.tag in ("stur", "strbReg", "strPre"))
    zero |= wide and rn == 31 and row.tag == "ldrU" and rt == 31
    link = rn == 31 and (row.fields == LINK.get(row.tag) or wide and (row.tag in ("strPre", "strPost") or row.tag in LINK and rt != 31))
    slot = frame and ((size == 8 or wide and size == 4) and (link or row.tag in ("ldrU", "strU", "ldur", "stur")) or wide and size in (1, 2) and row.tag in ("ldrbU", "strbU", "ldrhU", "strhU"))
    if row.tag in LINK and (rn == 31 or row.tag == "strPre" and not wide) and not (frame and link):
        need = "is supported on SP only" if row.tag == "strPre" else "needs an ordinary base and data register. On SP it is supported only"
        raise Unsupported(f"{row.tag} {need} in str x30, [sp, #-16]! or ldr x30, [sp], #16, in a declared frame")
    if (rn == 31 and row.tag != "ldrReg" and not slot) or (rt == 31 and not zero):
        raise Unsupported(f"{row.tag} needs an ordinary base and data register")
    if off is None:
        rm, opt, shift = row.fields[-5:-2]
        if row.tag in ("ldrReg", "ldrbReg", "strbReg"):
            if rm == 31 or opt not in (2, 3, 6, 7):
                raise Unsupported(f"{row.tag} needs a GPR and a valid extension")
        elif rm == 31 or opt != 3 or shift:
            raise Unsupported(f"{row.tag} needs an unscaled full-width GPR index")
    return rn, size, rt, off, wb


def _index(row):
    rm, opt, scale = row.fields[-5:-2]
    shift = memory(row)[1].bit_length() - 1 if scale else 0
    return rm, opt, shift


def effective(row, pre, *, frame=True):
    """Address of this access, before any writeback."""
    rn, _, _, off, wb = access(row, frame=frame)
    base = f"baseOf ({pre}).g ({pre}).sp {rn}"
    if wb is not None and not row.tag.endswith("Pre"):
        return f"({base})"
    if row.tag == "ldrReg" or _extended(row):
        rm, opt, shift = _index(row)
        return f"({base} + regOffsetG {rm} {opt} {shift} ({pre}).g)"
    delta = (f"IsaWitness.Release.Export.KitL1.rd64G {row.fields[0]} ({pre}).g" if off is None else
             f"BitVec.ofInt 64 ({off})")
    return f"({base} + {delta})"


FAR = frozenset(("stur", "sturh", "sturb", "stp"))


def far_store(row):
    """True for a store with a negative offset. Proofs by hand (Program.separate) need word_checks.any_address for it."""
    return row.tag in FAR and memory(row)[3] < 0


def _check_data(row, data):
    if row.tag.startswith("ld") != (data is not None):
        raise Unsupported(f"{row.tag} needs data exactly for a read")


def loaded(row, data):
    """The 64-bit register value of a load of `data`, and the Transfer lemma that proves it.

    A signed load extends the sign: to 64 bits for LDRSW and for LDRSB and LDRSH into X,
    to 32 bits with a zero upper half for LDRSB and LDRSH into W.
    """
    size = memory(row)[1]
    if row.tag in SIGNED:
        if size == 4 or row.fields[0] == 0:
            return f"({data}.signExtend 64)", f"Transfer.loadSX {data} (by decide)"
        return f"(({data}.signExtend 32).setWidth 64)", f"Transfer.loadSW {data} (by decide)"
    if size == 8:
        return data, f"Transfer.loadX {data}"
    return f"({data}.setWidth 64)", f"IsaWitness.Release.Export.Entry.CallSafety.Transfer.loadW {data} (by decide)"


def result(row, pre, address, data=None, *, frame=True):
    """Produce a StateSnap term, preserving flags and untouched live bytes."""
    rn, size, rt, _, wb = access(row, frame=frame)
    _check_data(row, data)
    if row.tag == "sturb":
        fields = "⟨" + ",".join(map(str, row.fields)) + "⟩"
        return f"ByteAccess.storeByte ({pre}) {fields} ({address})"
    g, view = f"({pre}).g", f"({pre}).V"
    kit = "IsaWitness.Forms.Impl.LdstKit"
    if data is not None:
        signed = row.tag in SIGNED
        bits = (64 if size == 4 or row.fields[0] == 0 else 32) if signed else max(32, 8*size)
        g = (f"({g}.setIfInBounds {rt} ({kit}.loadVal {8*size} {bits} {str(signed).lower()} "
             f"(Sail.BitVec.castWidth ({data}))))")
    else:
        view = (f"patch {view} ({address}) {size} (fun j => "
                f"(Sail.BitVec.castWidth (m := {size} * 8) "
                f"({kit}.storeData {8*size} {rt} (IsaWitness.Release.Export.KitL1.onGpr {g}))).extractLsb' (8 * j) 8)")
    sp = f"({pre}).sp"
    if wb is not None:
        # Pre-index writes back the address of the access itself.
        updated = f"({address})" if row.tag.endswith("Pre") else f"(({address}) + BitVec.ofInt 64 ({wb}))"
        if rn == 31:
            sp = updated
        else:
            g = f"{g}.setIfInBounds {rn} {updated}"
    return f"(⟨{g}, {sp}, ({pre}).fl, {view}⟩ : StateSnap)"


def step(row, word, *, pre, post, address, addr_eq, span, perm, data=None,
         anchor="s", placed="l", good="good", det="det", scope="P", name="mem", stack=None,
         byte_aligned=False, frame=True):
    """Render a RecordedContractN from the instruction and reached facts.

    The caller validates the listing, chooses a fresh name, and supplies
    address equality, SpanAt and ReadOK or WriteNormalOK. The named post
    must match result() definitionally. No permission follows from decoding.
    """
    rn, size, _, off, wb = access(row, frame=frame)
    _check_data(row, data)
    write = data is None
    fields = "⟨" + ",".join(map(str, row.fields)) + "⟩"
    method = "LdrPostNormal" if row.tag == "ldrPost" else row.tag[0].upper() + row.tag[1:]
    if frame == OPEN_FRAME and not byte_aligned and rn == 31 and row.tag in ("ldur", "stur") and off % size:
        raise Unsupported(f"{row.tag} of {size} bytes at sp {'+' if off > 0 else '-'} {abs(off)}: this address is no multiple of {size}. "
                          f"The chip allows that in normal memory with alignment checking off. Give --any-address {word} to listing, paths and check")
    if row.tag == "ldrU" and row.fields[-1] == 31:
        if byte_aligned:
            raise Unsupported("LDR to the zero register uses the aligned rule. Omit --any-address here")
        method = "LdrUXzr"
    if byte_aligned:
        if row.tag not in LOOSE_LOADS | LOOSE_INDEXED | LOOSE_STORES | {"ldrU", "ldrPost"}:
            raise Unsupported("byte alignment requires a load of 2, 4 or 8 bytes with a constant offset or an index register, LDR with post-increment, or a store of 2, 4 or 8 bytes with a constant offset")
        method = method.removesuffix("Normal") + "Normal"
    operand = "" if write else f" ({data})"
    ix = f"some {row.fields[0]}" if off is None else "none"
    if rn == 31 and stack is None:
        raise Unsupported("SP base requires stackOK evidence")
    # Do not search the context here. It holds guards over long snapshot terms.
    hsp = f"({stack})" if rn == 31 else "(fun h => absurd h (by decide))"
    if row.tag == "sturb":
        return f"""  have {name} := ByteAccess.recordSturb (scope := {scope}) (s := {anchor})
    (a := {pre}) (b := {address}) ({good}) ({det}) {fields}
    (({placed}).planAt {word} (by decide)) (({placed}).code {word} (by decide))
    (({placed}).code {word+1} (by decide))
    {word_checks.both(word)}
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel)
    (off := BitVec.ofInt 64 ({off})) (by decide +kernel) ({addr_eq}) {hsp}
    (by decide) ({span}) ({perm})"""
    width = "(by unfold Table.Width; decide)"
    al = "(IsaWitness.Release.Export.Walk.Table.alignedByte _)" if size == 1 else f"(beq_iff_eq.mpr ({span}).aligned)"
    permission = f"({perm}).toWriteOK" if write and not byte_aligned else f"({perm})"
    record = "recordAt"
    if row.tag == "ldrReg" or _extended(row):
        rm, opt, shift = _index(row)
        record = "recordIndexed"
        ix = f"some (.extended {rm} {opt} {shift})"
        if row.tag == "ldrReg" and rn != 31 and not byte_aligned:
            side = ["(by decide) (by decide) (by decide) (by decide)", f"({addr_eq})"]
        else:
            side = ["(by decide)", hsp, f"({addr_eq})"]
            if row.tag in INDEX_LOAD or row.tag in ("ldrbReg", "ldrReg"):
                method = "IndexedLoadNormal" if byte_aligned else "IndexedLoad"
                fields = f"(IndexedRead.{row.tag} {fields})"
        if row.tag == "strbReg":
            method = "StrbRegExt"  # One byte needs no width and no alignment.
            side.append(permission)
        else:
            side += [width, *([] if byte_aligned else [al]), permission]
    elif row.tag in OFFSET_LOADS:
        method = "OffsetLoadNormal" if byte_aligned else "OffsetLoad"
        fields = f"(OffsetRead.{row.tag} {fields})"
        side = [f"({addr_eq})", hsp, width, permission, *([] if byte_aligned else [al])]
    else:
        side = []
        if off is None:
            side.append("(by decide) rfl rfl (by decide) (by decide)")
        elif wb is not None or not write:
            side.append("(by decide)")
        side.append(f"({addr_eq})")
        if off is not None:
            side.append(hsp)
        if size == 2:
            side.append("(Or.inr (Or.inl rfl))")
        elif size > 2:
            size_case = "Or.inl rfl" if size == 4 else "Or.inr (Or.inl rfl)"
            side.append(f"(Or.inr (Or.inr ({size_case})))")
        side.append(permission)
        if size > 1 and row.tag != "ldrPost" and not byte_aligned:
            side.append(al)
    recorded = f"({perm})" if write else f"⟨rfl,({data}),({perm})⟩"
    addr = f"({addr_eq})"
    if wb is not None and not row.tag.endswith("Pre"):
        addr = f"((BitVec.add_zero _).trans ({addr_eq} : {effective(row, pre, frame=frame)} = ({address})))"
    timed = f"{name}Timed"
    if row.tag == "strPost" and rn == 31 and wb < 0:
        timed = f"(by exact {timed})"           # Last, when all else is known. Otherwise Lean stops at its recursion limit.
    return f"""  have {name}Timed := step{method}Timed ({good}) ({det}) (s₀ := {anchor})
    (g := ({pre}).g) (sp := ({pre}).sp) (fl := ({pre}).fl) (V := ({pre}).V)
    (b := {address}) {fields}{operand}
    (({placed}).code {word} (by decide)) (({placed}).code {word+1} (by decide))
    {word_checks.both(word)}
    (by simp [Layout.pc, BitVec.add_assoc]) (by decide +kernel) rfl
    {" ".join(side)}
  have {name} := ByteAccess.{record} (scope := {scope}) (s := {anchor})
    (a := {pre}) (z := {post}) (rn := {rn}) (ix := {ix}) (wr := {str(write).lower()})
    (size := {size}) (off := BitVec.ofInt 64 ({off or 0})) (b := {address})
    (({placed}).planAt {word} (by decide)) ({det}) (({placed}).code {word} (by decide))
    {word_checks.both(word)} rfl
    {addr} {hsp} (by decide) ({span}) {recorded} {timed}"""
