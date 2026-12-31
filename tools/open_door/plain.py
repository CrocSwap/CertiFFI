# SPDX-License-Identifier: Apache-2.0
"""Write OpenDoor/NAME/Plain.lean beside Paths.lean, using the same arguments as paths."""
import argparse
import pathlib
import re
import subprocess
import sys
import tempfile

from tools.open_door import paths, states

FIELDS = ("g", "sp", "fl", "V")
HEADER = """module
public import OpenDoor.{name}.Paths
public import CertiFFI.Card.Entry.CallSafety.LoopScalar
public import CertiFFI.Card.Entry.CallSafety.LoopExitValue

public section
namespace OpenDoor.{name}.Steps.{name}
local macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| decide)
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms IsaWitness.Release.Export
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
"""


def reg(index, wide):
    if index == 31:
        return "(0#64)" if wide else "(0#32)"
    x = f"s.g[{index}]"
    return x if wide else f"({x}.setWidth 32)"


def signed(x, bits):
    return x - (1 << bits) if x >= 1 << (bits - 1) else x


def displaced(base, k):
    if not k:
        return base
    return f"({base} {'+' if k > 0 else '-'} {abs(k)}#64)"


def memory(row, data):
    tag, f = row.tag, row.fields
    n, size, (t,), off, wb = paths.listing.memory(row)
    base = "s.sp" if n == 31 else reg(n, True)
    post = tag.endswith("Post")
    changed, rules, steps = {}, [], []
    if tag.startswith("ld"):
        if size == 8:
            value = data
            rules.append("Transfer.loadX")
        else:
            value = f"{data}.setWidth 64"
            steps.append(f"""  have val : LdstKit.loadVal {size*8} 32 false (Sail.BitVec.castWidth {data}) = {value} := by
    apply BitVec.eq_of_toNat_eq
    rw [KitLoad.castWidth_same, KitLoad.loadVal_w_zx (by decide), BitVec.toNat_setWidth_of_le (by decide)]""")
            rules.append("val")
        changed["g"] = f"s.g.setIfInBounds {t} ({value})"
    else:
        address = base
        if tag.endswith("Reg"):
            m, kind, scaled = f[-5:-2]
            if kind not in (2, 3, 6, 7):
                return None, "rfl"
            amount = scaled * (size.bit_length() - 1)
            arg, lemma = extension(m, kind, amount)
            address = f"({base} + {arg})"
            steps.append(f"""  have idx : regOffsetG {m} {kind} {amount} s.g = {arg} := by
    change AddSubExtend.regValue (AddSubExtend.kind {kind}) {amount} {reg(m, True)} = _
    rw [{lemma}] <;> rfl""")
            if tag != "strbReg" or (kind, scaled) != (3, 0):
                rules.append("idx")
            else:
                steps.clear()
        elif not post:
            delta = off
            address = displaced(base, delta)
            if not delta:
                steps.append("  have zero : BitVec.ofInt 64 (0) = 0#64 := rfl")
                rules.append("zero")
                rules.append("BitVec.add_zero")
            elif delta < 0:
                rules.append("BitVec.sub_eq_add_neg")
        value = reg(t, True)
        if size < 8:
            value = f"{value}.extractLsb' 0 {size*8}" if t != 31 else f"0#{size*8}"
        changed["V"] = f"patch s.V {address} {size} (fun j => ({value}).extractLsb' (8*j) 8)"
    if wb is not None:
        adjust = displaced(base, wb)
        if not wb and (post or tag.startswith("ld")):
            steps.append("  have zero : BitVec.ofInt 64 (0) = 0#64 := rfl")
            rules.extend(["zero", "BitVec.add_zero"])
        elif wb < 0 and (post or tag.startswith("ld")):
            rules.append("BitVec.sub_eq_add_neg")
        if n == 31:
            changed["sp"] = adjust
        else:
            g = f"({changed['g']})" if "g" in changed else "s.g"
            changed["g"] = f"{g}.setIfInBounds {n} {adjust}"
    if not rules:
        return changed, "rfl"
    steps.append(f"  rw [{', '.join(rules)}] <;> rfl")
    return changed, "by\n" + "\n".join(steps)


def bitfield(tag, f):
    sf, _, r, last, n, d = f
    bits = 64 if sf else 32
    src = reg(n, sf)
    left = last != bits - 1
    mask = ((1 << (last+1))-1) << (bits-r) if r > last else (1 << (last+1-r))-1
    if tag == "sbfm":
        top = (1 << (1 + (last-r) % bits))-1
        sign = "Scalar.signWord _ _ (by decide)" if not sf else """by
        have h : Sail.BitVec.access SRC LAST = BitVec.ofBool (SRC.getLsbD LAST) := by
          simp only [Sail.BitVec.access]
          congr 1
        rw [h]
        cases SRC.getLsbD LAST <;> decide +kernel""".replace("SRC", src).replace("LAST", str(last))
        lemma = f"""Scalar.signedField {src} _ _ _ {r} {last} (by decide) {mask}#{bits} {top}#{bits}
      (by decide +kernel) (by apply BitVec.eq_of_toNat_eq; decide +kernel) ({sign})"""
        value = f"(if {src}.getLsbD {last} then ~~~{top}#{bits} else 0#{bits}) ||| ({src}.rotateRight {r} &&& {mask}#{bits})"
        if not left:
            value = f"{src}.sshiftRight {r}"
            lemma = f"Eq.trans ({lemma}) (Scalar.signedShift _ _ _ _ (by decide) rfl (by decide +kernel))"
    elif (left and r == last+1) or (not left and r != 0):
        lemma = f"Scalar.shiftAlias _ _ _ _ {r} {last} {str(left).lower()} (by decide) rfl (by decide +kernel)"
        value = shifted(src, int(not left), bits-r if left else r)
    else:
        lemma = f"Scalar.unsignedField _ _ _ _ {r} {last} (by decide) {mask}#{bits} (by decide +kernel)"
        value = f"{src}.rotateRight {r} &&& {mask}#{bits}"
    ext = str(tag == "sbfm").lower()
    read = f"(KitL1.rd64G {n} s.g)" if n < 31 else "(0#64)"
    if not sf:
        read = f"({read}.setWidth 32)"
    result = f"Bitfield.result {ext} true (0#{bits}) {read} {r} {last} _ _"
    normalize = f"\n  rw [WordResult.read64 _ {n} (by decide)]" if n < 31 else ""
    proof = f"""by
  rw [Scalar.fieldStep]
  change {updated(d, widen(result, sf))} = _{normalize}
  exact congrArg (fun z : BitVec {bits} => {updated(d, widen('z', sf))})
    ({lemma})"""
    return destination(d, widen(value, sf), False), proof


def pair_step(row, data):
    tag = row.tag
    n, size, (low, high), off, wb = paths.listing.memory(row)
    base = "s.sp" if n == 31 else reg(n, True)
    address = displaced(base, off)
    wide = size == 8
    if tag.startswith("ldp"):
        lo, hi = data.split()
        if not wide:
            lo, hi = f"({lo}.setWidth 64)", f"({hi}.setWidth 64)"
        changed = {"g": f"(s.g.setIfInBounds {low} {lo}).setIfInBounds {high} {hi}"}
        if tag == "ldpPost" and n == 31:
            changed["sp"] = displaced(base, wb)
        elif tag == "ldpPost":
            changed["g"] = f"({changed['g']}).setIfInBounds {n} {displaced(base, wb)}"
    else:
        pair = f"KitStp.stpLE{'' if wide else 'W'} {reg(low, wide)} {reg(high, wide)}"
        changed = {"V": f"patch s.V {address} {size*2} (fun j => ({pair}).extractLsb' (8*j) 8)"}
        if tag == "stpPre":
            # savePair deliberately forgets the flags.
            changed.update(sp=address, fl="none")
            fields = ", ".join(map(str, row.fields))
            return changed, f"""by
  have delta : LoadStore.StpPre.offset ⟨{fields}⟩ = {off % (1<<64)}#64 := by decide +kernel
  have unpack (q : StateSnap) : q = ⟨q.g, q.sp, q.fl, q.V⟩ := by cases q; rfl
  rw [unpack (ByteAccess.savePair _ _ _), Claim.Memory.saved_regs, Claim.Memory.saved_sp,
      delta{address_rule(off)}] <;> rfl"""
    delta = off if tag == "stp" else wb
    if delta is None or delta > 0:
        return changed, "rfl"
    return changed, f"""by
  have delta : BitVec.ofInt 64 ({delta}) = {delta % (1<<64)}#64 := rfl
  rw [delta{address_rule(delta)}] <;> rfl"""


def address_rule(delta):
    if delta == 0:
        return ", BitVec.add_zero"
    return ", BitVec.sub_eq_add_neg" if delta < 0 else ""


def effect(row, raw, data):
    """Return the changed fields and the proof on an arbitrary snapshot s."""
    tag, f = row.tag, row.fields

    def write(d, value, proof="rfl"):
        return {"g": f"s.g.setIfInBounds {d} ({value})"}, proof

    if tag in ("paciasp", "autiasp"):
        return write(30, data)
    if tag in ("stp", "stpPre", "ldp", "ldpPost"):
        return pair_step(row, data)
    if tag in ("ubfm", "sbfm"):
        return bitfield(tag, f)
    if tag == "madd" and f[0] and f[2] == 31 and max(f[1], *f[-2:]) < 31:
        _, m, _, n, d = f
        return write(d, f"s.g[{n}] * s.g[{m}]",
                     f"by rw [Scalar.mulX s.g {m} {n} {d} (by decide) (by decide)] <;> rfl")
    if row.flow == "jump" or tag in ("nop", "bti"):
        return ({"fl": "none"} if "fl := none" in raw else {}), "rfl"
    if tag in ("movz", "movn") and f[-1] < 31:
        _, h, v, d = f
        bits = v << (16*h)
        if tag == "movn":
            bits ^= (1 << (64 if f[0] else 32)) - 1
        value = f"{bits}#64"
        op = f"KitL1.moveWideG .MoveWideOp_{tag[-1].upper()} ⟨{f[0]}, {h}, {v}, {d}⟩"
        return write(d, value, f"""by
  have val : {op} s.g = {value} := by
    change {op} (Vector.replicate 31 0) = _
    decide +kernel
  rw [val]""")
    if tag == "orr" and f[:2] == (1, 0) and f[3:5] == (0, 31) and max(f[2], f[5]) < 31:
        m, d = f[2], f[5]
        return write(d, f"s.g[{m}]", f"by rw [Transfer.copyX s.g {m} {d} (by decide)] <;> rfl")
    if re.fullmatch(r"(?:ldr|str)[bh]?(?:U|Pre|Post|Reg)|(?:ldur|stur)[bh]?", tag):
        return memory(row, data)
    if tag in PRODUCTS:
        return product(tag, f)
    if tag in ("adc", "adcs", "sbc", "sbcs") and f[-1] != 31:
        return carry(tag, f)
    if tag in ("extr", "udiv", "sdiv") or tag in VARIABLE:
        return two_registers(tag, f)
    if tag in ("csel", "csinc", "csinv", "csneg") and f[-1] != 31:
        wide, m, cond, n, d = f
        a, b = reg(n, wide), reg(m, wide)
        if tag in ("csinv", "csneg"):
            b = f"{'~~~' if tag == 'csinv' else '-'}{b}"
        if tag == "csinc":
            b = f"{b} + 1#{64 if wide else 32}" if m != 31 else f"1#{64 if wide else 32}"
        test = f"condHolds {cond} (s.fl.getD 0#4)"
        value = widen(f"if {test} then {a} else {b}", wide)
        proof = "by rw [FlagValue.select_eq] <;> rfl"
        if tag == "csneg":
            call = f"FlagValue.choose {str(bool(wide)).lower()} true true {cond}#4 (s.fl.getD 0#4) {reg(n, 1)} {reg(m, 1)}"
            proof = f"""by
  rw [FlagValue.select_eq]
  change {updated(d, call, "some (s.fl.getD 0#4)")} = _
  rw [CompareValue.csneg{'X' if wide else 'W'} (p := condHolds {cond}#4 (s.fl.getD 0#4) = true) (h := Bool.decide_eq_true.symm)] <;> rfl"""
        return {"g": f"s.g.setIfInBounds {d} ({value})", "fl": "some (s.fl.getD 0#4)"}, proof
    if tag in ("ccmpReg", "ccmnReg", "ccmpImm", "ccmnImm"):
        wide, m, cond, n, default = f
        op = "true" if tag.startswith("ccmp") else "false"
        b = f"{m}#{64 if wide else 32}" if tag.endswith("Imm") else reg(m, wide)
        value = f"if condHolds {cond} (s.fl.getD 0#4) then FlagValue.arithmetic {op} {reg(n, wide)} {b} else {default}#4"
        return {"fl": f"some ({value})"}, "by rw [CompareValue.compare_eq] <;> rfl"
    if tag == "addExtend":
        sf, m, kind, k, n, d = f
        a = reg(n, sf) if n < 31 else ("s.sp" if sf else "(s.sp.setWidth 32)")
        b, lemma = extension(m, kind, k, sf)
        val = f"{a} + {b}"
        machine = f"(ArmFull.Functions.AddWithCarry {a} (AddSubImm.opnd2 false " \
                  f"(AddSubExtend.regValue (AddSubExtend.kind {kind}) {k} {reg(m, sf)})) (AddSubImm.cin false)).1"
        width = 64 if sf else 32
        setup = ""
        if m == 31:
            val = a
            setup = f"""
    have zero : AddSubExtend.regValue (AddSubExtend.kind {kind}) {k} 0#{width} = 0#{width} := by decide +kernel"""
            lemma = "zero, BitVec.add_zero"
        proof = f"""by
  have val : {machine} = {val} := by{setup}
    rw [KitL1.awc_add{width}, {lemma}] <;> rfl
  exact congrArg (fun z : BitVec {width} => {updated(d, widen('z', sf), 's.fl', True)}) val"""
        return destination(d, widen(val, sf), True), proof
    if tag == "andImm" and max(f[-2:]) < 31:
        sf, _, _, _, n, d = f
        bits = 64 if sf else 32
        mask = mask_of(f)
        if mask is None:
            return None, "rfl"
        fields = ", ".join(map(str, f))
        value = f"(s.g[{n}] &&& {mask}#64)" if sf else f"(s.g[{n}].extractLsb' 0 32 &&& {mask}#32).setWidth 64"
        machine = value.replace(f"s.g[{n}]", f"(KitL1.rd64G {n} s.g)")
        proof = f"""by
  have mask : ((LogicalImm.masks (⟨{fields}⟩ : MaskImmediate.Fields)).get (by decide +kernel)).1 = {mask}#{bits} := by
    apply BitVec.eq_of_toNat_eq
    decide +kernel
  rw [mask]
  change (⟨s.g.setIfInBounds {d} ({machine}), s.sp, s.fl, s.V⟩ : StateSnap) = _
  rw [WordResult.read64 _ {n} (by decide)] <;> rfl"""
        return write(d, value, proof)
    if tag == "movk":
        sf, h, v, d = f
        mask = ((1 << (64 if sf else 32)) - 1) ^ (65535 << (16*h))
        width = 64 if sf else 32
        val = f"({mask}#{width} &&& {reg(d, sf)}) ||| {v << (16*h)}#{width}"
        return write(d, widen(val, sf))
    if tag == "adrp":
        low, high, d = f
        disp = signed((high << 2) + low, 21) << 12
        base = "(18446744073709547520#64 &&& pc)"
        full = f"({base} ||| 0#64) + {disp % (1<<64)}#64"
        rules = ["BitVec.or_zero"]
        if not disp:
            rules.append("BitVec.add_zero")
        elif disp < 0:
            rules.append("BitVec.sub_eq_add_neg")
        proof = f"""by
  change {updated(d, full)} = _
  rw [{', '.join(rules)}] <;> rfl"""
        return write(d, displaced(base, disp), proof)
    if tag in LOGICAL:
        return logical(tag, f)
    if tag in ("andsImm", "orrImm", "eorImm"):
        return logical_immediate(tag, f)
    if tag in ("addImm", "subImm", "addsImm", "subsImm"):
        sf, d, n, imm, scale = f
        if tag == "addImm" and sf and imm and not scale and max(d, n) < 31:
            return write(d, f"s.g[{n}] + {imm}#64",
                         f"by rw [Transfer.addImm s.g pc s.sp {d} {n} {imm} (by decide)] <;> rfl")
        a = reg(n, sf) if n < 31 else ("s.sp" if sf else "(s.sp.setWidth 32)")
        b = f"{imm << (12*scale)}#{64 if sf else 32}"
        return arithmetic(tag, sf, d, a, b, b, None, imm == 0)
    if tag in ("addShift", "subShift") and f[:2] == (1, 0) and max(f[2], f[4], f[5]) < 31:
        _, _, m, k, n, d = f
        op = "+" if tag == "addShift" else "-"
        operand = shifted(reg(m, True), 0, k)
        proof = f"by\n  rw [Scalar.{tag[:3]}LslX s.g {m} {n} {d} {k} (by decide) (by decide)]"
        if not k:
            full = f"s.g[{n}] {op} (s.g[{m}] <<< 0)"
            proof += f"\n  change {updated(d, full)} = _\n  rw [BitVec.shiftLeft_zero]"
        return write(d, f"s.g[{n}] {op} {operand}", proof + " <;> rfl")
    if tag in ("addShift", "subShift", "addsShift", "subsShift"):
        sf, way, m, k, n, d = f
        b = reg(m, sf)
        return arithmetic(tag, sf, d, reg(n, sf), shifted(b, way, k, keep=True),
                          shifted(b, way, k), SHIFT_ZERO[way] if not k else None, m == 31 and not k)
    return None, "rfl"


# operator, whether the second operand is inverted, name in BitVec.zero_NAME, whether it sets the flags
LOGICAL = {"orr": ("|||", False, "or", False), "orn": ("|||", True, "or", False),
           "eorShift": ("^^^", False, "xor", False), "eonShift": ("^^^", True, "xor", False),
           "andShift": ("&&&", False, "and", False), "andsShift": ("&&&", False, "and", True),
           "bic": ("&&&", True, "and", False), "bicsShift": ("&&&", True, "and", True)}


def logical(tag, f):
    """A logical instruction whose second operand is a register, shifted or not."""
    sf, way, m, k, n, d = f
    op, inverted, name, sets = LOGICAL[tag]
    a, x = reg(n, sf), reg(m, sf)
    if way == 3:
        b, full = f"({x}.rotateRight {k})", f"VariableShift.shift .ShiftType_ROR {x} {k}"
        if inverted:
            full = f"({full})"
        rules = [f"Scalar.rorValue _ {k} (by decide)"]
    else:
        b, full = shifted(x, way, k), shifted(x, way, k, keep=True)
        rules = [] if k else [SHIFT_ZERO[way]]
    if inverted:
        b, full = f"~~~{b}", f"~~~{full}"
    val, full = f"{a} {op} {b}", f"{a} {op} {full}"
    if n == 31:
        val = f"0#{64 if sf else 32}" if name == "and" else b
        rules.append(f"BitVec.zero_{name}")
    return logical_step(d, sf, val, full, rules, sets)


def value_step(d, sf, val, full, rules):
    """One register gets `val`. `full` is what the model computes, up to unfolding, and `rules` turn it into `val`."""
    changes = {"g": f"s.g.setIfInBounds {d} ({widen(val, sf)})"}
    if not rules:
        return changes, "rfl"
    return changes, f"""by
  change {updated(d, widen(full, sf))} = _
  rw [{', '.join(rules)}] <;> rfl"""


# width of the factors, width of the result, how a factor is read, how it is extended, theorem of the library
PRODUCTS = {"madd": (None, None, "toNat", "", "madd"), "msub": (None, None, "toNat", "", "msub"),
            "umaddl": (0, 1, "toNat", "setWidth 64", "umaddl"), "smaddl": (0, 1, "toInt", "signExtend 64", "smaddl"),
            "umulh": (1, 1, "toNat", "setWidth 128", "umulh"), "smulh": (1, 1, "toInt", "signExtend 128", "smulh")}


def product(tag, f):
    """A product of two registers, perhaps added to a third one or taken from it."""
    factor, wide, read, extend, name = PRODUCTS[tag]
    high = tag.endswith("h")
    if factor is None:
        factor = wide = f[0]
    m, n, d = (f[0] if high else f[-4]), f[-2], f[-1]
    third = 31 if high else f[-3]
    if tag == "madd" and wide:
        if max(m, n, third) == 31:
            return None, "rfl"
        return {"g": f"s.g.setIfInBounds {d} (s.g[{third}] + s.g[{n}] * s.g[{m}])"}, \
            (f"by rw [Scalar.maddX s.g {m} {third} {n} {d} (by decide) (by decide) (by decide)] <;> rfl")
    x, y, a = reg(n, factor), reg(m, factor), reg(third, wide)

    def number(v):
        return f"({v}.toInt)" if read == "toInt" else f"({v}.toNat : Int)"
    full = f"{number(x)} * {number(y)}"
    val = f"{x}.{extend} * {y}.{extend}" if extend else f"{x} * {y}"
    if high:
        return value_step(d, 1, f"(({val}) >>> 64).setWidth 64", f"ArmFull.Functions.integer_subrange ({full}) 127 64",
                          [f"DivideValue.{name}"])
    minus = tag == "msub"
    full = f"ArmFull.Functions.integer_subrange ({number(a)} {'-' if minus else '+'} {full}) {63 if wide else 31} 0"
    rules = [f"DivideValue.{name}" + ("" if extend else "64" if wide else "32")]
    if third == 31:
        rules.append("BitVec.zero_sub" if minus else "BitVec.zero_add")
        val = f"-({val})" if minus else val
    else:
        val = f"{a} {'-' if minus else '+'} {val}"
    return value_step(d, wide, val, full, rules)


def carry(tag, f):
    """ADC and SBC go on with a wider sum. The carry is condition 2 (HS), the borrow is condition 3 (LO) of the flags before."""
    sf, m, n, d = f
    sub = tag.startswith("sbc")
    a, b = reg(n, 1), reg(m, 1)
    test = f"condHolds {3 if sub else 2}#4 (s.fl.getD 0#4)"
    x, y, sign = reg(n, sf), reg(m, sf), "-" if sub else "+"
    call = f"FlagValue.carry {str(bool(sf)).lower()} {str(sub).lower()} {a} {b} (s.fl.getD 0#4)"
    sets = tag.endswith("s")
    changes = {"g": f"s.g.setIfInBounds {d} ({widen(f'{x} {sign} {y} {sign} if {test} then 1 else 0', sf)})",
               "fl": f"some (CompareValue.{'borrowed' if sub else 'carried'} {x} {y} ({test} = true))" if sets else "some (s.fl.getD 0#4)"}
    flags = f"some ({call}).2" if sets else "some (s.fl.getD 0#4)"
    return changes, f"""by
  rw [FlagValue.carry_eq]
  change {updated(d, f'({call}).1', flags)} = _
  rw [CompareValue.{tag[:3]}{'X' if sf else 'W'} {a} {b} (p := {test} = true) Bool.decide_eq_true.symm] <;> rfl"""


VARIABLE = {"lslv": ("LSL", "lslValue _ _", "{x} <<< {k}"), "lsrv": ("LSR", "lsrValue _ _", "{x} >>> {k}"),
            "asrv": ("ASR", "asrValue _ _", "{x}.sshiftRight {k}"), "rorv": ("ROR", "rorValue _ _ (Nat.mod_lt _ (by decide))", "{x}.rotateRight {k}")}


def two_registers(tag, f):
    """A division, a shift by a register, or a word out of two registers."""
    sf, n, d = f[0], f[-2], f[-1]
    bits = 64 if sf else 32
    m = f[2] if tag == "extr" else f[1]
    a, b = reg(n, sf), reg(m, sf)
    if tag == "udiv":
        return value_step(d, sf, f"{a} / {b}", "", [])
    if tag == "sdiv" and 31 in (m, n):
        return None, "rfl"
    if tag == "sdiv":
        return value_step(d, sf, f"{a}.sdiv {b}", "", [])
    if tag == "extr":
        k = f[3]
        full = f"BitVec.extractLsb' {k} {bits} ({a} ++ {b})"
        if n == m:
            return value_step(d, sf, f"{a}.rotateRight {k}", full, [f"Scalar.extractRotate _ {k} (by decide)"])
        return value_step(d, sf, full, full, [])
    kind, rule, form = VARIABLE[tag]
    k = f"({b}.toNat % {bits})"
    return value_step(d, sf, form.format(x=a, k=k), f"VariableShift.shift .ShiftType_{kind} {a} {k}", [f"Scalar.{rule}"])


def logical_step(d, sf, val, full, rules, sets, first=""):
    """`full` is what the model computes, up to unfolding. `rules` turn it into `val`. `first` are steps in front."""
    changes = destination(d, widen(val, sf), False)
    flags = "s.fl"
    drop = ""
    if sets:
        changes["fl"] = f"some (FlagValue.logical ({val}))"
        flags = f"some (FlagValue.logical ({full}))"
        if d == 31:
            changes["g"] = "s.g"
            drop = DROP
            rules = [*rules, "drop"]
    if not rules:
        return changes, "rfl"
    return changes, f"""by
{first}  change {updated(d, widen(full, sf), flags)} = _
{drop}  rw [{', '.join(rules)}] <;> rfl"""


def mask_of(f):
    """DecodeBitMasks: rotate a run of ones in one element and repeat it. The proofs check it against LogicalImm.masks."""
    sf, high, rot, last = f[:4]
    length = ((high << 6) | (63 - last)).bit_length() - 1
    if length < 1:
        return None
    width = 1 << length
    unit = (1 << (1+last % width))-1
    chunk = ((unit << width | unit) >> (rot % width)) % (1 << width)
    return sum(chunk << i for i in range(0, 64 if sf else 32, width))


def logical_immediate(tag, f):
    """A logical instruction with a number. ORR and EOR can write the stack pointer; that stays as it is."""
    sf, n, d, sets = f[0], f[-2], f[-1], tag == "andsImm"
    bits, mask = 64 if sf else 32, mask_of(f)
    if mask is None or (d == 31 and not sets):
        return None, "rfl"
    op = {"and": "&&&", "orr": "|||", "eor": "^^^"}[tag[:3]]
    first = f"""  have mask : ((LogicalImm.masks (⟨{', '.join(map(str, f))}⟩ : MaskImmediate.Fields)).get (by decide +kernel)).1 = {mask}#{bits} := by
    apply BitVec.eq_of_toNat_eq
    decide +kernel
  rw [mask]
"""
    if n == 31:
        val = f"{0 if sets else mask}#{bits}"
        return logical_step(d, sf, val, f"0#{bits} {op} {mask}#{bits}",
                            [f"BitVec.zero_{'or' if tag == 'orrImm' else 'xor' if tag == 'eorImm' else 'and'}"], sets, first)
    read = f"(KitL1.rd64G {n} s.g)"
    if not sf:
        read = f"({read}.setWidth 32)"
    return logical_step(d, sf, f"{reg(n, sf)} {op} {mask}#{bits}", f"{read} {op} {mask}#{bits}",
                        [f"WordResult.read64 _ {n} (by decide)"], sets, first)


# The model computes a shift to the right by 0 as one to the left by 0.
SHIFT_ZERO = ("BitVec.shiftLeft_zero", "BitVec.shiftLeft_zero", "BitVec.sshiftRight_zero")


def shifted(x, way, k, keep=False):
    if not k:
        if not keep:
            return x
        way = 0 if way == 1 else way
    return (f"({x} <<< {k})", f"({x} >>> {k})", f"({x}.sshiftRight {k})")[way]


def widen(value, wide):
    return value if wide else f"({value}).setWidth 64"


def destination(d, value, stack):
    if stack and d == 31:
        return {"sp": value}
    return {"g": f"s.g.setIfInBounds {d} ({value})"}


def updated(d, value, flags="s.fl", stack=False):
    dst = destination(d, value, stack)
    return f"(⟨{dst.get('g', 's.g')}, {dst.get('sp', 's.sp')}, {flags}, s.V⟩ : StateSnap)"


def extension(m, kind, k, wide=True):
    x = reg(m, wide)
    width = 64 if wide else 32
    bits = 8 << (kind % 4)
    if bits >= width:
        arg = x
        lemma = f"CompareValue.lsl{'X' if wide else 'W'} (by decide) {x} {kind} (by decide)"
    else:
        mode = "signExtend" if kind >= 4 else "setWidth"
        arg = f"(({x}.setWidth {bits}).{mode} {width})"
        name = ("sxt" if kind >= 4 else "uxt") + {8: "b", 16: "h", 32: "w"}[bits]
        lemma = f"CompareValue.{name}"
        if bits < 32:
            lemma += " (Or.inr rfl)" if wide else " (Or.inl rfl)"
        elif kind == 2:
            lemma = "IsaWitness.Release.Export.Entry.CallSafety.CompareValue.uxtw"
        lemma += " (by decide)"
    return shifted(arg, 0, k), lemma + ("" if k else ", BitVec.shiftLeft_zero")


# Register 31 as a destination: nothing is written.
DROP = """  have drop (x : BitVec 64) : s.g.setIfInBounds 31 x = s.g := by
    apply Vector.ext
    intro j hj
    exact Vector.getElem_setIfInBounds_ne hj (Nat.ne_of_gt hj)
"""


def arithmetic(tag, sf, d, a, original, b, trim, zero=False):
    sub = tag.startswith("sub")
    op = str(sub).lower()
    flags = tag.startswith(("adds", "subs"))
    stack = tag.endswith("Imm") and not flags
    val = a if zero else f"{a} {'-' if sub else '+'} {b}"
    full = f"(ArmFull.Functions.AddWithCarry {a} (AddSubImm.opnd2 {op} {original}) (AddSubImm.cin {op})).1"
    fl = f"some (FlagValue.arithmetic {op} {a} {original})" if flags else "s.fl"
    proof = f"by\n  change {updated(d, widen(full, sf), fl, stack)} = _\n"
    changes = destination(d, widen(val, sf), stack)
    if flags:
        changes["fl"] = f"some (FlagValue.arithmetic {op} {a} {b})"
    rules = [trim] if trim else []
    if d == 31 and not stack:
        changes["g"] = "s.g"
        proof += DROP
        rules.append("drop")
    else:
        rules.append(f"KitL1.awc_{tag[:3]}{64 if sf else 32}")
        if zero:
            rules.append(f"BitVec.{tag[:3]}_zero")
    return changes, proof + f"  rw [{', '.join(rules)}] <;> rfl"


def guard(row):
    tag, f = row.tag, row.fields
    if tag in ("tbz", "tbnz", "cbz", "cbnz"):
        if f[-1] == 31:
            test = f"tbzIsZero {f[0]} {f[1]}" if tag.startswith("tb") else f"cbzIsZero {f[0]}"
            return f"{test} 31 s.g", "true", "rfl"
        sf, r = f[0], f[-1]
        reg = f"s.g[{r}]" if sf else f"(s.g[{r}].setWidth 32)"
        suffix = "X" if sf else "W"
        if tag.startswith("tb"):
            k = f[1]
            return (f"tbzIsZero {sf} {k} {r} s.g", f"(!{reg}.getLsbD {32*sf+k})",
                    f"Exit.bit{suffix} s.g {k} {r} (by decide)")
        return (f"cbzIsZero {sf} {r} s.g", f"({reg} == 0#{64 if sf else 32})",
                f"Exit.zero{suffix} s.g {r} (by decide)")


def subst(text, before, pc):
    return re.sub(r"\bs\b", before, re.sub(r"\bpc\b", pc, text))


def free_step(index, row, raw, bind, fresh):
    """Return one theorem, the right sides of its projections and the fallback mark."""
    label = f"plain{index}"
    if row.tag == "condBranch":
        c = row.fields[-1]
        return f"""
theorem {label} (f : Option (BitVec 4)) (b : Bool) :
    (∃ fl, f = some fl ∧ condHolds {c} fl = b) ↔ f.map (condHolds {c}) = some b := by
  cases f <;> simp""", {}, False
    if row.flow == "branch":
        a, b, proof = guard(row)
        return f"\ntheorem {label} (s : StateSnap) : {a} = {b} :=\n  {proof}", {}, False

    changes, proof = effect(row, raw, " ".join(fresh))
    pc_arg = " (pc : BitVec 64)" if re.search(r"\bpc\b", raw) else ""
    note = ""
    opaque = False
    if changes is None:
        note = f"\n-- No plain form for {index} ({row.tag}). Keep the expression from Paths."
        parts = states.parts(raw) or {}
        # Keep opaque expressions such as ByteAccess.savePair intact. Comparing
        # the expression to a structure made from its projections can be costly.
        opaque = not parts
        changes = {x: parts.get(x, f"({raw} : StateSnap).{x}") for x in FIELDS}
    rhs = raw if opaque else "⟨" + ", ".join(changes.get(x, f"s.{x}") for x in FIELDS) + "⟩"
    text = f"{note}\ntheorem {label} (s : StateSnap){pc_arg}{bind} :\n    ({raw} : StateSnap) =\n    {rhs} := {proof}"
    return text, changes, bool(note)


def branch_lemma(block, index, row, first, params, before):
    """Use exactly the premise of body, including the direction of this edge."""
    cond = re.search(rf"\(guard{index} : (.*)\) *(?::)?$", block, re.M)[1]
    if row.tag == "condBranch":
        value = cond.split()[-1]
        plain = f"{before}.fl.map (condHolds {row.fields[-1]}) = some {value}"
        proof = f"plain{first} {before}.fl {value}"
    else:
        lhs, rhs, _ = guard(row)
        plain = cond.replace(lhs.replace("s.g", before + ".g"), rhs.replace("s.g", before + ".g"))
        proof = f"by rw [plain{first}]"
    if before == "t":
        params = params.replace("(img :", "(_img :")
    return f"\ntheorem guard{index}_iff {params} :\n    ({cond}) ↔\n    ({plain}) := {proof}"


def generate(name, rows, source):
    """Lift actual state expressions from paths. Each instruction word gets one
    free theorem. Occurrences can have different PCs, predecessors and names
    for the values read from memory.
    """
    free, local, known = [], [], {}
    misses = 0
    for path, block in states.PATH.findall(source):
        local.append(f"\nnamespace {path}")
        before, arity = "t", 2
        for state, params, body in states.STATE.findall(block):
            if state == "out":
                continue
            index = state[5:]
            row = rows[int(index)]
            params = params.replace("_img :", "img :")
            args = re.findall(r"\((\w+) :", params)
            fresh = args[arity:]
            pc = f"(site img {index})"
            raw = body.strip().replace(pc, "pc")
            raw = re.sub(r"\bt\b", "s", raw) if before == "t" else raw.replace(before, "s")
            if row.word not in known:
                bind = "".join(f" ({x} : {ty})" for x, ty in re.findall(r"\((\w+) : ([^)]*)\)", params) if x in fresh)
                text, fields, fallback = free_step(index, row, raw, bind, fresh)
                free.append(text)
                misses += fallback
                known[row.word] = index, fresh, fields
            first, names, fields = known[row.word]
            after = f"({state} {' '.join(args)})"
            theorem = f"plain{first} {before}"
            if re.search(r"\bpc\b", raw):
                theorem += " " + pc
            theorem += "".join(" " + x for x in fresh)
            for field in FIELDS:
                rhs = fields.get(field, "s." + field)
                # The same register test can preserve flags at one site and
                # forget them at another, depending on what reads them next.
                if row.flow == "branch" and field == "fl" and "fl := none" in raw:
                    rhs = "none"
                for x, y in zip(names, fresh):
                    rhs = re.sub(rf"\b{x}\b", y, rhs)
                # `rw [afterN]` would leave afterN.eq_1 in this file and in Memory.lean, and `check` refuses a name declared twice.
                proof = f"delta {state}\n  " + (f"rw [{theorem}]" if fields else "with_reducible rfl")
                local.append(f"\ntheorem {state}_{field} {params} :\n    {after}.{field} = {subst(rhs, before, pc)} := by\n  {proof}")
            if row.flow == "branch":
                local.append(branch_lemma(block, index, row, first, params, before))
            before, arity = after, len(args)
        local.append(f"\nend {path}")
    header = HEADER.format(name=name)
    if any("Claim.Memory.saved_regs" in step for step in free):
        header = header.replace("public section", "public import CertiFFI.Card.Entry.CallSafety.MemoryCall\n\npublic section")
    if any("DivideValue." in step for step in free):
        header = header.replace("public section", "public import CertiFFI.Card.Entry.CallSafety.DivideValue\n\npublic section")
    text = "\n".join([header, *free, *local, f"\nend OpenDoor.{name}.Steps.{name}\n"])
    return text, len(known) - misses, misses


def numbers(them):
    return ("instruction " if len(them) == 1 else "instructions ") + " ".join(map(str, them))


def not_here(rows, text, source):
    """What the reader must not take for done: the instructions without a plain form, and those that get no line at all."""
    out = [f"NOT PLAIN: instruction {i} ({rows[int(i)].tag}): its value stays as `paths` writes it."
           for i in re.findall(r"^-- No plain form for (\d+)", text, re.M)]
    written = {int(state[5:]) for _, block in states.PATH.findall(source) for state, _, _ in states.STATE.findall(block) if state != "out"}
    kinds = {"vector": [], "single": [], "call": [], "return": [], "other": []}
    for i, row in enumerate(rows):
        if paths.vectors.is_apart(row):
            kinds[paths.kind(row)].append(i)
        elif i not in written:
            kinds["return" if row.tag == "ret" else "call" if row.flow == "call" or row.tag in ("jump", "br", "blr") else "other"].append(i)
    where = {"vector": "vector registers: their steps `vectorN` stand in Paths.lean, see docs/by-hand/vector-registers.md",
             "single": "steps `singleN` in Paths.lean, see docs/by-hand/single-steps.md",
             "call": "a call, or a jump out of the function: a rule of the library for each, see the list that `paths` prints",
             "return": "the return: it changes no register and no memory",
             "other": "in no way of Paths.lean: `paths` says why, for example LEFT OUT or --never"}
    out += [f"NOT HERE: {numbers(them)}: {where[k]}" for k, them in kinds.items() if them]
    return out


def main(argv=None):
    # paths owns option parsing and validation. Only read the inputs needed to
    # locate the output and decode the instruction words. Keep Paths untouched.
    args = list(sys.argv[1:] if argv is None else argv)
    help_only = "-h" in args or "--help" in args
    parser = argparse.ArgumentParser(add_help=False, allow_abbrev=False)
    parser.add_argument("--elf", type=pathlib.Path)
    parser.add_argument("--function")
    parser.add_argument("--out", type=pathlib.Path, required=not help_only)
    opts, _ = parser.parse_known_args(args)
    with tempfile.TemporaryDirectory() as tmp:
        cmd = [sys.executable, "-B", "-m", paths.__name__, *args]
        cmd += ["--out", tmp]
        if not help_only and isinstance(paths.naming.parse(opts.function, "--function"), paths.naming.Span):
            paths.naming.take(opts.elf.read_bytes(), opts.function)          # Its message names what this command can do, that of `paths` more.
        result = subprocess.run(cmd, stdout=None if help_only else subprocess.DEVNULL)
        if result.returncode:
            raise SystemExit(result.returncode)
        if help_only:
            return
        data = opts.elf.read_bytes()
        name, _, _, _ = paths.naming.take(data, opts.function, [])
        relative = pathlib.Path("OpenDoor") / name / "Paths.lean"
        file = opts.out / relative
        if file.exists() and states.MARK in file.read_text(encoding="utf-8"):
            raise SystemExit(f"ERROR: {file} has lemmas from states. Run paths again without states, then run plain.")
        source = (pathlib.Path(tmp) / relative).read_text(encoding="utf-8")
    try:
        # paths already checked the ranges of constants and variables.
        if paths.shifted.movable(data):
            _, words = paths.shifted.File(data).read_one(name)
        else:
            words = paths.listing.read(opts.elf, name)[2]
        rows, _ = paths.listing.rows_of(name, words)
        text, count, misses = generate(name, rows, source)
    except (paths.Gap, ValueError) as exc:
        raise SystemExit(f"ERROR: {exc}") from None
    target = file.with_name("Plain.lean")
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(text, encoding="utf-8")
    print(f"wrote {target}\n{count} plain, {misses} not plain (different instructions, each counted once)")
    print(*not_here(rows, text, source), sep="\n")


if __name__ == "__main__":
    main()
