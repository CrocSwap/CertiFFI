# SPDX-License-Identifier: Apache-2.0
"""Discharge unary scalar domains at actual call-block snapshots."""
import re

from .encodings import require


def predicate(scalar):
    parts = scalar.domain.split()
    require(len(parts) == 2 and parts[1] == scalar.name and
            re.fullmatch(r"\w+(?:\.\w+)*", parts[0]), "expected unary scalar domain")
    return parts[0]


def live_word(rows, block, scalar, data):
    """Follow W MOV back to the block input or a W CSEL EQ of two literals.

    The latter is independent of NZCV. For the former the caller owes
    membership at the *actual* input register, even after an earlier BL.
    """
    pred, r, k = predicate(scalar), scalar.reg, block.idx
    require(scalar.bits == 32, "expected low-word domain")
    reg = r
    defs = ["snap", f"block{k}_out", "LogicalShift.Orr.operands", "WordResult.mov", "WordResult.read"]
    text = f"""  have domain{r} : {pred} (WordResult.low snap.g[{r}]).toNat := by
"""
    for i in reversed(range(block.start, block.end)):
        tag, f = rows[i].tag, rows[i].fields
        if tag in ("strU", "strbU", "stp"):
            continue
        require(tag in ("orr", "addImm", "subImm", "movz", "csel"), "unsupported word transfer")
        if tag in ("addImm", "subImm") and f[1] == 31:
            continue
        dest = f[1] if tag in ("addImm", "subImm") else f[-1]
        if dest == reg and tag == "csel":
            _, rm, cond, rn, rd = f
            require(f[0] == cond == 0 and max(rm, rn) < 31 and i >= block.start + 2 and
                    all(row.tag == "movz" and row.fields[0] == 0 for row in rows[i-2:i])
                    and {row.fields[-1] for row in rows[i-2:i]} == {rn, rm},
                    "expected CSEL EQ from W literals")
            # Keep the flags abstract. Kernel-check both alternatives.
            text += f"""    have choose (p : VA) (g : Vector (BitVec 64) 31) (sp : VA) (f : BitVec 4) :
        IsaWitness.Release.Export.KitL1.selectU false false (Conditional.Csel.operands ⟨0,{rm},0,{rn},{rd}⟩) (snapRegs p g sp f) =
          (if Sail.BitVec.extractLsb f 2 2 == 1#1 then WordResult.low g[{rn}] else WordResult.low g[{rm}]).setWidth 64 := by
      change (if Sail.BitVec.extractLsb f 2 2 == 1#1 then WordResult.low (IsaWitness.Release.Export.KitL1.gprVec (snapRegs p g sp f))[{rn}]
        else WordResult.low (IsaWitness.Release.Export.KitL1.gprVec (snapRegs p g sp f))[{rm}]).setWidth 64 = _
      simp [IsaWitness.Release.Export.KitL1.gprVec,snapRegs]
    have selected : {pred} (WordResult.low (b{k}_g_{i+1} {data})[{rd}]).toNat := by
      have wide (x : BitVec 32) (n : BitVec 16) :
          MoveWide.moveResult .MoveWideOp_Z 0#2 n x =
          MoveWide.moveResult .MoveWideOp_Z 0#2 n 0#32 := rfl
      unfold b{k}_g_{i+1}
      rw [choose]
      simp (disch := decide) [Conditional.Csel.operands,WordResult.low_widen,b{k}_g_{i},b{k}_g_{i-1},
        IsaWitness.Release.Export.KitL1.moveWideG,WordResult.read,wide]
      <;> split <;> unfold {pred} <;> decide +kernel
    simp (disch := decide) [{','.join(defs)},selected]
"""
            return "", text
        defs.append(f"b{k}_g_{i+1}")
        if dest == reg:
            require(tag == "orr" and f[:2] == (0, 0) and f[3:5] == (0, 31) and f[2] < 31,
                    "expected W MOV for live scalar")
            reg = f[2]
    require(block.start, "missing block input for scalar domain")
    param = f"\n    (savedDomain{r} : {pred} (WordResult.low r.regs.gpr[{reg}]).toNat)"
    return param, text + f"    simp (disch := decide) [{','.join(defs)},savedDomain{r}]\n"


def masked_index(rows, block, scalar):
    """Prove a strict range from the last X AND immediate, for any source GPR.

    Restrict to an unrotated low mask. Lean checks the decoded mask against
    the bound independently of the generator's early rejection.
    """
    parts = scalar.domain.split()
    require(len(parts) == 3 and parts[:2] == [scalar.name, "<"] and
            re.fullmatch(r"[1-9][0-9]*", parts[2]), "expected strict scalar bound")
    limit, r, k = int(parts[2]), scalar.reg, block.idx
    require(scalar.bits == 64 and block.start < block.end and
            rows[block.end-1].tag == "andImm", "expected final X AND immediate")
    sf, n, rot, imms, src, dst = rows[block.end-1].fields
    require((sf, n, rot) == (1, 1, 0) and 0 <= imms < 63 and 0 <= src < 31 and dst == r,
            "expected unrotated low mask in scalar register")
    require((1 << (imms + 1)) <= limit, "AND mask exceeds scalar range")
    return "", f"""  have domain{r} : (snap.g[{r}].extractLsb' 0 64).toNat < {limit} := by
    have masked (g : Vector (BitVec 64) 31) (w : Nat) (hw : w = 64)
        (m : BitVec w) (hm : m.toNat < {limit}) :
        (Sail.BitVec.zeroExtend (IsaWitness.Release.Export.KitL1.logicalImmG .LogicalOp_AND {src}#5 m g) 64).toNat < {limit} := by
      subst w
      have val : Sail.BitVec.zeroExtend (IsaWitness.Release.Export.KitL1.logicalImmG .LogicalOp_AND {src}#5 m g) 64 =
          g[{src}] &&& m := by
        unfold IsaWitness.Release.Export.KitL1.logicalImmG Sail.BitVec.zeroExtend IsaWitness.Release.Export.KitL1.logicalOperandG
        simp only [BitVec.setWidth_eq]
        rfl
      rw [val,BitVec.toNat_and]
      exact Nat.lt_of_le_of_lt Nat.and_le_right hm
    simp only [snap,block{k}_out,b{k}_g_{block.end}]
    rw [getElem_setIfInBounds_eq' _ (by decide) (by decide),BitVec.extractLsb'_eq_self]
    exact masked _ _ (by decide) _ (by decide +kernel)
"""
