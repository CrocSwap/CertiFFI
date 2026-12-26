"""Division by a constant: which functions need the rules, and the steps that apply them."""

LIBRARY = "CertiFFI.Card.Entry.CallSafety.DivideValue"
COMPARE = "CertiFFI.Card.Entry.CallSafety.CompareValue"
PRODUCTS = ("umaddl", "smaddl", "umulh", "smulh", "msub")
# Arithmetic on constants. Lean computes these without unfolding the numbers.
GROUND = ", ".join([*(f"BitVec.reduce{x}" for x in (
    "SetWidth", "SignExtend", "AllOnes", "HShiftLeft", "ShiftLeft", "ShiftLeftZeroExtend", "ShiftLeftShiftLeft",
    "Not", "And", "Or", "XOr", "Add", "Sub", "Neg", "OfNat")),
    *(f"Nat.reduce{x}" for x in ("Sub", "Add", "Pow", "Mul", "Div")),
    "BitVec.truncate_eq_setWidth", "BitVec.zeroExtend_eq_setWidth", "BitVec.ofNat_eq_ofNat"])
WIDTHS = ", ".join(f"BitVec.setWidth_setWidth_of_le _ (by decide : {n} ≤ {w})" for n, w in ((64, 128), (32, 128), (32, 64)))


def _rules(*names):
    return ", ".join(f"{LIBRARY}.{name}" for name in names)


# One spelling for sums and products with constants.
CONSTANTS = _rules("shiftNumber", "constantLast", "addProduct", "productAdd", "productSub", "products")
# A negative factor. This waits until the divisions are found.
NEGATIVE = _rules("negativeProduct", "addNegative", "negativeAdd")
# The products of the machine as products of bit vectors, before anything rewrites their factors.
MACHINE = (_rules("byteField", "halfField", "umulh", "smulh", "umaddl", "smaddl", "msub64", "msub32", "madd32")
           + f", Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', {GROUND}, "
           "BitVec.zero_add, BitVec.add_zero, BitVec.zero_or, BitVec.or_zero, BitVec.sub_zero, BitVec.setWidth_eq")
# One product, one shift: join two shifts, and add a number that the multiplier had no room for.
LINKS = (_rules("numberLast", "numberLastInt", "highShift", "addNumber", "addNumber'", "subNumber")
         + f", {CONSTANTS}, {LIBRARY}.widen _ (by decide : 32 ≤ 64), {GROUND}")
HALVES = _rules("halfShift", "twoShifts") + f", {GROUND}"
SIGNS = _rules("sign32", "sign32Neg", "sign64", "sign64Neg")
DIVIDE = ("BitVec.zero_sub, " + _rules("rounded", "rounded'", "shifted", "unsigned", "quotientShift", "shiftQuotient", "signed",
                 "signedNeg", "powerOf", "halfOf", "powerRemainder", "divisor")
          + f", {COMPARE}.signFill, BitVec.reduceToInt, {GROUND}, BitVec.setWidth_eq, {WIDTHS}")
NUMBERS = _rules("numberDiv", "numberMod", "integerDiv", "integerMod", "negativeDivisor")
FINISH = (f"{NUMBERS}, {CONSTANTS}, {NEGATIVE}, " + _rules("foldRemainder", "foldRemainderInt", "cancelSign", "cancelSignNeg")
          + f", BitVec.sub_add_cancel, BitVec.reduceToInt, BitVec.reduceOfInt, BitVec.ule_eq_decide, BitVec.ult_eq_decide, "
          f"BitVec.sle_eq_decide, BitVec.slt_eq_decide, decide_eq_true_eq, {GROUND}")
EXPAND = _rules("remainder", "remainderInt", "constantLast")
# `rfl` with unfolding would count up to the divisor.
ARITH = ("bv_omega | (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_udiv, "
          "BitVec.toNat_umod, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_sub, "
          "BitVec.toNat_mul, BitVec.toNat_neg, BitVec.toNat_ushiftRight, BitVec.lt_def, BitVec.le_def, Nat.reducePow, "
          "Nat.reduceMod, Nat.reduceDiv, Nat.reduceSub, Nat.shiftRight_eq_div_pow] at *; omega)")
# An equality with several signed quotients can be a sum with a different order
# of terms. Keep the quotients as words. Rewriting to Nat and calling omega here
# can take minutes before the author gets a goal. Only from three different
# quotients on, so one division and a proposed answer stay on the usual path.
# This text stands in the author file, where the check of its syntax allows no
# `run_tac`. Two times fail_if_success: a test that leaves the goal as it is.
# A quotient that stands only inside a counted one goes with it and is not counted.
# generalize can add an unused variable if the pattern is absent. A counted
# quotient must occur in the goal, so its new variable cannot be cleared.
_QUOTIENT = "(generalize BitVec.sdiv _ _ = {0}; fail_if_success clear {0})"
MANY_SIGNED = f"(fail_if_success (fail_if_success ({'; '.join(_QUOTIENT.format(q) for q in ('q1', 'q2', 'q3'))})))"
# Normalize complementary tests and split each decision once. The split and
# ring step follow speed-proofs' ring.patch. Keep a failed branch visible here
# so the outer first cannot retry the same arithmetic under a different name.
SIGNED_SUM = (f"({MANY_SIGNED}; (try simp only [← Int.not_lt, ← BitVec.not_lt, ite_not]); "
              "(repeat' (split <;> (try simp only [*, ite_true, ite_false, not_true_eq_false, not_false_eq_true]))) "
              "<;> (first | grind only | skip))")
LINEAR = f"first | with_reducible rfl | {ARITH}"
CLOSE = (f"first | done | with_reducible rfl | {SIGNED_SUM} | {ARITH} | (simp only [BitVec.add_comm, BitVec.mul_comm]; done) | "
         f"((try simp (disch := decide +kernel) only [{EXPAND}]); (try generalize BitVec.sdiv _ _ = q); (repeat' split) <;> {LINEAR})")

# omega can search for many minutes in sums of products of variables. A sum in another order needs no search.
SUMS = ("have sums : ∀ {w : Nat} (x y z : BitVec w), x + (y + z) = y + (x + z) := "
        "(by intro w x y z; rw [← BitVec.add_assoc, BitVec.add_comm x y, BitVec.add_assoc]); "
        "have factors : ∀ {w : Nat} (x y z : BitVec w), x * (y * z) = y * (x * z) := "
        "(by intro w x y z; rw [← BitVec.mul_assoc, BitVec.mul_comm x y, BitVec.mul_assoc]); "
        "simp only [BitVec.add_comm, BitVec.add_assoc, sums, BitVec.mul_comm, BitVec.mul_assoc, factors]")
QUICK = f"first | done | with_reducible rfl | ({SUMS}; done)"
# For decisions about products. omega may only see names for the products, and nested shifts take it minutes.
# NAMED loses what a product is, so it comes last.
# generalize also succeeds if there is nothing to name, conv does not.
_PRODUCT = "(_ * _ : BitVec _)"
NAMED = "(try simp only [BitVec.mul_comm]); " + "".join(
    f"(try ((conv in {x} => skip); generalize {x} = {name})); "
    for x, name in ((f"{_PRODUCT} / _", "q"), (_PRODUCT, "p"), (_PRODUCT, "p'"))) + (
    f"(conv in ite _ _ _ => skip); (fail_if_success conv in {_PRODUCT} => skip); "
    "(fail_if_success conv in (_ : BitVec _) >>> (_ : Nat) => skip)")
ORDER = (f"{QUICK} | ((try simp (disch := decide +kernel) only [{EXPAND}]); (repeat' split) <;> {QUICK}) "
         f"| ({NAMED}; (repeat' split) <;> bv_omega)")
# Above this number of combinations of decisions CLOSE takes a minute or more.
FEW = 32


def multiplies(rows):
    """Whether the code multiplies two registers into which it never loads a constant."""
    constants = {31, *(row.fields[-1] for row in rows if row.tag in ("movz", "movn", "movk")
                       or row.tag == "orrImm" and row.fields[-2] == 31)}
    return any(constants.isdisjoint((row.fields[0] if row.tag in ("umulh", "smulh") else row.fields[-4], row.fields[-2]))
               for row in rows if row.tag in ("madd", *PRODUCTS))


def closing(rows, cases):
    """How to close the goal after the division steps."""
    return QUICK if cases > FEW else ORDER if multiplies(rows) else CLOSE


def divides(rows):
    """Whether the code may divide by a constant: a wide or 32-bit product, or a signed shift to the right."""
    tags = {row.tag for row in rows}
    shifts = any(row.tag == "sbfm" and row.fields[2] and row.fields[3] == (63 if row.fields[0] else 31) for row in rows)
    return (shifts or not tags.isdisjoint(PRODUCTS) or {"madd", "ubfm"} <= tags
            or any(row.tag == "madd" and not row.fields[0] for row in rows)
            or "csneg" in tags and not tags.isdisjoint(("andImm", "andShift")))


def steps(fn, model, plain, words, keep=False):
    """Show the value as a division. This leaves a goal unless the two sides become equal.

    keep: a proof by hand may need to know that a narrow argument is the low part of its register.
    """
    named = "".join(f"; (try generalize {f'low_{x} : ' * keep}BitVec.setWidth {bits} {x} = {x})" for x, bits in words.items())
    return (f"unfold {fn}.scalarValue; (try unfold {fn}.branchTaken); (try unfold {fn}.onTaken); (try unfold {fn}.onFall); "
            f"(try simp (disch := decide +kernel) only [{MACHINE}]); (try simp only [{plain}]){named}; (try simp (disch := decide +kernel) only [{LINKS}]); "
            f"(try simp only [{HALVES}]); (try simp (disch := decide +kernel) only [{SIGNS}]); "
            f"(try simp (disch := decide +kernel) only [{DIVIDE}]); "
            f"(try simp (disch := decide +kernel) only [{model}, {FINISH}])")


def tactic(fn, model, plain, words, regular, closing=CLOSE, hidden=False):
    """Try the division, then the regular steps. Otherwise leave the goal with the divisions in it.

    hidden: some definitions of the author cannot be unfolded by name, so only a full rfl can close such a goal.
    """
    shown = steps(fn, model, plain, words)
    if not hidden:
        regular = regular.replace("| rfl", "| with_reducible rfl")
    # A model written in the steps of the code is equal as it stands. The simplifier would copy each `let` value
    # to every place where it is used. If the two differ, this first attempt ends in about a second.
    # `model` is a list for simp, with the helpers of the author behind the model. unfold wants no commas.
    names = model.replace(",", "")
    same = f"unfold {fn}.scalarValue {names}; with_reducible rfl"
    return f"first | ({same}) | ({shown}; {closing}) | (({regular}); done) | ({shown})"
