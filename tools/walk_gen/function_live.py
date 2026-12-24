# SPDX-License-Identifier: Apache-2.0
"""Lift actual linked code into the live environment and a stopped child image."""
from .program import program
from .function_entry import lean_header, _camel_name, require


def _children(p):
    return tuple(dict.fromkeys(c for _, c in p.calls))


def _closure(plan, plans):
    seen, order = set(), []

    def visit(sym):
        require(sym in plans and sym not in seen, "unknown or recursive live dependency")
        if sym not in order:
            seen.add(sym)
            for c in _children(plans[sym]):
                visit(c)
            order.append(sym)
            seen.remove(sym)

    visit(plan.spec.symbol)
    return order


def emit_live(plan, plans):
    """One module per scheduled function, one certificate per distinct descendant."""
    order = _closure(plan, plans)
    root = order.pop()
    name = _camel_name(root)
    ns = f"{program().card}.Standalone.{name}.Live"
    direct = _children(plan)
    imports = [f"{program().card}.LivePlacement", f"{program().gen}.{name}Blocks"]
    imports += [f"{program().card}.Standalone.{_camel_name(c)}Live" for c in direct]
    hdr = lean_header().replace(f"{program().card}.WindowFacts", "\npublic import ".join(imports))
    text = hdr + f"""
namespace {ns}
open CertiFFI.Card.Entry

abbrev origin := base {name}.listing + {name}.entry
abbrev loc (i : Nat) := origin + BitVec.ofNat 64 (4 * i)

theorem low : origin.toNat + 4 * {name}.count ≤ 2^55 :=
  Shared.textLow {name}.listing (by decide +kernel)

structure Clear (stop : VA) : Prop where
  here : ∀ i < {name}.count, loc i ≠ stop
"""
    for sym in direct:
        c = _camel_name(sym)
        text += f"  in{c} : Standalone.{c}.Live.Clear stop\n"
    text += f"""
variable {{E : Env}} {{stop : VA}}

theorem lookup (h : LinkedCode E) (i : Nat) (hi : i < {name}.count) :
    E.code (loc i) ({name}.words i) :=
  h _ _ (Shared.code {name}.listing (by repeat first | exact .head _ | apply List.Mem.tail) i hi)

theorem Clear.lookup (clear : Clear stop) (h : LinkedCode E) (i : Nat) (hi : i < {name}.count) :
    (stopAt E stop).code (loc i) ({name}.words i) :=
  ⟨Live.lookup h i hi,clear.here i hi⟩

theorem codeOfLookup (get : ∀ i < {name}.count, E.code (loc i) ({name}.words i)) :
    {name}Blocks.CodeAt E (base {name}.listing) := by
  first
  | exact get
  | exact ⟨fun i hi => get i
      ((by decide +kernel : ∀ k ∈ {name}Blocks.blockIndices, k < {name}.count) i hi),
      fun i hi => ⟨_,get i hi⟩⟩

theorem code (h : LinkedCode E) : {name}Blocks.CodeAt E (base {name}.listing) :=
  codeOfLookup (lookup h)

theorem Clear.code (clear : Clear stop) (h : LinkedCode E) :
    {name}Blocks.CodeAt (stopAt E stop) (base {name}.listing) :=
  codeOfLookup (clear.lookup h)
"""
    for sym in order:
        c = _camel_name(sym)
        args = [f"separateText Standalone.{c}.Live.low low (Shared.textApart {c}.listing {name}.listing (by decide +kernel)) j hj"]
        args += [f"childClear_{_camel_name(k)} j hj" for k in _children(plans[sym])]
        text += f"""
theorem childClear_{c} (j : Nat) (hj : j < {name}.count) :
    Standalone.{c}.Live.Clear (loc j) :=
  ⟨{','.join(args)}⟩
"""
    return text + f"\nend {ns}\nend\n"


def emit_clear(plan, plans):
    """Incoming-only callers need not generate their whole live code closure.

    Check each unique reachable range once. Build Clear from the leaves up
    so shared descendants do not duplicate either the tests or the proofs.
    """
    order = _closure(plan, plans)
    name = _camel_name(order[-1])
    ns = f"{program().card}.Standalone.{name}"
    hdr = lean_header().replace(f"{program().card}.WindowFacts", ns+"Live")
    terms = ["k < 2^23"]
    names = ["bound"]
    proofs = []
    for sym in order:
        c = _camel_name(sym)
        origin = f"Shared.locate {c}.listing"
        terms.append(f"({origin} + 4 * {c}.listing.count ≤ k ∨ k + 4 ≤ {origin})")
        names.append("away" + c)
        children = ", ".join("ok" + _camel_name(k) for k in _children(plans[sym]))
        proofs.append(f"""  have ok{c} : Standalone.{c}.Live.Clear stop := by
    refine ⟨?_{", " + children if children else ""}⟩
    simpa only [show BitVec.ofNat 64 (4 * 0) = 0#64 from rfl, BitVec.add_zero] using
      (separateText (y := stop) (n := 1) Standalone.{c}.Live.low
        (Shared.Offset.low4 bound) (Shared.Offset.apart {c}.listing bound away{c}) 0 (by decide))""")
    # Each range contributes one And, one Or and two comparisons to
    # Decidable synthesis, in addition to the initial address bound.
    size = 1 + 4 * len(order)
    scope = (f"set_option synthInstance.maxSize {max(512, size)} in\n"
             if size > 128 else "")
    return hdr + f"""
namespace {ns}.Live

{scope}def outside (k : Nat) : Bool :=
  decide (""" + " ∧\n    ".join(terms) + f""")

{scope}theorem clearAt (stop : VA) {{k : Nat}} [Shared.Offset stop k] (h : outside k = true) : Clear stop := by
  unfold outside at h
  obtain ⟨{','.join(names)}⟩ := of_decide_eq_true h
""" + "\n".join(proofs) + f"""
  exact ok{name}

end {ns}.Live
end
"""
