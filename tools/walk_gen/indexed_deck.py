# SPDX-License-Identifier: Apache-2.0
"""Compile one site-indexed alignment table for both replay and CT0."""
from .program import program
from .function_entry import lean_header, _camel_name, require


def _header(*modules):
    text = lean_header().replace(f"{program().card}.WindowFacts", "\npublic import ".join(modules))
    return text.replace(f" {program().card}.Standalone\n", "\n") + f"\nnamespace {program().card}.Standalone.Indexed\n"


def _end():
    return f"end {program().card}.Standalone.Indexed\nend\n"


def _cases(names):
    return """  simp only [texts,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with """ + "|".join(["rfl"] * len(names)) + "\n"


def _width(sym, ds):
    """Check each listing separately. Rebuild only the affected inventory."""
    n = _camel_name(sym)
    require(ds and all(type(d) is int and d in (1, 4, 8) for d in ds), f"{n}: invalid width")
    same = len(set(ds)) == 1
    expr = str(ds[0]) if same else f"(#[{','.join(map(str, ds))}] : Array Nat)[i]?.getD 8"
    return n, "_" if same else "i", expr


def emit_indexed_rows(sym, ds):
    n, arg, expr = _width(sym, ds)
    return _header(program().card+".CT0RecordedRows", f"{program().gen}.{n}") + f"""
open CT0Decode

def width{n} ({arg} : Nat) : Nat := {expr}
private theorem length{n} : {n}.count = {len(ds)} := by decide +kernel

theorem valid{n} : ∀ i < {n}.listing.count, recordedCheck (width{n} i) ({n}.listing.op i) = true := by
  have check : (List.range {n}.listing.count).all
      (fun i => recordedCheck (width{n} i) ({n}.listing.op i)) = true := by decide +kernel
  exact fun i hi => List.all_eq_true.mp check i (List.mem_range.mpr hi)
""" + _end()


def _layout(widths, *, split):
    """Actual alignment, event and store permissions remain dynamic obligations."""
    names = [_camel_name(sym) for sym in widths]
    require(names and len(set(names)) == len(names), "ambiguous or empty deck")
    imports = ([f"{program().gen}.{n}" for n in names] if split else
               [f"{program().card}.Standalone.{n}IndexedRows" for n in names])
    text = _header(program().card+".CT0RecordedPlacement", *imports)
    text += f"""
open CT0Recorded CT0Route CT0Decode CertiFFI.Card.Entry

def texts : List Listing.Text := [{','.join(n+'.listing' for n in names)}]

-- Entries are object-relative. Equal offsets in different units are common.
theorem distinctKeys : (texts.map fun l => (l.entry,l.count)).Nodup := by decide +kernel

def width (l : Listing.Text) : Nat → Nat :=
"""
    for sym, ds in widths.items():
        n, arg, expr = _width(sym, ds)
        fn = f"(fun ({arg} : Nat) => {expr})" if split else f"width{n}"
        text += f"  if l.entry = {n}.entry ∧ l.count = {n}.count then {fn} else\n"
    text += """  fun _ => 8

def access (c : Context) := planAt c width texts

theorem separated : ranges Shared.base texts = true := by decide +kernel

theorem bound {c : Context} (hc : c.base = Shared.base)
    {l : Listing.Text} (mem : l ∈ texts) :
    BoundAt (access c) c l (width l) :=
  planAt_placed (by rw [hc]; exact separated) mem

/-- Extend ordinary hits without requiring row checks on added system slots. -/
theorem extend {c : Context} {ls : List Listing.Text}
    (ok : ranges c.base ls = true) (sub : texts ⊆ ls)
    (pc : BitVec 64) (row : Listing.Op × Nat) (hit : access c pc = some row) :
    planAt c width ls pc = some row :=
  planAt_extend ok sub pc row hit
"""
    return text


def _select(names):
    text = ""
    for n in names:
        text += f"""
theorem select{n} : width {n}.listing = width{n} := by rfl
"""
    return text


def _checked(names):
    text = """
theorem checked (c : Context) : RowsChecked (access c) := by
  apply planAt_checked
  intro l mem i hi
""" + _cases(names)
    for n in names:
        text += f"  · rw [select{n}]; exact valid{n} i hi\n"
    return text


def emit_indexed_deck(widths):
    names = [_camel_name(sym) for sym in widths]
    return _layout(widths, split=False) + _select(names) + _checked(names) + _end()


def emit_indexed_replay(sym):
    n = _camel_name(sym)
    return _header("CertiFFI.Card.Interrupt.Entry.CT0ReplayPlan", f"{program().card}.Standalone.{n}IndexedRows") + f"""
open CertiFFI.Card.Interrupt.Entry.CT0ReplayPlan
theorem replay{n} : Prefix {n}.listing {n}.count width{n} := by replay_prefix
""" + _end()


def emit_indexed_dispatch(widths):
    names = [_camel_name(sym) for sym in widths]
    text = _header(program().card+".CT0ReplayDispatch", program().card+".Standalone.IndexedDeck",
                   *(f"{program().card}.Standalone.{n}IndexedReplay" for n in names))
    return text + _dispatch(names) + _end()


def _dispatch(names):
    text = f"""
open CT0Route CertiFFI.Card.Interrupt.Entry.CT0ReplayPlan {program().card}.CT0ReplayPlan

theorem prefixes : ∀ l ∈ texts, Prefix l l.count (width l) := by
  intro l mem
""" + _cases(names)
    for n in names:
        text += f"  · rw [select{n}]; exact replay{n}\n"
    return text + """
theorem dispatch (c : Context) : Dispatch (access c) :=
  dispatchPlanAt c prefixes
"""


def emit_family_decks(widths, families, *, replay=True):
    """Check one family at a time while preserving the full plan interface.

    The layout uses the same width expressions as each listing. Each select
    theorem checks their agreement by reduction. Expensive listing checks
    live outside this shared module, so their cache keys stay unchanged.
    """
    require(families.keys() == widths.keys(), "incomplete family assignment")
    groups = {}
    for sym in widths:
        family = families[sym]
        require(family.isascii() and family.isalpha() and family[0].isupper(), "bad family name")
        groups.setdefault(family, []).append(_camel_name(sym))
    base = program().card + ".Standalone."
    files = {"IndexedLayout": _layout(widths, split=True) + _end()}
    for family, names in groups.items():
        scope = family+"Deck"
        mod = "Indexed"+scope
        deck = _header(base+"IndexedLayout", *(base+n+"IndexedRows" for n in names))
        deck += _select(names)
        deck += f"""
namespace {scope}
open CT0Recorded CT0Route CT0Decode CertiFFI.Card.Entry

def texts : List Listing.Text := [{','.join(n+'.listing' for n in names)}]

def access (c : Context) := planAt c Indexed.width texts

theorem included : texts ⊆ Indexed.texts := by
  simp only [texts, List.cons_subset, List.nil_subset, and_true]
  repeat' apply And.intro
  all_goals simp only [Indexed.texts, List.mem_cons, eq_self, or_true, true_or]

theorem separated : ranges Shared.base texts = true := by decide +kernel

theorem bound {{c : Context}} (hc : c.base = Shared.base)
    {{l : Listing.Text}} (mem : l ∈ texts) :
    BoundAt (access c) c l (Indexed.width l) :=
  planAt_placed (by rw [hc]; exact separated) mem

theorem extend {{c : Context}} (hc : c.base = Shared.base)
    (pc : BitVec 64) (row : Listing.Op × Nat) (hit : access c pc = some row) :
    Indexed.access c pc = some row :=
  planAt_extend (by rw [hc]; exact Indexed.separated) included pc row hit
"""
        files[mod] = deck + _checked(names) + f"end {scope}\n" + _end()
        if not replay:
            continue
        dispatch = _header(program().card+".CT0ReplayDispatch", base+mod,
                           *(base+n+"IndexedReplay" for n in names))
        files["Indexed"+family+"Dispatch"] = (dispatch + f"namespace {scope}\n" +
                                               _dispatch(names) + f"end {scope}\n" + _end())
    names = [_camel_name(sym) for sym in widths]
    deck = _header(*(base+"Indexed"+f+"Deck" for f in groups))
    dispatch = _header(base+"IndexedDeck", *(base+"Indexed"+f+"Dispatch" for f in groups))
    files["IndexedDeck"] = deck + "open CT0Recorded CT0Route CT0Decode CertiFFI.Card.Entry\n" + _checked(names) + _end()
    if replay:
        files["IndexedDispatch"] = dispatch + _dispatch(names) + _end()
    return files
