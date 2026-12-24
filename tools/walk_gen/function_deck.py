# SPDX-License-Identifier: Apache-2.0
"""Place the pilot closure on a single PC-indexed access plan."""
from .program import program
from .function_entry import lean_header, _camel_name


def emit_deck(plans):
    names = [_camel_name(sym) for sym in plans]
    imports = [f"{program().card}.CT0RecordedPlan"] + [f"{program().card}.Standalone.{n}Joint" for n in names]
    text = lean_header().replace(f"public import {program().card}.WindowFacts",
                          "\n".join("public import " + i for i in imports))
    text += f"""
namespace {program().card}.Standalone.Deck
open CT0Recorded CT0Route CT0Decode CertiFFI.Card.Entry

def deck : List Listing.Text := [{','.join(n+'.listing' for n in names)}]
def accessPlan (c : Context) : AccessPlan := planFor c (fun _ => 8) deck

theorem separated : ranges Shared.base deck = true := by decide +kernel

private def supports (op : Listing.Op) : Bool :=
  match CertiFFI.Card.Entry.shape op with
  | .unsupported => false
  | .noData => pilotCheck op
  | .memory _ => pilotCheck op && pilotAlign op == 8

private def valid (l : Listing.Text) :=
  (List.range l.count).all fun i => supports (l.op i) && (l.op i).encode == l.words i

"""
    for n in names:
        text += f"private theorem valid{n} : valid {n}.listing = true := by decide +kernel\n"
    text += """
private theorem listed {l : Listing.Text} (mem : l ∈ deck) : valid l = true := by
  simp only [deck,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with """ + "|".join(["rfl"] * len(names)) + "\n"
    for n in names:
        text += f"  · exact valid{n}\n"
    text += """
theorem covered (c : Context) : Covered (accessPlan c) := by
  apply planFor_covered
  intro l mem k hk
  have h := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp (listed mem) k (List.mem_range.mpr hk))
  have support := h.1
  unfold supports at support
  split at support
  · contradiction
  · exact ⟨support,.inr (by assumption)⟩
  simp only [Bool.and_eq_true,beq_iff_eq] at support
  exact ⟨support.1,.inl support.2.symm⟩

variable (c : Context) (hc : c.base = Shared.base)
include hc
private theorem bound {l : Listing.Text} (mem : l ∈ deck) (i : Nat) (hi : i < l.count) :
    accessPlan c (Shared.base l + l.entry + BitVec.ofNat 64 (4 * i)) = some (l.op i,8) := by
  have ok : ranges c.base deck = true := by rw [hc]; exact separated
  have row := planFor_placed (align := fun _ => 8) ok mem i hi
  rw [Context.pc,ite_eq_right (Nat.ne_of_lt hi),hc] at row
  exact row
"""
    def fields(sym):
        n = _camel_name(sym)
        head = f"bound c hc (l := {n}.listing) (by unfold deck; repeat first | exact .head _ | apply List.Mem.tail)"
        return "⟨" + ",".join([head] + [fields(child) for _, child in plans[sym].calls]) + "⟩"
    for sym, n in zip(plans, names):
        text += f"\ntheorem rows{n} : Standalone.{n}.Rows (accessPlan c) :=\n  {fields(sym)}\n"
    return text + f"\nend {program().card}.Standalone.Deck\nend\n"


def emit_replay(sym):
    n = _camel_name(sym)
    text = lean_header().replace(f"public import {program().card}.WindowFacts",
                          f"public import CertiFFI.Card.Interrupt.Entry.CT0ReplayPlan\npublic import {program().card}.Standalone.{n}Joint")
    return text + f"""namespace {program().card}.Standalone.Deck
open CertiFFI.Card.Interrupt.Entry.CT0ReplayPlan
theorem replay{n} : Prefix {n}.listing {n}.count := by replay_prefix
end {program().card}.Standalone.Deck
end
"""


def emit_dispatch(plans):
    names = [_camel_name(sym) for sym in plans]
    imports = [f"{program().card}.CT0ReplayDispatch", f"{program().card}.CT0TableProjections", f"{program().card}.Standalone.Deck"]
    imports += [f"{program().card}.Standalone.{n}Replay" for n in names]
    text = lean_header().replace(f"public import {program().card}.WindowFacts",
                          "\n".join("public import " + i for i in imports))
    text += f"""
namespace {program().card}.Standalone.Deck
open CT0Route CertiFFI.Card.Interrupt.Entry.CT0ReplayPlan {program().card}.CT0ReplayPlan

theorem replay (c : Context) : Dispatch (accessPlan c) := by
  apply dispatch
  intro l mem
  simp only [deck,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with """ + "|".join(["rfl"] * len(names)) + "\n"
    for n in names:
        text += f"  · exact replay{n}\n"
    return text + f"end {program().card}.Standalone.Deck\nend\n"
