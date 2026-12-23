# SPDX-License-Identifier: Apache-2.0
"""Find a counted fill whose prefix survives through an indexed load."""
from . import frame, local_array
from .local_values import fill_value
from .loop_skeleton import Unsupported


def reaching_fill(rows, word):
    """Require one filling exit on all paths, with no intervening alias.

    Initialized cells alone do not justify using the original fill function.
    Walk backwards to the first overlapping write on each path. Only a
    fallthrough from a counted latch establishes a complete prefix.
    """
    layout = frame.infer(rows, index_bound=local_array.index_bound)
    plan = local_array.infer_locals(rows, layout)
    read = plan.sites.get(word) if plan else None
    if read is None or read.store or read.bound is None:
        raise Unsupported(f"word {word}: expected indexed local read")

    incoming = {i: [] for i in plan.before}
    exits = {}
    for i in incoming:
        for j in rows[i].targets:
            incoming[j].append(i)
        site = plan.sites.get(i)
        if site and site.store and site.bound and site.bound.latch is not None:
            exits[site.bound.latch] = i

    pending = [word]
    seen = set()
    sources = set()
    while pending:
        j = pending.pop()
        if j in seen:
            continue
        seen.add(j)
        if j == 0:
            raise Unsupported(f"word {word}: path without counted fill")
        for i in incoming[j]:
            if i in exits and j == i + 1:
                fill = plan.sites[exits[i]]
                if fill.first == read.first and read.last <= fill.last:
                    sources.add(exits[i])
                    continue
            site = plan.sites.get(i)
            if site and site.store and site.first <= read.last and read.first <= site.last:
                raise Unsupported(f"word {word}: possible overwrite at word {i}")
            pending.append(i)
    if len(sources) != 1:
        raise Unsupported(f"word {word}: no unique counted fill")
    return fill_value(rows, plan, sources.pop())


def render_prefix(rows, word):
    """Emit the memory obligation for a counted fill and immediate masked read.

    V k is the actual memory before store k, with V count at loop exit.
    The execution proof supplies the patch equations and the two operands.
    """
    fill = reaching_fill(rows, word)
    layout = frame.infer(rows, index_bound=local_array.index_bound)
    access = layout.accesses[word]
    mask = rows[word - 1]
    if (word != fill.word + 5 or mask.tag != "andImm" or mask.fields[0] != 1
            or layout.accesses[fill.word].offset != access.offset):
        raise Unsupported(f"word {word}: expected immediate 64-bit masked read")
    depth = access.depth
    count = fill.count
    index = f"(x &&& {access.bound.count - 1}#64)"
    operand = " (v : BitVec 64)" if fill.kind == "invariant" else ""
    value = fill.render("v")
    result = {"counter": index, "invariant": "v", "zero": "0#64"}[fill.kind]
    finish = ("simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using read"
              if fill.kind == "counter" else "exact read")
    return f"""import CertiFFI.Card.Entry.CallSafety.LocalValues

open CertiFFI.Card.Walk (Bytes patch)
open CertiFFI.Card.Entry.CallSafety.Saved (Spill)
open CertiFFI.Card.Entry.CallSafety.LocalArray

theorem localRead{word} (V : Nat → Bytes) (sp x : BitVec 64){operand}
    (below : {depth} ≤ sp.toNat) (low : sp.toNat ≤ 2^55)
    (step : ∀ k : Nat, k < {count} →
      V (k+1) = patch (V k) (slot sp {depth} k) 8
        (fun j => ({value} k).extractLsb' (8*j) 8)) :
    Spill (V {count}) (base sp {depth} + ({index} <<< (3 : Nat))) 8 {result} := by
  have live (k : Nat) (hk : k ≤ {count}) :
      Live (V k) sp {depth} {depth} {count} (prefixValues {value} k) := by
    induction k with
    | zero => exact start (V 0) below low (Nat.le_refl _) (by decide)
    | succ k ih =>
      have room : k < {count} := hk
      rw [step k room]
      exact (ih (Nat.le_of_lt room)).pushPrefix room (x := {value} k) rfl
  have valid : {index}.toNat < {count} := by local_array_value
  have read := (live {count} (Nat.le_refl _)).readPrefix {index} valid
  {finish}
"""
