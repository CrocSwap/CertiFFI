# SPDX-License-Identifier: Apache-2.0
"""Recorded indexed stack steps for a counted fill and masked lookup."""
from dataclasses import dataclass

from . import frame, local_array, loop_memory
from .compose_listing import emit
from .local_read import reaching_fill
from .loop_skeleton import Unsupported


def _edge(rows, i, depth, count):
    row = rows[i]
    reg = row.fields[1]
    r = f"a.g[{reg}]"
    write = row.tag == "strReg"
    value = None if write else f"f {r}.toNat"
    address = f"slot sp {depth} {r}.toNat"
    post = loop_memory.result(row, "a", address, value)
    proof = loop_memory.step(row, i, pre="a", post="z", address=address,
                             addr_eq="loc", span="span", perm="perm", data=value,
                             stack="aligned")
    size = f"{r}.toNat" if write else str(count)
    if write:
        stored = ("0#64" if row.fields[-1] == 31 else f"a.g[{row.fields[-1]}]")
        eq = f"\n    (stored : {stored} = f {size})"
        extra = f" ∧\n      Live z.V sp {depth} {depth} {count} (prefixValues f ({size} + 1))"
        grants = f"""  obtain ⟨span,perm⟩ := slotGrant (k := {size}) grant cover (by omega)"""
        reg_eq = ("simp [IsaWitness.Forms.Impl.LdstKit.storeData, IsaWitness.Release.Export.KitL1.onGpr]"
                  if row.fields[-1] == 31 else
                  f"exact IsaWitness.Release.Export.Entry.CallSafety.Versions.storeReg a.g {row.fields[-1]} (by decide)")
        finish = f"""  refine ⟨mem, ?_⟩
  have dataEq : IsaWitness.Forms.Impl.LdstKit.storeData 64 {row.fields[-1]}
      (IsaWitness.Release.Export.KitL1.onGpr a.g) = {stored} := by {reg_eq}
  dsimp only [z]
  rw [dataEq]
  exact live.pushPrefix hi stored"""
    else:
        eq = extra = ""
        grants = f"""  have facts := live.readGrant grant cover {r} hi
  rw [scaledSlot] at facts
  obtain ⟨span,perm⟩ := facts"""
        finish = "  exact mem"
    return f"""
theorem edge{i} (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (s : State) (a : StateSnap) (sp : BitVec 64) (P : BitVec 64 → Prop)
    (f : Nat → BitVec 64) (atBase : a.sp = base sp {depth})
    (grant : ByteBudget E s (base sp {depth}) {depth})
    (cover : ∀ j < {depth}, P (base sp {depth} + BitVec.ofNat 64 j))
    (live : Live a.V sp {depth} {depth} {count} (prefixValues f {size}))
    (hi : {r}.toNat < {count}){eq} :
    let z := {post}
    RecordedContractN plan E P 1 (site img {i}) (site img {i+1}) (atSnap s a) (atSnap s z){extra} := by
  let z := {post}
  have aligned : stackOK a.sp 31 := by
    intro _
    rw [atBase]
    simpa using grant.alignBits 0 (by decide)
  have loc : {loop_memory.effective(row, "a")} = {address} := by
    have off : regOffsetG {reg} 3 3 a.g = {r} <<< (3 : Nat) :=
      CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.KitLoadReg.regOff_uxtx
        {reg} 3 (by decide) (IsaWitness.Release.Export.KitL1.onGpr a.g)
    rw [off]
    change a.sp + _ = _
    rw [atBase, scaledSlot]
{grants}
{proof}
{finish}
"""


@dataclass(frozen=True)
class LocalLoop:
    head: int
    count: int
    depth: int
    read: int


def local_loop(rows, word):
    fill = reaching_fill(rows, word)
    layout = frame.infer(rows, index_bound=local_array.index_bound)
    depth = layout.depth[word]
    if (word != fill.word + 5 or rows[word-1].tag != "andImm"
            or layout.depth[fill.word] != depth):
        raise Unsupported(f"word {word}: expected immediate masked read")
    if set(layout.accesses) != {fill.word, word}:
        raise Unsupported("expected a single fill and lookup")
    return LocalLoop(fill.word, fill.count, depth, word)


def render_steps(rows, word, namespace):
    from .compose import compose
    program = compose(rows, local_read=word)
    loop = program.skeleton
    words = (loop.head, word)
    end = f"end {namespace}\nend\n"
    listing = emit(program, namespace, finish=True).removesuffix(end)
    imports = """import CertiFFI.Card.Entry.CallSafety.LocalAccess
import CertiFFI.Card.Entry.CallSafety.VersionSnapshots
import CertiFFI.Card.Walk.Uxtx
"""
    context = """
open CertiFFI.Card.Entry.CallSafety.LocalArray
variable {img : BitVec 64} {plan : AccessPlan} {E : Env}
"""
    steps = "".join(_edge(rows, i, loop.depth, loop.count) for i in words)
    return imports + listing + context + steps + end

def normalize_setup(i, row, pre, rhs, proof):
    """Normalize the stack adjustment and zero counter once at entry.

    Keeping moveWideG and addSubImmU in every later snapshot can cause
    kernel reduction of the full constant instruction semantics at joins.
    """
    if row.tag == "subImm" and row.fields[:3] == (1, 31, 31) and row.fields[4] == 0:
        depth = row.fields[3]
        rhs = f"⟨{pre}.g, {pre}.sp - {depth}#64, {pre}.fl, {pre}.V⟩"
        proof += f"\n  rw [IsaWitness.Release.Export.KitL1.addSubImmU_val64 _ _ _ rfl] at s{i}"
    if row.tag == "movz" and row.fields[:3] == (1, 0, 0):
        rd = row.fields[3]
        rhs = f"⟨{pre}.g.setIfInBounds {rd} 0#64, {pre}.sp, {pre}.fl, {pre}.V⟩"
        proof += f"\n  rw [Transfer.zeroX] at s{i}"
    return rhs, proof
