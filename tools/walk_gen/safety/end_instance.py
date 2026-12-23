# SPDX-License-Identifier: Apache-2.0
"""Render a standalone conditional machine theorem for a decoded end fold."""
from .array_machine import emit_entry, emit_iteration, _fields
from .end_fold import bind
from ..record_sites import plain_guard


def emit(rows):
    s = bind(rows)
    b, a, p, e = s.base, s.accumulator, s.cursor, s.limit
    kept = max(a, p, s.element) + 1
    begin = emit_entry(rows, s, preserve_from=kept)
    step = emit_iteration(rows, s, preserve_from=kept)
    ops = "\n".join(f"  | {i} => .{row.tag} {_fields(rows,i)}"
                    for i, row in enumerate(rows[:-1]))
    words = ", ".join(f"{row.word:#010x}" for row in rows)
    return f"""import CertiFFI.Card.Entry.CallSafety.LoopEnd
import CertiFFI.Card.Entry.CallSafety.LoopBranch
import CertiFFI.Card.Entry.CallSafety.LoopArray
import CertiFFI.Card.Entry.CallSafety.LoadPost
import CertiFFI.Card.Entry.CallSafety.Return

noncomputable section
namespace EndInstance
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open OSWitness.Machine
attribute [local instance] SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

def ops : Nat → Listing.Op
{ops}
  | _ => .ret retX30Fields

def listing : Listing.Text where
  entry := 0
  count := {len(rows)}
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

theorem decoded : (List.range listing.count).map listing.words = [{words}] := by
  decide +kernel

def width (i : Nat) : Nat := if i = {s.head} then 8 else 1
abbrev site (img : BitVec 64) := Layout.pc img listing
abbrev Loaded (img : BitVec 64) (plan : AccessPlan) (E : Env) :=
  Layout.Placed plan E img listing width

def initial (s : State) : StateSnap :=
  ⟨s.regs.gpr, s.regs.SP_EL0, none, Translate.el0ReadByte? (seeReset s)⟩

theorem startSnap (s : State) : atSnap s (initial s) s :=
  ⟨.refl _, rfl, rfl, trivial, fun _ _ => rfl⟩

def addr (base : BitVec 64) (i : Nat) := base + BitVec.ofNat 64 (8 * i)

def dataScope (s : State) (xs : List (BitVec 64)) (q : BitVec 64) : Prop :=
  ∃ i < 8 * xs.length, q = s.regs.gpr[{b}] + BitVec.ofNat 64 i

structure Input (s : State) (xs : List (BitVec 64)) : Prop where
  limit : s.regs.gpr[{e}] = addr s.regs.gpr[{b}] xs.length
  low : s.regs.gpr[{b}].toNat + 8 * xs.length ≤ 2^55
  aligned : s.regs.gpr[{b}].toNat % 8 = 0
  read : ∀ i (hi : i < xs.length),
    ReadOK s (initial s).V (addr s.regs.gpr[{b}] i) 8 xs[i]

variable {{img : BitVec 64}} {{plan : AccessPlan}} {{E : Env}} {{s : State}} {{xs : List (BitVec 64)}}

theorem Input.span (inp : Input s xs) {{i : Nat}} (hi : i < xs.length) :
    SpanAt (dataScope s xs) (addr s.regs.gpr[{b}] i) 8 8 := by
  have whole : SpanAt (dataScope s xs) s.regs.gpr[{b}] (8 * xs.length) 8 :=
    ⟨inp.low, inp.aligned, fun j h => ⟨j,h,rfl⟩⟩
  apply whole.narrow (8 * i) (by omega) rfl
  have := inp.low
  have := inp.aligned
  change (s.regs.gpr[{b}] + BitVec.ofNat 64 (8 * i)).toNat % 8 = 0
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

def Same (s : State) (g : Vector (BitVec 64) 31) : Prop :=
  ∀ j (hj : j < 31), {kept} ≤ j → g[j] = s.regs.gpr[j]

def Head (s : State) (n i : Nat) (acc : BitVec 64) (u : State) : Prop :=
  ∃ g : Vector (BitVec 64) 31, atState s g s.regs.SP_EL0 none (initial s).V u ∧
    Same s g ∧ g[{a}] = acc ∧ g[{e}] = addr s.regs.gpr[{b}] n ∧ g[{p}] = addr s.regs.gpr[{b}] i

theorem recordReg {{i : Nat}} {{u v : State}} {{P : BitVec 64 → Prop}}
    (l : Loaded img plan E) (det : CodeDet E.code) (hi : i < {len(rows)})
    (start : At E (site img i) u) (pathRun : Run E 1 u v)
    (plain : {plain_guard("(ops i).encode")})
    (nr : CardNoRetry.NonRaiserWord (ops i).encode = true)
    (nd : CertiFFI.Card.Entry.shape (ops i) = .noData) :
    Recorded plan E P 1 u v :=
  Recorded.noData pathRun det start (op := ops i) (l.code i hi) (l.planAt i hi) plain nr nd

theorem beginLoop (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (inp : Input s xs) :
    RecordedContractN plan E (dataScope s xs) 4 (site img 0)
      (site img (if xs.length == 0 then 8 else 4)) (fun u => u = s)
      (Head s xs.length 0 0) := by
{begin}

theorem iteration (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (inp : Input s xs) (i : Nat) (hi : i < xs.length) (acc : BitVec 64) :
    RecordedContractN plan E (dataScope s xs) 4 (site img 4)
      (site img (if i + 1 < xs.length then 4 else 8))
      (Head s xs.length i acc) (Head s xs.length (i+1) (acc ^^^ xs[i])) := by
{step}

def model (xs : List (BitVec 64)) := xs.foldl (· ^^^ ·) 0

theorem counted (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (inp : Input s xs) :
    RecordedContractN plan E (dataScope s xs) (4 + xs.length * 4) (site img 0)
      (site img 8) (fun u => u = s) (Head s xs.length xs.length (model xs)) := by
  refine Loop.array (enterCost := 4) (head := site img 4) xs model model (· ^^^ ·) 0
    (Head s xs.length) (Head s xs.length xs.length) 4 rfl ?_ (fun _ => rfl) ?_ ?_ ?_ ?_
  · intro ys y
    simp [model,List.foldl_append]
  · intro h
    simpa [h] using beginLoop l good det inp
  · intro h
    simpa [Nat.ne_of_gt h] using beginLoop l good det inp
  · intro i hi
    simpa [hi] using iteration l good det inp i (by omega) (model (xs.take i))
  · intro i hi
    simpa [hi] using iteration l good det inp i (by omega) (model (xs.take i))

theorem returned (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (inp : Input s xs) (start : At E img s) (low : E.ret.toNat < 2^55) (lr : s.regs.gpr[30] = E.ret) :
    ∃ dst, Run E (5 + 4 * xs.length) s dst ∧
      Recorded plan E (dataScope s xs) (5 + 4 * xs.length) s dst ∧
      dst.regs._PC = E.ret ∧ Head s xs.length xs.length (model xs) dst := by
  have first : At E (site img 0) s := by simpa [site,Layout.pc,listing] using start
  obtain ⟨u,pathRun,atRet,⟨g,snap,preserved,value,limit,cursor⟩,log⟩ := counted l good det inp s first rfl
  let t : StateSnap := ⟨g,s.regs.SP_EL0,none,(initial s).V⟩
  have pre : Return.Prefix E (4 + xs.length * 4) (site img 8) s t u :=
    ⟨pathRun.toSysRun,atRet,snap⟩
  have row : Return.RetRow plan E (site img 8) :=
    ⟨l.code 8 (by decide), width 8, l.planAt 8 (by decide)⟩
  obtain ⟨dst,_,stop,out,ret,trace⟩ := Return.terminal (scope := dataScope s xs)
    good det row pre low ((preserved 30 (by decide) (by decide)).trans lr)
  rw [show 5 + 4 * xs.length = 4 + xs.length * 4 + 1 by omega]
  exact ⟨dst,pathRun.append ret,log.append trace,stop,g,out,preserved,value,limit,cursor⟩

end EndInstance
end
"""


def from_manifest(path, tool):
    """Validate the unique entry extent and feed its decoded words to the emitter."""
    import json
    import struct
    from ..encodings import decode, require
    from ..kernel_encodings import ALL_ENCODINGS
    from .wire import _unique, validate

    path = path.resolve()
    m = json.loads(path.read_text(), object_pairs_hook=_unique)
    _, data = validate(m, path.parent, tool)
    require(len(m["extents"]) == 1, "expected one function extent")
    block, = m["extents"]
    require(m["entry"] == [block["i"], 0], "entry must start the extent")
    words = struct.unpack_from(f'<{block["size"] // 4}I', data, block["file"])
    rows = tuple(decode("input", i, w, ALL_ENCODINGS) for i, w in enumerate(words))
    return emit(rows)


if __name__ == "__main__":
    import argparse
    from pathlib import Path

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest", type=Path, required=True)
    parser.add_argument("--tool", required=True)
    args = parser.parse_args()
    print(from_manifest(args.manifest, args.tool), end="")
