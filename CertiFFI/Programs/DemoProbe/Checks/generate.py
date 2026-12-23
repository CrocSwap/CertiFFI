# SPDX-License-Identifier: Apache-2.0
"""Build the array fixture and its counted fold from one instruction stream."""
import argparse
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3] / "tools"))
from walk_gen.encodings import decode, require
from walk_gen.kernel_encodings import ALL_ENCODINGS
from walk_gen.safety.array_shape import LoopShape, recognize
from walk_gen.safety.array_instance import emit, head
from walk_gen.safety.array_machine import emit_entry, emit_iteration

WORDS = (0xaa0003e3, 0xd2800000, 0xb40000a1, 0xf8408462,
         0x8b020000, 0xf1000421, 0x54ffffa1, 0xd65f03c0)
PREFIX = "CertiFFI.Programs.DemoProbe.Function"
NS = PREFIX + ".Demo.total"


def module(parent, source):
    return f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import {PREFIX}.{parent}

@[expose] public noncomputable section
namespace {NS}
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open IsaWitness.Std
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

{source}
end {NS}
end
"""


def sources(rows, shape):
    registers = head(shape, regs="g", state="s", accumulator="acc", length="n", index="i")
    words = ", ".join(f"{row.word:#010x}" for row in rows)
    yield "ArrayHead", module("TotalLayout", f"""def arrayWords : List (BitVec 32) := [{words}]

def Head (s : State) (n i : Nat) (acc : BitVec 64) (u : State) : Prop :=
  ∃ g : Vector (BitVec 64) 31, atState s g s.regs.SP_EL0 none (initial s).V u ∧
    Same s g ∧ {registers}
""")
    context = """open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open OSWitness.Machine
attribute [local instance] SveV1Closed.step_StepFacts

variable {img : Image} {plan : AccessPlan} {E : Env} {s : State} {xs : List (BitVec 64)}
"""
    yield "ArrayEntry", module("TotalEntry", f"""{context}
theorem beginLoop (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (inp : Input s xs) :
    RecordedContractN plan E (dataScope s xs) {shape.enter_cost} (site img 0)
      (site img (if xs.length == 0 then {shape.zero_target} else {shape.head})) (fun u => u = s)
      (Head s xs.length 0 {shape.zero}) := by
{emit_entry(rows, shape, preserve_from=4)}
""")
    yield "ArrayIteration", module("Gen.ArrayEntry", f"""{context}
theorem iteration (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (inp : Input s xs) (i : Nat) (hi : i < xs.length) (acc : BitVec 64) :
    RecordedContractN plan E (dataScope s xs) {shape.body_cost} (site img {shape.head})
      (site img (if i + 1 < xs.length then {shape.head} else {shape.exit}))
      (Head s xs.length i acc) (Head s xs.length (i+1) (acc + xs[i])) := by
{emit_iteration(rows, shape, preserve_from=4)}
""")
    proof = emit(rows, shape, listing="listing", site="site img",
                 enter="beginLoop l good det inp", body="iteration l good det inp",
                 head_term="Head s xs.length", xs="xs", inv="inv", model="f",
                 init="init", step="step", exit_eq="exitEq")
    yield "ArrayFold", module("Gen.ArrayIteration", f"""theorem countedFold {{img : Image}} {{plan : AccessPlan}} {{E : Env}} {{s : State}}
    {{xs : List (BitVec 64)}} (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code)
    (inp : Input s xs) (inv f : List (BitVec 64) → BitVec 64)
    (init : {shape.zero} = inv []) (step : ∀ p a, inv p + a = inv (p ++ [a]))
    (exitEq : ∀ ys, inv ys = f ys) :
    RecordedContractN plan E (dataScope s xs) ({shape.enter_cost} + xs.length * {shape.body_cost})
      (site img 0) (site img {shape.exit}) (fun u => u = s) (Head s xs.length xs.length (f xs)) := by
{proof}
""")


def render(root):
    rows = [decode("array", i, word, ALL_ENCODINGS) for i, word in enumerate(WORDS)]
    found = recognize(rows)
    require(len(found) == 1 and isinstance(found[0], LoopShape), f"unsupported array: {found}")
    dest = root.joinpath(*PREFIX.split("."), "Gen")
    dest.mkdir(parents=True, exist_ok=True)
    for name, source in sources(rows, found[0]):
        with (dest / (name + ".lean")).open("x", encoding="utf-8") as output:
            output.write(source)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(allow_abbrev=False)
    cli.add_argument("--out", type=Path, required=True)
    for flag in ("elf-v1", "elf", "launch", "rseq", "waypoint"):
        cli.add_argument("--" + flag)
    render(cli.parse_args().out)
