# SPDX-License-Identifier: Apache-2.0
"""Decode a single manifest extent and render its placed path contracts."""


def listing_header(rows, namespace):
    # The default arm is RET X30. Only omit a final word that actually matches it.
    end = len(rows)
    if end and rows[-1].tag == "ret" and rows[-1].fields == (30,):
        end -= 1
    from ..render import operand
    ops = "\n".join(f"  | {i} => {operand(row)}" for i, row in enumerate(rows[:end]))
    words = ", ".join(f"{row.word:#010x}" for row in rows)
    return f"""import CertiFFI.Card.Walk.OpStepBranch
import CertiFFI.Card.Walk.OpStepCompare
import CertiFFI.Card.Walk.OpStepNop
import CertiFFI.Card.Walk.OpStepScalar
import CertiFFI.Card.Walk.OpStepSigned
import CertiFFI.Card.Entry.CallSafety.LoopEnd
import CertiFFI.Card.Entry.CallSafety.LoopBranch
import CertiFFI.Card.Entry.CallSafety.LoopArray
import CertiFFI.Card.Entry.CallSafety.LoadPost
import CertiFFI.Card.Entry.CallSafety.Return

noncomputable section
namespace {namespace}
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

"""


def manifest_rows(path, tool, encodings=None):
    """Validate the unique entry extent and feed its decoded words to the emitter."""
    import json
    import struct
    from ..encodings import decode, require
    from .compose import ENCODINGS
    from .wire import _unique, validate

    path = path.resolve()
    m = json.loads(path.read_text(), object_pairs_hook=_unique)
    _, data = validate(m, path.parent, tool)
    require(len(m["extents"]) == 1, "expected one function extent")
    block, = m["extents"]
    require(m["entry"] == [block["i"], 0], "entry must start the extent")
    words = struct.unpack_from(f'<{block["size"] // 4}I', data, block["file"])
    rows = tuple(decode("input", i, w, encodings or ENCODINGS) for i, w in enumerate(words))
    return rows


def emit(program, namespace, *, finish=True, probes=False):
    """Standalone Lean source for a composed program, including its decoded words."""
    import re
    from .compose import scalar_imports
    if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", namespace):
        raise ValueError("expected a simple Lean namespace")
    from . import loop_pair
    def width(step):
        if step.tag in loop_pair.TAGS:
            return loop_pair.alignment(program.rows[step.word])
        return step.access[1]
    widths = "".join(f"  | {step.word} => {width(step)}\n"
                     for block in program.blocks for step in block.steps if step.access)
    source = [*("import " + name for name in scalar_imports(program)),
              "import CertiFFI.Card.Entry.CallSafety.ByteAccess",
              "import CertiFFI.Card.Entry.CallSafety.Finish",
              "import CertiFFI.Card.Entry.CallSafety.LoopJoin",
              listing_header(program.rows, namespace) + f"""
def width : Nat → Nat
{widths}  | _ => 1
abbrev site (img : BitVec 64) := Layout.pc img listing
abbrev Loaded (img : BitVec 64) (plan : AccessPlan) (E : Env) :=
  Layout.Placed plan E img listing width"""]
    if any(step.tag == "stpPre" for block in program.blocks for step in block.steps):
        source.insert(0, "import CertiFFI.Card.Entry.CallSafety.SavePair")
    if any(step.tag == "stpPost" for block in program.blocks for step in block.steps):
        source.insert(0, "import CertiFFI.Card.Walk.OpStepSys")
    source.extend(program.render(path, finish=finish) for path in program.paths)
    source.append(f"end {namespace}\nend")
    if probes:
        for i, path in enumerate(program.paths):
            source.append(f"#print axioms {namespace}.path{i}.body")
            if finish and path.returns:
                source.append(f"#print axioms {namespace}.path{i}.finish")
    return "\n".join(source) + "\n"
