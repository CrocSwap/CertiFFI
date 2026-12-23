# SPDX-License-Identifier: Apache-2.0
"""Project a registered prologue's reached snapshot to the first direct call."""
from textwrap import indent

from generate import PROGRAM, require
from walk_gen.ct0 import _camel_name


def equation(name, lhs, base, off, proof):
    require(isinstance(proof, str) and proof.strip(), "missing projection proof")
    return f"  have {name} : {lhs} = {base} + BitVec.ofInt 64 ({off}) :=\n" + indent(proof, "    ") + "\n"


def emit(caller, data, row):
    from walk_gen.safety.equations import projections
    plan = data.plan
    word = plan.blocks[0].end
    require(row["caller"] == caller and row["word"] == word and
            row["count"] == 1 and row["guard"] == 0 and
            all(w["guard"] == 0 for w in row["windows"]), "not an unconditional initial call")
    eq = projections(plan.rows, data.steps, data.snapshots[0])
    terms = equation("eqSP", "t.sp", "sp", row["sp"], eq.sp(word))
    for a in row["args"]:
        j, root = a["reg"], a["root"]
        require(a["source"] == "root" and a["stride"] == 0 and a["width"] == 64 and
                0 <= root <= 31, "expected plain entry root")
        base = f"g[{root-1}]" if root else "sp"
        terms += equation(f"eqX{j}", f"t.g[{j}]", base, a["off"], eq.arg(word, j))
    terms += data.ready(row, sp="eqSP", reg=lambda j, width: f"eqX{j}")
    name = _camel_name(plan.spec.symbol)
    ns = PROGRAM.kernel + ".CallSafety.Gen"
    instance = "context (fun _ => 0) (fun _ => False)"
    return f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import {ns}.Prefix{caller}
public import {ns}.Rows{caller}
public import CertiFFI.Card.Entry.CallSafety.Prepare
public import CertiFFI.Card.Entry.CallSafety.TransferOps

@[expose] public noncomputable section
namespace {ns}
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.KitMem
open {PROGRAM.card} {PROGRAM.gen}.{name}Blocks
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

theorem ready{caller}_{word} {{E : Env}} {{P : BitVec 64 → Prop}}
    {{z : Standalone.{name}.Args}} {{s u : State}}
    (h : Standalone.{name}.Ready E P z s)
    (p : Return.Prefix E {word} (locate {caller} + BitVec.ofNat 64 (4 * {word})) s (snapshot{caller} s) u)
    (mem : Standalone.Mapped P u) :
    Assembly.Ready ({instance}) row{caller}_{word} 0 p := by
  let ctx := {instance}
  let base := Shared.base {PROGRAM.gen}.{name}.listing
  let g := s.regs.gpr
  let sp := s.regs.SP_EL0
  let fl : Option (BitVec 4) := none
  let V := el0ReadByte? (seeReset s)
  let t := block0_out base g sp fl V
{terms}  exact ready

end {ns}
end
"""
