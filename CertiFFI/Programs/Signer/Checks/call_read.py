# SPDX-License-Identifier: Apache-2.0
"""Expose both live reads of a checked byte-input leaf, retaining the execution."""
from generate import PROGRAM, require
from walk_gen.ct0 import _camel_name
from walk_gen.function_entry import layout


def fixture_residue(row, caller):
    arg, = [a for a in row["args"] if a["reg"] == 1]
    require(arg["source"] == "root" and arg["width"] == 64 and not arg["stride"],
            "requires a fixed input pointer")
    # Stack roots are 16-aligned. Buffer roots are numbered from one.
    _, slots = layout(caller, caller.frame)
    base = slots[arg["root"] - 1] if arg["root"] else 0
    return (base + arg["off"]) % 8


def emit(row, specs, *, interior=False):
    """Called after call_visit has checked the child schedule and byte layout."""
    c, w, t = (row[k] for k in ("caller", "word", "target"))
    caller, target = specs[c], specs[t]
    shape = [(b.reg, b.mode, b.size, b.align, b.active) for b in target.buffers]
    require(shape == [(0, "w", 32, 8, "True"), (1, "r", 32, 1, "True")]
            and row["depth"] == 0, "requires a byte-input leaf")
    residue = fixture_residue(row, caller)
    owner, child = (_camel_name(s.symbol) for s in (caller, target))
    key = f"{c}_{w}"
    ns = PROGRAM.kernel + ".CallSafety"
    if interior:
        start = f"∃ k t u, To{key}.Reached c P a s k t u ∧"
        count, snap, intro = "k", "t", "k,t,u,prior"
    else:
        start = "∃ u,"
        count, snap, intro = str(w), f"(snapshot{c} s)", "u"
    fixture = f"(Standalone.{owner}.fixture Shared.args.ret)"
    return f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import {ns}.Gen.Visit{key}
public import {ns}.ByteReads

@[expose] public noncomputable section
namespace {ns}.Gen.Read{key}
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open {PROGRAM.kernel} CertiFFI.Programs.Signer.Function.Card.CTKernel
open Shared.FunctionEntry Standalone OSWitness.Machine
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open Visit{key}
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

def Observed (c : CT0Route.Context) (P : VA → Prop) (a : Standalone.{owner}.Args)
    (s : State) (r : Nat) :=
  let z := childArgs a
  {start} ∃ p : Return.Prefix env {count} Visit{key}.pc s {snap} u,
    Recorded (EnvelopePlan.access c) env P {count} s u ∧ ∃ src dst out,
    Assembly.Visit ctx row{key} 0 p (EnvelopePlan.access c) P (cost z+1)
      (admitted P z u) (Assembly.Outcome env (cost z) (result P z u)) src dst out ∧
    out = Assembly.returnedSnap dst ∧
    Return.Prefix env ({count}+(cost z+1)) (Visit{key}.pc+4#64) s out dst ∧
    Recorded (EnvelopePlan.access c) env P ({count}+(cost z+1)) s dst ∧
    ∃ bs mid, Standalone.{child}.Input env z src bs ∧
      ByteReads.Reads src z.p1 bs ∧ src.regs.gpr[1].toNat % 8 = r ∧
      Run env (cost z - 1) src mid ∧ At env (Standalone.{child}.Live.loc (cost z - 1)) mid ∧
      Standalone.{child}.Result z src bs mid ∧
      (Run env 1 mid dst ∧ RetPost mid dst CalleeFrame.retX30Fields) ∧
      Standalone.Returns env P z.p0 z.stack 0 u dst

theorem project {{c : CT0Route.Context}} {{P : VA → Prop}} {{a : Standalone.{owner}.Args}}
    {{s : State}} (h : Checked c P a s) :
    Observed c P a s ((childArgs a).p1.toNat % 8) := by
  obtain ⟨{intro},p,log,src,dst,out,visit,res,view,resume,record⟩ := h
  obtain ⟨bs,mid,entry,body,atMid,post,last,ret⟩ := res
  have reads := ByteReads.ofBuffer entry.2.2.1 entry.2.2.2.1
  exact ⟨{intro},p,log,src,dst,out,visit,view,resume,record,bs,mid,entry,reads,
    congrArg (fun v : BitVec 64 => v.toNat % 8) reads.pointer,body,atMid,post,last,ret⟩

theorem fixtureResidue : (childArgs {fixture}).p1.toNat % 8 = {residue} := by decide +kernel

theorem inhabitedReads (i : Fin 2) :
    Observed ((Entries.{caller.symbol}).site.context i) scope
      {fixture} ((Entries.{caller.symbol}).site.start i) {residue} := by
  have h := project (inhabitedVisit i)
  rw [fixtureResidue] at h
  exact h

end {ns}.Gen.Read{key}
end
"""
