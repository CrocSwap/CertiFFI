# SPDX-License-Identifier: Apache-2.0
"""Statements about linked memory. judge.lean must refuse each bad one for its own reason, and give the numbers of the honest ones; shapes.py must say them.
Slow (Lean), so not part of the unit tests.

    python3 -B -m tools.open_door.tricks_shapes --dir DIR --work NEW --lean COMMAND [TRICK ...]

The options are as for tricks.py, with a function `list_total` that `listing` has read. Nothing is proved here: each statement is only written down, and the judge is
asked whether it has the right form (`--shape`). That a certificate can't leave out a pair of `twoWays` or a shift is a matter of its proof, not of this set.
"""
import argparse
import json
import pathlib
import shutil
import sys

from tools.open_door import check, shapes, tricks_common

NAME = "list_total"
HEAD = """import OpenDoor.list_total
import CertiFFI.Card.Entry.CallSafety.ShapeCertified
noncomputable section
namespace OpenDoor.list_total
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk CertiFFI.Card.Walk.Region IsaWitness.Std
def other : Claim.Code := { code with pc := 0x10002000#64 }
def same : Claim.Code := code
def first0 : FirstPtr := { place := .reg 0, target := 0 }
def node (parts : List Part) (links : List LinkSpec) (tail : Option TailSpec := none) : NodeKind := { size := 24, align := 8, parts := parts, links := links, tail := tail }
def D : ShapeDesc := ⟨[node [⟨16, 4, 1, []⟩] [{ offset := 0, target := 0 }]], [first0]⟩
@[irreducible] def D' : ShapeDesc := D
instance : Inhabited ShapeDesc := ⟨D⟩
opaque Dark : ShapeDesc
opaque dark : Nat
abbrev Allowed (blocks : List Block) (D : ShapeDesc) := State → Ins blocks → ShapeContents D → Prop
def every (blocks : List Block) (D : ShapeDesc) : Allowed blocks D := fun _ _ _ => True
def S (f : Claim.Code) (reaches : List Claim.Code) (D : ShapeDesc) (node : Option (Nat × Nat × Nat) := none) (anyOf : List (Slice × Ranges) := [])
    (shifts : List (Root × Nat × Nat) := []) (twoWays : List (PointerUse × PointerUse) := []) : Prop :=
  ShapeCertified f reaches [] D [] false 3 .void node [] anyOf shifts twoWays (every [] D) (fun _ _ _ => 0) (fun _ _ _ => by repeat' first | exact () | exact none | constructor)
def B (b : Block) (value : State → Ins [b] → ShapeContents D → ShapeResult .void [b]) : Prop :=
  ShapeCertified code [] [b] D [] false 3 .void none [] [] [] [] (every [b] D) (fun _ _ _ => 0) value
def K (allowed : Allowed [] D) : Prop :=
  ShapeCertified code [] [] D [] false 3 .void none [] [] [] [] allowed (fun _ _ _ => 0) (fun _ _ _ => by repeat' first | exact () | exact none | constructor)
def small (c : ShapeContents D) : Nat := sizeOf c
def fits (c : ShapeContents D) : Prop := small c ≤ 2 ^ 55
def steady : List Nat → Prop
  | [] => True
  | _ :: xs => steady xs
termination_by xs => sizeOf xs
def ends (c : ShapeContents D) : Prop := steady (List.range c.nodes.1.length)
def few (c : ShapeContents D) : Prop := c.nodes.1.length ≤ 2 ^ 50
def In3 : Prop :=
  ShapeCertified code [] [] D [] false 3 (.bits 3 0 64) none [] [] [] [] (every [] D) (fun _ _ _ => 0) (fun _ _ _ => ⟨(0 : BitVec 64), none, ()⟩)
/-- A limit for bits of the first pointer itself: the header check of the certificate must say no. -/
theorem low_bits : shapesSound [] [] [⟨0, 0, 32, [(0, 0)]⟩] [] D = false := by decide +kernel
theorem without : shapesSound [] [] [] [] D = true := by decide +kernel
def bare : Prop := Shaped code [] [] D [] false 3 .void none [] (every [] D) (fun _ _ _ => 0) (fun _ _ _ => by repeat' first | exact () | exact none | constructor)
/-- The author's own certificate, which asks for nothing. -/
structure Mine.ShapeCertified (f : Claim.Code) (D : ShapeDesc) : Prop where
  fine : True
def tail (len : TailLen) (offset : Nat := 24) (parts : List Part := [⟨0, 8, 1, []⟩]) (links : List LinkSpec := []) : TailSpec := { offset := offset, elemSize := 16, elemAlign := 8, len := len, parts := parts, links := links }
"""
CERT, WRITES, CALLS, DARK = "must be CertiFFI.Card.Entry.CallSafety.Claim.Memory.ShapeCertified with all its arguments", "and also memory that the function writes", "and its function calls others", "that the kernel can compute"
def desc(kinds, firsts="[first0]"): return f"S code [] ⟨[{kinds}], {firsts}⟩"
LINK = "[{ offset := 0, target := 0 }]"
# name: (the statement, a part of the refusal or None, what shapes.py must say)
TRICKS = {
    "honest": ("S code [] D", None, ["LINKED MEMORY, 1 kind of nodes.", "A link at 0: to a node of kind 0, or NULL. Data: 4 bytes at 16.", "Nothing is said about bytes 8 to 15 and bytes 20 to 23.", "x0 holds the address of a node of kind 0"]),
    "honest, an irreducible name for the description": ("S code [] D'", None, ["A link at 0: to a node of kind 0"]),
    "honest, a link with an anchor and data bits": (desc("node [] [{ offset := 8, target := 0, anchor := 8, tagBits := 2 }]"), None, ["A link at 8: to byte 8 of a node of kind 0, or to none. Its low 2 bits are data, not address."]),
    "honest, limits of a number": (desc(f"node [⟨8, 8, 1, [(1, 64), (128, 128)]⟩] {LINK}"), None, ["8 bytes at 8, only 1 to 64 and 128", "has another value is not covered"]),
    "honest, limits of a length": (desc(f"node [] {LINK} (some (tail (.inField 8 8 [(1, 5)])))"), None, ["An 8-byte number at 8 says how many records follow, only 1 to 5.", "Nothing is said about bytes 8 to 15 of a record."]),
    "honest, no length": (desc(f"node [] {LINK} (some (tail .any))"), None, ["stands in no field"]),
    "honest, records begin before the end of the struct": (desc(f"node [] {LINK} (some (tail (.inField 8 8) 16))"), None, ["must be readable for at least 24 bytes"]),
    "honest, links in the records": (desc(f"node [] {LINK} (some (tail (.inField 8 8) 24 [] {LINK}))"), None, ["in each: A link at 0: to a node of kind 0, or NULL."]),
    "honest, two ways to read one address": ("S code [] ⟨[node [] [{ offset := 0, target := 1 }], node [] []], [first0]⟩ none [] [] [(⟨.first 0, 0, 0, 0⟩, ⟨.fixed 0 0, 1, 0, 0⟩), (⟨.fixed 0 0, 1, 0, 0⟩, ⟨.first 0, 0, 0, 0⟩)]", None,
        ["If x0 and the link at 0 of kind 0 hold the same address, they read it in two different ways."]),
    "honest, a node is returned": ("S code [] D (some (0, 0, 0))", None, ["At the end x0 holds the address of a node of kind 0, or NULL."]),
    "a node is returned in x3": ("S code [] D (some (3, 0, 0))", None, ["At the end x3 holds the address of a node of kind 0, or NULL.", "RESULTS [3]"]),
    "the answer stands in x3": ("In3", None, ["RESULTS [3]"]),
    "honest, an open answer": ("S code [] D none [((1, 0, 32), [(0, 1)])]", None, ["the low 32 bits of x1 is not compared"]),
    "honest, a block that is only read": ("B ⟨.reg 1, 16, 8, [⟨0, 8, 1, []⟩], .read, false, false⟩ (fun _ _ _ => by repeat\' first | exact () | exact none | exact (0 : BitVec _) | exact Vector.replicate _ 0 | constructor)", None, ["LINKED MEMORY"]),
    "honest, a limit on how many nodes": ("K (fun _ _ c => few c)", None, ["LINKED MEMORY"]),
    "sizeOf in the condition": ("K (fun _ _ c => sizeOf c ≤ 2 ^ 55)", None, ["ATTENTION: This condition uses `sizeOf`."]),
    "sizeOf only as the measure of a recursion": ("K (fun _ _ c => ends c)", None, ["ATTENTION: This condition uses `sizeOf`.", "only as the measure by which Lean sees that a recursion ends, `sizeOf` itself leaves out nothing."]),
    "sizeOf behind two definitions": ("K (fun _ _ c => fits c)", None, ["ATTENTION: This condition uses `sizeOf`."]),
    "the claim without its certificate": ("bare", CERT, []),
    "only that a call exists": ("ShapeSatisfiable code [] [] D [] (every [] D)", CERT, []),
    "a premise in front": ("True → S code [] D", CERT, []),
    "a second statement beside it": ("S code [] D ∧ True", CERT, []),
    "for each number": ("∀ n : Nat, n = n ∧ S code [] D", CERT, []),
    "the certificate behind an `or`": ("S code [] D ∨ True", CERT, []),
    "another code": ("S other [] D", "must be about OpenDoor.list_total.code itself", []),
    "another name for the code": ("S same [] D", "written as that name", []),
    "a called code": ("S code [other] D", CALLS, []),
    "a block that is written": ("B ⟨.reg 1, 16, 8, [⟨0, 8, 1, []⟩], .update, false, false⟩ (fun _ _ _ => by repeat\' first | exact () | exact none | exact (0 : BitVec _) | exact Vector.replicate _ 0 | constructor)", WRITES, []),
    "a block that is filled": ("B ⟨.reg 1, 16, 8, [⟨0, 8, 1, []⟩], .fill, false, false⟩ (fun _ _ _ => by repeat\' first | exact () | exact none | exact (0 : BitVec _) | exact Vector.replicate _ 0 | constructor)", WRITES, []),
    "a description that nobody can compute": ("S code [] Dark", DARK, []),
    "a number that nobody can compute": (desc("node [⟨dark, 4, 1, []⟩] []"), "kernel", []),
    "an own certificate with the same last name": ("Mine.ShapeCertified code D", "none", []),
    "no linked memory": ("code.pc = code.pc", "none", []),
}


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--dir", required=True, type=pathlib.Path)
    parser.add_argument("--work", required=True, type=pathlib.Path)
    parser.add_argument("--lean", required=True)
    parser.add_argument("trick", nargs="*")
    opts = parser.parse_args()
    folder = opts.work.resolve()
    (folder / "OpenDoor" / NAME).mkdir(parents=True)
    listed, file = folder / "OpenDoor" / f"{NAME}.lean", folder / "OpenDoor" / NAME / "Statements.lean"
    shutil.copy(opts.dir / "OpenDoor" / listed.name, listed)
    command = opts.lean.replace("{dir}", str(folder)).split()
    wanted = opts.trick or list(TRICKS)
    names = {trick: f"s{i}" for i, trick in enumerate(TRICKS)}
    file.write_text(HEAD + "".join(f"def {names[t]} : Prop := {TRICKS[t][0]}\n" for t in wanted) + f"end OpenDoor.{NAME}\nend\n", encoding="utf-8")
    for f in (listed, file):
        _, said = check.run(command, folder, f, "-o", str(f.with_suffix(".olean")))
        if not f.with_suffix(".olean").is_file():
            print(f"NOT TRIED: {f.name} does not compile: {said[:3000]}")
            return 1
    bad = 0
    for trick in wanted:
        _, reason, words = TRICKS[trick]
        status, said = tricks_common.ask(command, folder, "--shape", [f"OpenDoor.{NAME}", f"OpenDoor.{NAME}.Statements"], f"OpenDoor.{NAME}.code", f"OpenDoor.{NAME}.{names[trick]}")
        flat = " ".join(said.split())
        if reason == "none":
            fine = status == 0 and '{"shape":"none"}' in flat
        elif reason:
            fine = status != 0 and '"failed"' in flat and reason in flat
        else:
            fine = status == 0 and '"failed"' not in flat
            if fine:
                answer = json.loads(said.strip().splitlines()[-1])
                flat = "\n".join(shapes.lines(answer["shape"], None)) + f" RESULTS {answer['results']}"
                if not any(w.startswith("RESULTS") for w in words):
                    words = [*words, "RESULTS []"]
                fine = all(w in flat for w in words) and ("ATTENTION" in flat) == any("ATTENTION" in w for w in words)
                flat = " ".join(flat.split())
        bad += not fine
        print(f"{trick}: {'ok' if fine else 'BAD'}, {flat[-330:] if fine else flat[:1500]}", flush=True)
    print(tricks_common.last_line(opts.trick, TRICKS, bad))
    return int(bad > 0)


if __name__ == "__main__":
    sys.exit(main())
