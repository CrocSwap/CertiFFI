# SPDX-License-Identifier: Apache-2.0
"""Trials for the lines AREAS MUST LIE APART in the answer of `check`: statements of the library's form with different areas, and what a reader must be told about each.
None is proved: only the conditions are read, by the same functions of judge.lean that `check` uses, and printed by the same function of check.py.

    python3 -B -m tools.open_door.tricks_areas --dir NEW --lean "COMMAND {dir}"

NEW is a folder that does not exist yet. COMMAND is as for `check`."""
import argparse
import json
import pathlib
import subprocess
import sys
import tempfile

from . import check

HEAD = """import CertiFFI.Card.Entry.CallSafety.JointClaim
noncomputable section
namespace OpenDoor.areas
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory
def at_ (r : Nat) (u : Use) : Block := ⟨.reg r, 8, 8, [⟨0, 8, 1, []⟩], u, false, false⟩
def behind (r : Nat) (u : Use) : Block := ⟨.stored (.reg r) 8, 8, 8, [⟨0, 8, 1, []⟩], u, false, false⟩
def text (r : Nat) (u : Use) : ArrayArg := ⟨1, .reg r, .upTo [(0, 0)] none, u⟩
def null (r : Nat) (u : Use) : Block := ⟨.reg r, 8, 8, [⟨0, 8, 1, []⟩], u, true, false⟩
def numbers (r : Nat) (u : Use) : ArrayArg := ⟨4, .after (.reg r) 16, .reg 7, u⟩
def local_ : Block := ⟨.belowSP 16, 8, 8, [⟨0, 8, 1, []⟩], .update, false, false⟩
"""
FORM = "def {} := fun (f : Code) v => Works f [] {} {} [] {} false 18 .void [] (fun _ _ _ => True) (fun _ _ _ => {}) none v\n"
START = "AREAS MUST LIE APART: the statement says nothing about a call in which an area that the function writes ({}) shares a byte with another area of the statement. Two areas that are only read may overlap."
POINTER = "  So a call that gives the same pointer, other than NULL, for two of them, one of them written, is not covered"
LAST = "  Say it in your answer, too."
X0, X1, X2, STACK = "the memory at x0", "the memory at x1", "the memory at x2", "the stack that the function uses"
# name: (blocks, arrays, meet, stack, the lines)
TRIALS = {
    "two_written": ("[at_ 0 .update, at_ 1 .update]", "[]", "[]", 0, [START.format(f"{X0} and {X1}"), POINTER + ".", LAST]),
    "written_and_read": ("[at_ 0 .update, at_ 1 .read]", "[]", "[]", 0, [START.format(X0), POINTER + ".", LAST]),
    "filled_and_text": ("[at_ 0 .fill]", "[text 1 .read]", "[]", 0, [START.format(X0), POINTER + ".", LAST]),
    "text_written": ("[at_ 0 .read]", "[text 1 .update]", "[]", 0, [START.format(X1), POINTER + ".", LAST]),
    "two_read": ("[at_ 0 .read, at_ 1 .read]", "[]", "[]", 0, []),
    "one_written": ("[at_ 0 .update]", "[]", "[]", 0, []),
    "two_read_and_stack": ("[at_ 0 .read, at_ 1 .read]", "[]", "[]", 32, [START.format(STACK), LAST]),
    "written_and_stack": ("[at_ 0 .update]", "[]", "[]", 32, [START.format(f"{STACK} and {X0}"), LAST]),
    "nothing_but_stack": ("[]", "[]", "[]", 32, []),
    "same": ("[at_ 0 .update, at_ 1 .read]", "[]", "[(1, 2, .same)]", 0, [START.format(X0), f"  {X0} and {X1} may be one and the same area, but not overlap in another way.", LAST]),
    "any": ("[at_ 0 .update, at_ 1 .read]", "[]", "[(1, 2, .any)]", 0, []),
    "any_and_a_third": ("[at_ 0 .update, at_ 1 .read]", "[text 2 .read]", "[(1, 2, .any)]", 0,
                        [START.format(X0), POINTER + ", but for these pairs:", f"  {X0} and {X1} may overlap in any way.", LAST]),
    "behind_a_pointer": ("[at_ 0 .read, behind 0 .update]", "[]", "[]", 0, [START.format("the memory at the address that stands in memory at x0 + 8"), POINTER + ".", LAST]),
}
# name: (blocks, arrays, the line on NULL), all without `meet` and stack
BUFFER = "A call in which {} is NULL (0) is covered only if that struct has no buffer there, or one of 0 bytes."
NEVER, EMPTY, SAY = "A call in which {} is NULL (0) is not covered.", "A call in which {} is NULL (0) is covered at most if that array has no elements.", " The statement does not say what the function does then. Say it in your answer, too."
NULLS = {
    "null_never": ("[at_ 0 .read]", "[]", NEVER.format("x0")),
    "null_covered": ("[null 0 .read]", "[]", ""),
    "null_of_two": ("[null 0 .read, at_ 1 .read]", "[]", NEVER.format("x1")),
    "null_text": ("[]", "[text 2 .read]", NEVER.format("x2")),
    "null_array_behind_its_pointer": ("[]", "[numbers 1 .read]", EMPTY.format("x1")),
    "null_both": ("[at_ 0 .read, at_ 1 .read]", "[numbers 1 .read, numbers 2 .read]", NEVER.format("x0 or x1") + " " + EMPTY.format("x2")),
    # `null` for x0 does not help here: with x0 = 0 the second address counts as 0, too, and that struct must be there.
    "null_behind_a_pointer": ("[null 0 .read, behind 0 .read]", "[]", NEVER.format("x0 or the address that stands in memory at x0 + 8")),
    "null_two_steps": ("[⟨.stored (.stored (.reg 0) 8) 16, 8, 8, [⟨0, 8, 1, []⟩], .read, false, false⟩]", "[]",
                       NEVER.format("x0 or the address that stands in memory at x0 + 8 or the address that stands in memory at the address that stands in memory at x0 + 8 + 16")),
    "null_behind_our_stack": ("[⟨.stored (.belowSP 16) 0, 8, 8, [⟨0, 8, 1, []⟩], .read, false, false⟩]", "[]", NEVER.format("the address that stands in memory at the stack pointer - 16")),
    "null_text_with_a_limit": ("[]", "[⟨1, .reg 2, .upTo [(0, 0)] (some (.reg 3)), .read⟩]", EMPTY.format("x2")),
    "null_covered_behind_a_pointer": ("[null 0 .read, ⟨.stored (.reg 0) 8, 8, 8, [⟨0, 8, 1, []⟩], .read, true, false⟩]", "[]", ""),
    "null_on_our_stack": ("[local_]", "[]", ""),
}
# The joint claim, its header alone. name: (fields, the lines)
JOINT = {
    "joint_read": ("blocks := [at_ 0 .read]", [NULL_X0 := f"NULL: {NEVER.format('x0')}{SAY}"]),
    "joint_errno": ("errno := true, blocks := [at_ 0 .read]", [NULL_X0, START.format("the 4 bytes of `errno`"), POINTER + ".", LAST]),
    "joint_nullable": ("arrays := [text 0 .read, text 1 .read], nullable := [1]", [NULL_X0]),
    "joint_coded": ("blocks := [at_ 1 .read], coded := [⟨.reg 0, fun _ => none⟩]", [f"NULL: {NEVER.format('x1 or x0')}{SAY}"]),
    "joint_coded_behind": ("blocks := [null 0 .read], coded := [⟨.stored (.reg 0) 8, fun _ => none⟩]", [f"NULL: {NEVER.format('x0 or the address that stands in memory at x0 + 8')}{SAY}"]),
    "joint_struct_texts": ("structs := [⟨⟨.reg 2, 16, 8, [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩], .read, false, false⟩, .is (.reg 1), [8], false, []⟩]",
                           [f"NULL: {NEVER.format('the pointer at offset 8 of a struct of the array at x2')} {EMPTY.format('x2')}{SAY}"]),
    "joint_structs": ("structs := [⟨at_ 2 .read, .is (.reg 1), [], false, []⟩]", [f"NULL: {EMPTY.format('x2')}{SAY}"]),
    # The pointer of a buffer may be NULL where its struct says 0 bytes, so it must not stand among those that are never NULL. The buffers are only read: alone they need no line, beside an area that is written they are "another area".
    "joint_struct_buffers": ("structs := [⟨⟨.reg 2, 16, 8, [⟨0, 8, 1, []⟩, ⟨8, 4, 1, []⟩, ⟨12, 4, 1, []⟩], .read, false, false⟩, .is (.reg 1), [], false, [⟨0, (8, 4), none⟩]⟩]", [f"NULL: {EMPTY.format('x2')} {BUFFER.format('the pointer at offset 0 of a struct of the array at x2')}{SAY}"]),
    "joint_struct_buffers_only": ("structs := [⟨⟨.reg 2, 16, 8, [⟨0, 8, 1, []⟩, ⟨8, 4, 1, []⟩, ⟨12, 4, 1, []⟩], .read, false, false⟩, .is (.reg 1), [], false, [⟨0, (8, 4), some (12, 4, [(1, 1)])⟩]⟩]", [f"NULL: {EMPTY.format('x2')} {BUFFER.format('the pointer at offset 0 of a struct of the array at x2')}{SAY}"]),
    "joint_struct_buffers_written": ("blocks := [at_ 0 .update], structs := [⟨⟨.reg 2, 16, 8, [⟨0, 8, 1, []⟩, ⟨8, 4, 1, []⟩, ⟨12, 4, 1, []⟩], .read, false, false⟩, .is (.reg 1), [], false, [⟨0, (8, 4), none⟩]⟩]",
                                     [f"NULL: {NEVER.format('x0')} {EMPTY.format('x2')} {BUFFER.format('the pointer at offset 0 of a struct of the array at x2')}{SAY}", START.format("the memory at x0"), POINTER + ".", LAST]),
    "joint_struct_buffers_behind_a_variable": ("structs := [⟨at_ 2 .read, .is (.reg 1), [], false, unknown⟩]", check.null_lines("unknown") + check.area_lines("unknown")),
}
# name: (the claim, the (array, registers) of the lines on lengths, and those of the lines on limits, if any). A claim without its last arguments is enough: only its numbers are read.
WORKS = "Works f [] [] {} [] [] false 18 .void [] (fun _ _ _ => True) (fun _ _ _ => 0) none v"
COUNTS = {
    "count_reg": (WORKS.format("[⟨4, .reg 0, .reg 1, .read⟩]"), [("the array at x0", "x1")]),
    "count_two": (WORKS.format("[numbers 1 .read, ⟨1, .reg 2, .reg 3, .fill⟩]"), [("the array at x1 + 16", "x7"), ("the array at x2", "x3")]),
    "count_sum": (WORKS.format("[⟨1, .reg 0, .sum 1 [(2, 3), (1, 4)], .read⟩]"), [("the array at x0", "x3 and x4")]),
    "count_computed_64": (WORKS.format("[⟨1, .reg 0, .computed (.reg 1 64 false) 7 8 1, .read⟩]"), [("the array at x0", "x1")]),
    "count_computed_32": (WORKS.format("[⟨1, .reg 0, .computed (.reg 1 32 true) 7 8 1, .read⟩]"), []),
    "count_fixed_and_text": (WORKS.format("[⟨4, .reg 0, .fixed 4, .read⟩, text 1 .read]"), []),
    "count_end_pointer": (WORKS.format("[⟨4, .reg 0, .endAt 1, .read⟩]"), []),
    "count_limit": (WORKS.format("[⟨1, .reg 0, .upTo [(0, 0)] (some (.reg 1)), .read⟩]"), [], [("the array at x0", "x1")]),
    "count_limit_alone": (WORKS.format("[⟨1, .reg 0, .upTo [] (some (.reg 1)), .read⟩]"), [("the array at x0", "x1")]),
    "count_limit_addresses": (WORKS.format("[⟨1, .reg 0, .upTo [(0, 0)] (some (.minus 2 1)), .read⟩]"), []),
    "count_length_and_limit": (WORKS.format("[⟨4, .reg 0, .reg 1, .read⟩, ⟨1, .reg 2, .upTo [(0, 0)] (some (.reg 3)), .read⟩]"), [("the array at x0", "x1")], [("the array at x2", "x3")]),
    "count_length_not_readable": (WORKS.format("[⟨4, .reg 0, unknownLength, .read⟩]"), None),
    "count_amount_not_readable": (WORKS.format("[⟨4, .reg 0, .computed unknownAmount 0 1 1, .read⟩]"), None),
    "count_limit_not_readable": (WORKS.format("[⟨1, .reg 0, .upTo [(0, 0)] unknownLimit, .read⟩]"), None),
    "count_not_readable": (WORKS.format("unknownArrays"), None),
    "count_array": ("Claim.Array 4 f 0 false 1 32 18 0", [("the array at x0", "x1")]),
    "count_array_ends": ("Claim.Array 4 f 0 true 1 32 18 0", []),
    "count_array_own_name": ("Claim.Array 4 f 0 mine 1 32 18 0", [("the array at x0", "x1")]),
    "count_two_arrays": ("Claim.TwoArrays 4 f 0 false 2 4 1 32 18 0", [("the array at x0", "x2"), ("the array at x1", "x2")]),
    "count_overlap": ("Claim.Overlap f 0 1 2 18", [("the array at x0", "x2"), ("the array at x1", "x2")]),
    "count_scalar": ("Claim.Scalar 32 f [] 18 0", []),
}
COUNTED = "{}: its length is counted with all 64 bits of {}. If the C type is shorter, such as int, a caller may leave anything in the upper half, and then the statement says nothing about that call."
LIMITED = "{}: its greatest length is counted with all 64 bits of {}. If the C type is shorter, such as int, a caller may leave anything in the upper half. Then the statement takes the whole number as the limit, and covers that call only if an end mark comes before it, or if the memory really is that long."
MAIN = """open Lean OpenDoor.Judge in
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← getBuildDir)
  let dir :: names := args | throw <| .userError "no folder"
  let (library, env, new, _) ← load dir [`OpenDoor.areas] fun m i => s!"{m} imports {i}"
  let full := withNames library env
  for name in names do
    let some (.defnInfo d) := env.find? (`OpenDoor.areas ++ name.toName) | throw <| .userError s!"no {name}"
    let mut e := d.value
    let mut lctx : LocalContext := {}
    for i in [0:2] do
      if let .lam n t b bi := e then
        lctx := lctx.mkLocalDecl ⟨.num `trial i⟩ n t bi
        e := b.instantiate1 (.fvar ⟨.num `trial i⟩)
    -- A header stands for a statement with it, without `allowed` and stack.
    let part (n : Name) : Expr := if n == `allowed then mkConst ``True else if n == `stack then mkRawNatLit 0 else .app (mkConst (jointNs ++ `Header ++ n)) e
    let joint := name.startsWith "joint_"
    IO.println (Json.mkObj [("name", toJson name), ("found", ← mayLeaveOut env new full lctx (if joint then mkConst certifiedJoint else e) (if joint then some part else none))]).compress
"""


HEAD += "opaque unknownArrays : List ArrayArg\ninstance : Inhabited Length := ⟨.given⟩\nopaque unknownLength : Length\ninstance : Inhabited Amount := ⟨.reg 0 0 false⟩\nopaque unknownAmount : Amount\nopaque unknownLimit : Option Limit\ndef mine : Bool := false\n"
HEAD += "opaque unknown : List Memory.Buffered\n"          # A list that the kernel can't compute.


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--dir", required=True, type=pathlib.Path)
    parser.add_argument("--lean", required=True)
    opts = parser.parse_args()
    folder = opts.dir.resolve()
    (folder / "OpenDoor").mkdir(parents=True)
    source = folder / "OpenDoor/areas.lean"
    source.write_text(HEAD + "".join(FORM.format(name, blocks, arrays, meet, stack) for name, (blocks, arrays, meet, stack, _) in (TRIALS | {n: (b, a, "[]", 0, "") for n, (b, a, _) in NULLS.items()}).items()) +
                      "".join(f"def {n} := fun (f : Code) {'v' if 'none v' in claim else '(_ : Nat)'} => {claim}\n" for n, (claim, *_) in COUNTS.items()) +
                      "".join(f"def {n} := fun (c : BitVec 64 → Code) => ({{ code := c, kept := 18, answer := .void, {fields} }} : Joint.Header)\n" for n, (fields, _) in JOINT.items()) + "end OpenDoor.areas\nend\n", encoding="utf-8")
    judge, end = check.JUDGE.read_text(encoding="utf-8"), "unsafe def main := OpenDoor.Judge.main"
    if judge.count(end) != 1:
        raise SystemExit("judge.lean ends in another way than this file expects")
    (folder / "reader.lean").write_text(judge.replace(end, MAIN), encoding="utf-8")
    command = opts.lean.replace("{dir}", str(folder)).split()
    check.compile_file(command, folder, source)
    with tempfile.TemporaryDirectory() as place:
        check.for_judge(command, folder, ["OpenDoor.areas"], pathlib.Path(place))
        done = subprocess.run([*command, "--run", str(folder / "reader.lean"), place, *TRIALS, *NULLS, *COUNTS, *JOINT], capture_output=True, text=True, cwd=folder)
        if done.returncode:
            raise SystemExit((done.stdout + done.stderr)[-3000:])
    found = {x["name"]: x["found"] for x in map(json.loads, (line for line in done.stdout.splitlines() if line.startswith("{")))}      # Lean may print warnings in front.
    bad = 0
    for name, (*_, wanted) in TRIALS.items():
        said = [line for line in check.leave_out_lines(found[name]).split("\n")[1:] if not line.startswith("NULL: ")]
        bad += said != wanted
        print(f"{'ok' if said == wanted else 'BAD'} {name}: " + ("\n".join(said) or "no line"), flush=True)
    for name, (*_, wanted) in NULLS.items():
        said = [line for line in check.leave_out_lines(found[name]).split("\n")[1:] if line.startswith("NULL")]
        right = said == ([f"NULL: {wanted}{SAY}"] if wanted else [])
        bad += not right
        print(f"{'ok' if right else 'BAD'} {name}: " + ("\n".join(said) or "no line"), flush=True)
    for name, (_, wanted, *limits) in COUNTS.items():
        said = [line for line in check.leave_out_lines(found[name]).split("\n")[1:] if "length" in line or line.startswith("LENGTH")]
        right = said == (check.count_lines("unknown") if wanted is None else [COUNTED.format(what[0].upper() + what[1:], registers) for what, registers in wanted] + [LIMITED.format(what[0].upper() + what[1:], registers) for what, registers in (limits or [()])[0]])
        bad += not right
        print(f"{'ok' if right else 'BAD'} {name}: " + ("\n".join(said) or "no line"), flush=True)
    for name, (_, wanted) in JOINT.items():
        said = check.leave_out_lines(found[name], joint=True).split("\n")[1:]
        bad += said != wanted
        print(f"{'ok' if said == wanted else 'BAD'} {name}: " + ("\n".join(said) or "no line"), flush=True)
    print(f"END: {len(TRIALS) + len(NULLS) + len(COUNTS) + len(JOINT)} trials, " + (f"{bad} BAD" if bad else "all as expected"))
    return int(bad > 0)


if __name__ == "__main__":
    sys.exit(main())
