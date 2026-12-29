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

HEAD = """import CertiFFI.Card.Entry.CallSafety.Works
noncomputable section
namespace OpenDoor.areas
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory
def at_ (r : Nat) (u : Use) : Block := ⟨.reg r, 8, 8, [⟨0, 8, 1, []⟩], u, false, false⟩
def behind (r : Nat) (u : Use) : Block := ⟨.stored (.reg r) 8, 8, 8, [⟨0, 8, 1, []⟩], u, false, false⟩
def text (r : Nat) (u : Use) : ArrayArg := ⟨1, .reg r, .upTo [(0, 0)] none, u⟩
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
    "behind_a_pointer": ("[at_ 0 .read, behind 0 .update]", "[]", "[]", 0, [START.format("the memory at (Claim.Memory.Place.reg 0).stored 8"), POINTER + ".", LAST]),
}
MAIN = """open Lean OpenDoor.Judge in
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← getBuildDir)
  let dir :: names := args | throw <| .userError "no folder"
  let (library, env, new, _) ← load dir [`OpenDoor.areas] fun m i => s!"{m} imports {i}"
  let full := withNames library new
  for name in names do
    let some (.defnInfo d) := env.find? (`OpenDoor.areas ++ name.toName) | throw <| .userError s!"no {name}"
    let mut e := d.value
    let mut lctx : LocalContext := {}
    for i in [0:2] do
      if let .lam n t b bi := e then
        lctx := lctx.mkLocalDecl ⟨.num `trial i⟩ n t bi
        e := b.instantiate1 (.fvar ⟨.num `trial i⟩)
    IO.println (Json.mkObj [("name", toJson name), ("found", ← mayLeaveOut env new full lctx e)]).compress
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--dir", required=True, type=pathlib.Path)
    parser.add_argument("--lean", required=True)
    opts = parser.parse_args()
    folder = opts.dir.resolve()
    (folder / "OpenDoor").mkdir(parents=True)
    source = folder / "OpenDoor/areas.lean"
    source.write_text(HEAD + "".join(FORM.format(name, blocks, arrays, meet, stack) for name, (blocks, arrays, meet, stack, _) in TRIALS.items()) + "end OpenDoor.areas\nend\n", encoding="utf-8")
    judge, end = check.JUDGE.read_text(encoding="utf-8"), "unsafe def main := OpenDoor.Judge.main"
    if judge.count(end) != 1:
        raise SystemExit("judge.lean ends in another way than this file expects")
    (folder / "reader.lean").write_text(judge.replace(end, MAIN), encoding="utf-8")
    command = opts.lean.replace("{dir}", str(folder)).split()
    check.compile_file(command, folder, source)
    with tempfile.TemporaryDirectory() as place:
        check.for_judge(command, folder, ["OpenDoor.areas"], pathlib.Path(place))
        done = subprocess.run([*command, "--run", str(folder / "reader.lean"), place, *TRIALS], capture_output=True, text=True, cwd=folder)
        if done.returncode:
            raise SystemExit((done.stdout + done.stderr)[-3000:])
    found = {x["name"]: x["found"] for x in map(json.loads, done.stdout.strip().splitlines())}
    bad = 0
    for name, (*_, wanted) in TRIALS.items():
        said = check.leave_out_lines(found[name]).split("\n")[1:]
        bad += said != wanted
        print(f"{'ok' if said == wanted else 'BAD'} {name}: " + ("\n".join(said) or "no line"), flush=True)
    print(f"END: {len(TRIALS)} trials, " + (f"{bad} BAD" if bad else "all as expected"))
    return int(bad > 0)


if __name__ == "__main__":
    sys.exit(main())
