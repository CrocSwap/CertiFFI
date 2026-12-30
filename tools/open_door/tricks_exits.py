# SPDX-License-Identifier: Apache-2.0
"""Trials for `exits` in the joint claim: right statements, and many that differ from one in ONE point and must be refused, each for its own reason. None of them is proved: the judge looks at
the form first.

    python3 -B -m tools.open_door.tricks_exits --dir DIR --lean "COMMAND {dir}"

DIR is a new folder. The program is built here with gcc, static, with fixed addresses. `checked` jumps into `fail` if its argument is larger than 100, and into `late` if it is negative.
`room` asks `malloc` and `calloc` for memory and calls `fail` if it gets none; before the second call of `fail` it gives the first block back.
`give` gives a block back that its caller hands over, and then calls `fail` if its second argument is not 0."""
import argparse
import json
import pathlib
import re
import subprocess
import sys

from . import check, joint, listing, paths
from .tricks_common import ask

SOURCE = {"checked.c": """long fail(long), late(long);
long checked(long x) { if (x > 100) return fail(x); if (x < 0) return late(x); return x + 1; }
void *room(unsigned long, unsigned long);
long give(void *, long);
int main(int n, char **v) { return checked(n) + (room(n, n) != 0) + give(0, n); }
""", "fail.c": """#include <stdlib.h>
long fail(long x) { exit(3); }
long late(long x) { exit(4); }
""", "room.c": """#include <stdlib.h>
_Noreturn long fail(long);
void *room(size_t n, size_t k) {
  void **p = malloc(n);
  if (!p) fail(1);
  void *q = calloc(k, 8);
  if (!q) { free(p); fail(2); }
  *p = q;
  return p;
}
""", "give.c": """#include <stdlib.h>
_Noreturn long fail(long);
long give(void *p, long x) { free(p); if (x) fail(x); return 1; }
"""}
HEAD = """import CertiFFI.Card.Entry.CallSafety.JointClaim
import OpenDoor.{function}
noncomputable section
namespace OpenDoor.trials
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std
set_option autoImplicit false
"""
EXITS = {"checked": ["fail", "late"], "room": ["fail"], "give": ["fail"]}
LIBRARY = {"checked": [], "room": ["malloc", "calloc", "free"], "give": ["free"]}


def cases(fail, late, inside):
    """{name: (the text of its definition, a pattern for the answer)}. `fail`, `late`: their addresses. `inside`: an instruction of `checked`."""
    def stated(exits, back=".back", steps="none", value="fun _ _ _ _ => True"):
        return (f"def header_NAME : Header := {{ code := fun _ => OpenDoor.checked.code, kept := 18, answer := .bits 0 0 64, exits := {exits} }}\n"
                f"def NAME : Prop := CertifiedJoint header_NAME (Choice := Unit) .fixed {back} (fun _ => ()) [] [] (fun _ _ => True) (fun _ _ => 0) 0 {steps} ({value})\n")
    x0, both = ".bits 0 0 64", lambda a, b, said=".bits 0 0 64", other=".bits 0 0 64": f"[⟨{a:#x}, {said}⟩, ⟨{b:#x}, {other}⟩]"
    return {
        "right": (stated(both(fail, late)), r"^accepted: .*one answer false.*, exits \[\(fail, \[\(0, 64\)\]\), \(late, \[\(0, 64\)\]\)\]$"),
        "half_a_register": (stated(both(fail, late, ".bits 0 0 32")), r"^accepted: .*exits \[\(fail, \[\(0, 32\)\]\), \(late, \[\(0, 64\)\]\)\]$"),
        "tells_nothing": (stated(both(fail, late, ".void")), r"^accepted: .*exits \[\(fail, \[\]\), \(late, \[\(0, 64\)\]\)\]$"),
        "tells_two": (stated(both(fail, late, f".both ({x0}) (.bits 1 0 8)")), r"^accepted: .*exits \[\(fail, \[\(0, 64\), \(1, 8\)\]\), "),
        "one_answer": (stated(both(fail, late), value="fun _ => exactly fun c _ => .leaves (0 : Fin 2) (c.x 0) ⟨(), (), (), (), (), ()⟩"), r"^accepted: .*one answer true"),
        "one_answer_equal": (stated(both(fail, late), value="fun _ c _ e => e = if c.x 0 = 0 then .returns ⟨c.x 0, (), ⟨(), (), (), (), (), ()⟩, []⟩ else .leaves (0 : Fin 2) (c.x 0) ⟨(), (), (), (), (), ()⟩"), r"^accepted: .*one answer true"),
        "two_answers": (stated(both(fail, late), value="fun _ c _ e => e = .returns ⟨c.x 0, (), ⟨(), (), (), (), (), ()⟩, []⟩ ∨ e = .leaves (0 : Fin 2) (c.x 0) ⟨(), (), (), (), (), ()⟩"), r"^accepted: .*one answer false"),
        "behind_a_name": (f"def list_NAME : List Exit := {both(fail, late)}\n" + stated("list_NAME"), r"^accepted: "),
        "another_address": (stated(both(fail + 4, late)), rf"has an exit at {fail + 4:#x}\. The program file has fail at {fail:#x}"),
        "exchanged": (stated(both(late, fail)), rf"has an exit at {late:#x}\. The program file has fail at {fail:#x}"),
        "inside_the_code": (stated(both(inside, late)), rf"has an exit at {inside:#x}\. The program file has fail"),
        "left_out": (stated(f"[⟨{fail:#x}, {x0}⟩]"), r"has 1 exits, and 2 are given with --exit"),
        "none_in_the_header": (stated("[]"), r"has 0 exits, and 2 are given with --exit"),
        "one_too_many": (stated(f"[⟨{fail:#x}, {x0}⟩, ⟨{late:#x}, {x0}⟩, ⟨{late + 4:#x}, {x0}⟩]"), r"has 3 exits, and 2 are given with --exit"),
        "never": (stated(both(fail, late), back=".never"), r"must say `\.back`: a function that perhaps never returns is not supported yet"),
        "only_without": (stated(both(fail, late), back=".onlyWithout"), r"must say `\.back`: a function that perhaps never returns is not supported yet"),
        "steps": (stated(both(fail, late), steps="(some fun _ _ => 5)"), r"`steps` in \S+ must be `none`: with exits this claim can't say how many instructions"),
        "middle_bits": (stated(both(fail, late, ".bits 0 8 8")), r"tells bits from the middle of a register"),
        "unknown_form": (stated(both(fail, late, ".input 0 0")), r"tells something in a form that judge\.lean does not know"),
    }


def cases_with_memory(fail, far, function):
    """The same for `room` and `give`: exits beside functions that hand out blocks or take them back. `far`: what `joint.far` has read in the file about the three functions of the library, in its order."""
    kinds = {"malloc": ".gives (.reg 0)", "calloc": ".gives (.times 0 1)", "free": ".takes 0"}
    number = {x["name"]: k for k, x in enumerate(far)}
    assumed = ", ".join(f"{{ entry := .at_ {x['start']:#x}, room := 4608, calls := [{', '.join(map(hex, x['calls']))}], outside := .system ({kinds[x['name']]}), says := .library .{x['name']} }}" for x in far)

    def stated(*listed, exits=f"[⟨{fail:#x}, .void⟩]", value="fun _ _ _ _ => True", handed=""):
        return (f"def header_NAME : Header := {{ code := fun _ => OpenDoor.{function}.code, kept := 18, answer := .bits 0 0 64, assumed := [{assumed}], "
                f"listed := [{', '.join(str(number[x]) for x in listed)}], exits := {exits} }}\n"
                f"def NAME : Prop := CertifiedJoint header_NAME (Choice := Unit) .fixed .back (fun _ => ({'(), ' * len(far)}())) [] [] (fun _ _ => True) (fun _ _ => 4656) 4656 none ({value}){handed}\n")
    if function == "give":
        own = "{ library := true, answer := .void, allowed := fun _ _ => True }"
        dealing = stated()
        for old, new in (("outside := .system (.takes 0), says := .library .free", f"outside := .system (.told [] 16), says := .dealing {own} []"), ("(fun _ => ((), ()))", "(fun _ => ((fun _ _ _ _ => True), ()))")):
            assert old in dealing, old
            dealing = dealing.replace(old, new)
    must = lambda who: rf"{who} hands out new blocks, and the header names exits\. Then `listed` in the header of \S+ must name it, too: number {number[who]}\. "
    block, together = " (fun c _ => [(c.x 0, 16)])", r", and the header names exits\. This check doesn't support both together yet$"
    if function == "give":
        return {"free_alone": (stated(handed=block), "free takes blocks back that the caller hands over" + together),
                "free_alone_listed": (stated("free", handed=block), "free takes blocks back that the caller hands over" + together),
                "free_alone_no_block": (stated(), "free takes blocks back that the caller hands over" + together),
                "described_free_deals": (dealing, r"free deals with blocks of memory, and the header names exits\. This check doesn't support both together")}
    return {
        "block_handed_over": (stated("malloc", "calloc", handed=block), r"`handed` in \S+ names blocks that the caller hands over" + together),
        "both_listed": (stated("malloc", "calloc"), r"^accepted: .*not listed \[free\].*exits \[\(fail, \[\]\)\]"),
        "free_listed_too": (stated("malloc", "calloc", "free"), r"^accepted: .*not listed \[\].*exits \[\(fail, \[\]\)\]"),
        "none_listed": (stated(), must(min(("malloc", "calloc"), key=number.get))),
        "only_malloc_listed": (stated("malloc"), must("calloc")),
        "only_calloc_listed": (stated("calloc"), must("malloc")),
        "memory_but_no_exit": (stated("malloc", "calloc", exits="[]"), r"has 0 exits, and 1 are given with --exit"),
        "memory_and_another_exit": (stated("malloc", "calloc", exits=f"[⟨{fail + 4:#x}, .void⟩]"), rf"has an exit at {fail + 4:#x}\. The program file has fail at {fail:#x}"),
    }


def tried_on(elf, folder, function, opts):
    """Ask the judge about each statement on `function`. Returns how many trials there were, and how many went wrong."""
    leaving, outside, wanted_exits, library = {}, {}, EXITS[function], LIBRARY[function]
    paths.reached(elf, function, [], library=library, outside=outside, exits=wanted_exits, leaving=leaving)
    codes = {function: check.function(elf.read_bytes(), function)}
    away = joint.exits_of(wanted_exits, leaving, codes)
    far = joint.far(codes, outside) if library else []
    (folder / f"OpenDoor/{function}.lean").write_text(listing.describe(elf, function)[1], encoding="utf-8")
    tried = cases_with_memory(away[0]["start"], far, function) if library else cases(away[0]["start"], away[1]["start"], codes[function][0] + 4)
    source = folder / f"OpenDoor/trials_{function}.lean"
    source.write_text(HEAD.replace("{function}", function) + "\n".join(body.replace("NAME", name) for name, (body, _) in tried.items()) + "\nend OpenDoor.trials\nend\n", encoding="utf-8")
    command = opts.lean.replace("{dir}", str(folder)).split()
    for part in (folder / f"OpenDoor/{function}.lean", source):
        status, said = check.run(command, folder, part, "-o", str(part.with_suffix(".olean")))
        if status:
            raise SystemExit(f"NOT TRIED: {part.name} does not compile:\n{said[:4000]}")
    answers = {}
    # For the names that begin with `described_` the judge is told that the function has no contract of the library.
    for own in (False, True):
        names, told = [name for name in tried if name.startswith("described_") == own], [x | {"contract": ""} for x in far] if own else far
        if not names:
            continue
        status, said = ask(command, folder, "--joint-forms", [f"OpenDoor.{function}", f"OpenDoor.trials_{function}"], f"OpenDoor.{function}.code", "",
                           joint.facts(None, False, {}, told, False, joint.registers(codes) if far else None, exits=away), *(f"OpenDoor.trials.{name}" for name in names))
        try:
            answers |= {x["name"].rsplit(".", 1)[1]: x["said"] for x in json.loads(said.strip().splitlines()[-1])}
        except (ValueError, TypeError, IndexError):
            raise SystemExit("NOT TRIED: the judging program broke off:\n" + said[-3000:]) from None
    bad = 0
    for name, (_, wanted) in tried.items():
        got = " ".join(answers.get(name, "no answer").split())
        right = bool(re.search(wanted if wanted.startswith("^") else "^refused: .*" + wanted, got))
        bad += not right
        print(f"{'ok' if right else 'BAD'} {name}: {got[:300]}")
    return len(tried), bad


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--dir", required=True, type=pathlib.Path)
    parser.add_argument("--lean", required=True)
    opts = parser.parse_args()
    folder = opts.dir.resolve()
    (folder / "OpenDoor").mkdir(parents=True)
    for name, text in SOURCE.items():
        (folder / name).write_text(text)
    elf = folder / "checked"
    subprocess.run(["gcc", "-O2", "-fno-stack-protector", "-static", "-no-pie", "-o", elf, *(folder / name for name in SOURCE)], check=True)
    tried = [tried_on(elf, folder, function, opts) for function in EXITS]
    bad = sum(wrong for _, wrong in tried)
    print(f"END: {sum(n for n, _ in tried)} trials, " + ("all as expected" if not bad else f"{bad} BAD"))
    return int(bad > 0)


if __name__ == "__main__":
    sys.exit(main())
