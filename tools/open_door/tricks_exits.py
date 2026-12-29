# SPDX-License-Identifier: Apache-2.0
"""Trials for `exits` in the joint claim: right statements, and many that differ from one in ONE point and must be refused, each for its own reason. None of them is proved: the judge looks at
the form first.

    python3 -B -m tools.open_door.tricks_exits --dir DIR --lean "COMMAND {dir}"

DIR is a new folder. The program is built here with gcc, static, with fixed addresses. `checked` jumps into `fail` if its argument is larger than 100, and into `late` if it is negative."""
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
int main(int n, char **v) { return checked(n); }
""", "fail.c": """#include <stdlib.h>
long fail(long x) { exit(3); }
long late(long x) { exit(4); }
"""}
HEAD = """import CertiFFI.Card.Entry.CallSafety.JointClaim
import OpenDoor.checked
noncomputable section
namespace OpenDoor.trials
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std
set_option autoImplicit false
"""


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
    leaving = {}
    paths.reached(elf, "checked", [], exits=["fail", "late"], leaving=leaving)
    data = elf.read_bytes()
    codes = {"checked": check.function(data, "checked")}
    away = joint.exits_of(["fail", "late"], leaving, codes)
    (folder / "OpenDoor/checked.lean").write_text(listing.describe(elf, "checked")[1], encoding="utf-8")
    tried = cases(away[0]["start"], away[1]["start"], codes["checked"][0] + 4)
    source = folder / "OpenDoor/trials.lean"
    source.write_text(HEAD + "\n".join(body.replace("NAME", name) for name, (body, _) in tried.items()) + "\nend OpenDoor.trials\nend\n", encoding="utf-8")
    command = opts.lean.replace("{dir}", str(folder)).split()
    for part in (folder / "OpenDoor/checked.lean", source):
        status, said = check.run(command, folder, part, "-o", str(part.with_suffix(".olean")))
        if status:
            raise SystemExit(f"NOT TRIED: {part.name} does not compile:\n{said[:4000]}")
    status, said = ask(command, folder, "--joint-forms", ["OpenDoor.checked", "OpenDoor.trials"], "OpenDoor.checked.code", "",
                             joint.facts(slot=None, signs=False, links={}, functions=[], moved=False, exits=away), *(f"OpenDoor.trials.{name}" for name in tried))
    try:
        answers = {x["name"].rsplit(".", 1)[1]: x["said"] for x in json.loads(said.strip().splitlines()[-1])}
    except (ValueError, TypeError, IndexError):
        raise SystemExit("NOT TRIED: the judging program broke off:\n" + said[-3000:]) from None
    bad = 0
    for name, (_, wanted) in tried.items():
        got = " ".join(answers.get(name, "no answer").split())
        right = bool(re.search(wanted if wanted.startswith("^") else "^refused: .*" + wanted, got))
        bad += not right
        print(f"{'ok' if right else 'BAD'} {name}: {got[:300]}")
    print(f"END: {len(tried)} trials, " + ("all as expected" if not bad else f"{bad} BAD"))
    return int(bad > 0)


if __name__ == "__main__":
    sys.exit(main())
