# SPDX-License-Identifier: Apache-2.0
"""Trials for program variables in the description of an assumed function (`described.vars`): right statements, and many that differ from one in ONE point and must be refused, each for its own
reason. None of them is proved: the judge looks at the form first.

    python3 -B -m tools.open_door.tricks_callee_vars --dir DIR --lean "COMMAND {dir}"

DIR is a new folder. The program is built here with gcc, static, with fixed addresses. `checked` calls `note`, which reads `limit` and counts in `count`."""
import argparse
import json
import pathlib
import re
import subprocess
import sys

from . import check, joint, listing, paths
from .tricks_common import ask

SOURCE = {"checked.c": """long note(long); extern long limit, count;
long checked(long x) { long y = note(x); return y + limit + count; }
int main(int n, char **v) { return checked(n); }
""", "note.c": """long limit = 7, count, other;
long note(long x) { if (x < limit) count++; return x + other; }
"""}
HEAD = """import CertiFFI.Card.Entry.CallSafety.JointClaim
import OpenDoor.checked
noncomputable section
namespace OpenDoor.trials
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std
set_option autoImplicit false
"""


def cases(note, call, limit, count, other):
    """{name: (the text of its definition, a pattern for the answer)}. `note`, `limit`, `count`, `other`: addresses. `call`: the BL to `note`."""
    def one(name, at, written, size=8, parts="⟨0, 8, 1, []⟩"):
        return f'⟨"{name}", {at:#x}, {size}, [{parts}], {written}⟩'

    def stated(callee, own=None):
        own = own or [one("limit", limit, "false"), one("count", count, "true")]
        return (f"def far_NAME : Assumption := {{ entry := .at_ {note:#x}, room := 512, calls := [{call:#x}], says := .described {{ answer := .bits 0 0 64, vars := [{', '.join(callee)}], allowed := fun _ _ => True }} }}\n"
                f"def header_NAME : Header := {{ code := fun _ => OpenDoor.checked.code, vars := [{', '.join(own)}], assumed := [far_NAME], listed := [0], free18 := true, kept := 18, answer := .bits 0 0 64 }}\n"
                f"def NAME : Prop := CertifiedJoint header_NAME (Choice := Unit) .fixed .back (fun _ => ((fun _ _ out => out.fresh = []), ())) [] [] (fun _ _ => True) (fun _ _ => 560) 560 none (fun _ _ _ _ => True)\n")
    reads, changes = one("limit", limit, "false"), one("count", count, "true")
    strange = r"`vars` in the description of note in .* has a variable that is not in `vars` of the header"
    return {
        "right": (stated([reads, changes]), r"^accepted: .*note variables \[\(limit, false\), \(count, true\)\]"),
        "the_other_order": (stated([changes, reads]), r"^accepted: .*note variables \[\(count, true\), \(limit, false\)\]"),
        "only_reads": (stated([one("count", count, "false")]), r"^accepted: .*note variables \[\(count, false\)\]"),
        "no_variables": (stated([]), r"^accepted: (?!.*note variables)"),
        "another_name": (stated([one("limits", limit, "false"), changes]), strange),
        "exchanged_names": (stated([one("count", limit, "false"), one("limit", count, "true")]), strange),
        "another_address": (stated([one("limit", limit + 8, "false")]), strange),
        "another_size": (stated([one("limit", limit, "false", 4, "⟨0, 4, 1, []⟩")]), strange),
        "other_fields": (stated([one("limit", limit, "false", 8, "⟨0, 4, 2, []⟩")]), strange),
        "values_kept": (stated([one("limit", limit, "false", 8, "⟨0, 8, 1, [(0, 7)]⟩")]), strange),
        "not_in_the_header": (stated([one("other", other, "false")]), strange),
        "changes_what_the_header_reads": (stated([one("limit", limit, "true")]), r"says that limit may change, and `vars` of the header says that it does not"),
        "twice": (stated([reads, reads]), r"names limit twice"),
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
    data, outside = elf.read_bytes(), {}
    paths.reached(elf, "checked", [], outside=outside, places=["limit", "count"], described=["note"])
    codes = {"checked": check.function(data, "checked")}
    functions = joint.far(codes, outside, ["note"])
    places = check.variables_of(data, ["limit", "count"], [])
    other, = check.variables_of(data, ["other"], [])
    (folder / "OpenDoor/checked.lean").write_text(listing.describe(elf, "checked")[1], encoding="utf-8")
    tried = cases(functions[0]["start"], functions[0]["calls"][0], places[0].at, places[1].at, other.at)
    source = folder / "OpenDoor/trials.lean"
    source.write_text(HEAD + "\n".join(body.replace("NAME", name) for name, (body, _) in tried.items()) + "\nend OpenDoor.trials\nend\n", encoding="utf-8")
    command = opts.lean.replace("{dir}", str(folder)).split()
    for part in (folder / "OpenDoor/checked.lean", source):
        status, said = check.run(command, folder, part, "-o", str(part.with_suffix(".olean")))
        if status:
            raise SystemExit(f"NOT TRIED: {part.name} does not compile:\n{said[:4000]}")
    status, said = ask(command, folder, "--joint-forms", ["OpenDoor.checked", "OpenDoor.trials"], "OpenDoor.checked.code", "",
                             joint.facts(slot=None, signs=False, links={}, functions=functions, moved=False), *(f"variable:{v.name}:{v.at}:{v.size}:{'rw' if v.can_write else 'ro'}" for v in places),
                             *(f"OpenDoor.trials.{name}" for name in tried))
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
