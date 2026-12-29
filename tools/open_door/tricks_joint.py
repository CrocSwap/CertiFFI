# SPDX-License-Identifier: Apache-2.0
"""Trials for the joint claim: one right statement, and many that differ from it in ONE point and must be refused, each for its own reason. None of them is proved: `check` looks at the
form first, and a proof without a gap is asked for afterwards.

    python3 -B -m tools.open_door.tricks_joint --elf FILE --dir DIR --lean "COMMAND {dir}" [--module MODULE]

FILE is the own example `tally` (a guard, a local whose address is handed on, a call of strlen through its stub, a variable, a called function `adjust`), or the same source at fixed
addresses and built without the guard, static or with shared libraries: then there are fewer trials, for what is different there. `«slot»` and `«total»`: what the file has. DIR holds the files that
`listing` has written for both functions. MODULE is the module of the library with the joint claim. All statements stand in one file, so Lean starts twice."""
import argparse
import json
import pathlib
import sys

from . import check, joint, listing, paths, shifted
from .tricks_common import ask

RIGHT = {
    "code": "OpenDoor.tally.code", "reaches": "fun base => [OpenDoor.adjust.code base]", "arrays": "[⟨1, .reg 0, .upTo [(0, 0)] none, .read⟩]", "vars": "[⟨\"total\", «total», 8, [number], true⟩]",
    "guard": "some «slot»", "free18": "true", "kept": "18", "answer": ".bits 0 0 64",
}
STRLEN = {"entry": ".at_ 0x6b0", "room": "512", "calls": "[0x8c0]", "says": ".library .strlen"}
OWN = ("def adjusts : Described := { blocks := [⟨.reg 0, 8, 8, [number], .update, false, false⟩], answer := .void, allowed := fun _ _ => True }\n"
       "def another : Assumption := { entry := .at_ 0x920, room := 0, calls := [0x8d0], says := .described adjusts }\n")
HEAD = """import {module}
import OpenDoor.tally
import OpenDoor.adjust
noncomputable section
namespace OpenDoor.trials
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std
set_option autoImplicit false
def number : Part := ⟨0, 8, 1, []⟩
"""


def record(fields):
    return "{ " + ", ".join(f"{k} := {v}" for k, v in fields.items()) + " }"


def cases():
    """{name: (the text of its definitions, a pattern for the answer)}. In a text `NAME` stands for the name of the statement."""
    def stated(header={}, strlen={}, assumed=None, choice="Unit", load=".anywhere", back=".back", front="", more="", value="fun _ _ _ _ => True", steps="none", models="fun _ => MODELS", count=1):
        own = f"{more}def far_NAME : Assumption := {record(STRLEN | strlen)}\n"
        head = record(RIGHT | {"assumed": assumed or "[far_NAME]"} | header)
        units = "((), ())" if count == 1 else "()" if not count else "(" + "(), " * count + "())"
        return (f"{own}def header_NAME : Header := {head}\ndef NAME : Prop := {front}CertifiedJoint header_NAME (Choice := {choice}) {load} {back} ({models.replace('MODELS', units)}) [] [] "
                f"(fun _ _ => True) (fun _ _ => 544) 544 {steps} ({value})\n")

    return {
        "right": (stated(), r"^accepted: vectors kept, one answer false, counted false, rooms \[\(strlen, 512\)\], not listed \[strlen\], variables that may change \[true\]$"),
        "listed_call": (stated({"listed": "[0]"}), r"^accepted: .*not listed \[\]"),
        "behind_a_name": (stated(more="def short_NAME : List Nat := [0x8c0]\n", strlen={"calls": "short_NAME"}), r"^accepted: "),
        "one_answer": (stated(more="def f_NAME {H : Header} (g : H.Seen → H.Held → End H) : Unit → H.Seen → H.Held → End H → Prop := fun _ => exactly g\n",
                              value="f_NAME fun c m => .returns ⟨c.x 0, (), ⟨(), ((), ()), m.vars, (), (), ()⟩, []⟩"), r"^accepted: .*one answer true"),
        "fixed": (stated(load=".fixed"), r"must say `\.anywhere`"),
        "never_back": (stated(back=".never"), r"must say `\.back`"),
        "premise": (stated(front="True → "), r"must be \S+CertifiedJoint, with nothing in front of it"),
        "other_code": (stated({"code": "OpenDoor.adjust.code"}), r"`code` in the header of \S+ must be OpenDoor\.tally\.code itself"),
        "code_moved": (stated({"code": "fun base => OpenDoor.tally.code (base + 4096)"}), r"`code` in the header of \S+ must be OpenDoor\.tally\.code itself"),
        "callee_left_out": (stated({"reaches": "fun _ => []"}), r"`reaches` in the header of \S+ leaves out OpenDoor\.adjust\.code"),
        "callee_twice": (stated({"reaches": "fun base => [OpenDoor.adjust.code base, OpenDoor.adjust.code base]"}), r"names OpenDoor\.adjust\.code twice"),
        "callee_moved": (stated({"reaches": "fun base => [OpenDoor.adjust.code (base + 4096)]"}), r"with the bound load address itself"),
        "callee_at_zero": (stated({"reaches": "fun _ => [OpenDoor.adjust.code 0]"}), r"with the bound load address itself"),
        "itself_called": (stated({"reaches": "fun base => [OpenDoor.adjust.code base, OpenDoor.tally.code base]"}), r"and not OpenDoor\.tally\.code itself"),
        "no_guard": (stated({"guard": "none"}), r"`guard` in the header of \S+ must be `some «slot»`"),
        "other_slot": (stated({"guard": "some «slot-8»"}), r"`guard` in the header of \S+ must be `some «slot»`"),
        "signs": (stated({"signs": "true"}), r"`signs` in the header of \S+ must be `false`"),
        "table": (stated({"data": "[⟨0x10, [1#8]⟩]"}), r"has 1 constants, and 0 are given with --constant"),
        "variable_left_out": (stated({"vars": "[]"}), r"has 0 variables, and 1 are given with --variable"),
        "variable_elsewhere": (stated({"vars": "[⟨\"total\", «total-8», 8, [number], true⟩]"}), r"the variable total has another address than in the program file"),
        "variable_larger": (stated({"vars": "[⟨\"total\", «total», 16, [number], true⟩]"}), r"the variable total has another size than in the program file"),
        "variable_renamed": (stated({"vars": "[⟨\"sum\", «total», 8, [number], true⟩]"}), r"has another name than total"),
        "place_of_the_loader": (stated({"links": "[(«slot-16», 0x920)]"}), r"says that the loader writes base \+ 0x920 at «slot-16»\. The program file does not say so"),
        "strlen_left_out": (stated(assumed="([] : List Assumption)", count=0, models="fun _ => ()"), r"`assumed` in the header of \S+ leaves out strlen"),
        "strlen_twice": (stated(assumed="[far_NAME, far_NAME]", count=2), r"has two entries for strlen"),
        "other_contract": (stated(strlen={"says": ".library .strcmp"}), r"another contract than that of strlen"),
        "other_stub": (stated(strlen={"entry": ".at_ 0x6a0"}), r"has a function at 0x6a0\. No function given with --library that the compared code calls has its stub there"),
        "strlen_behind_a_pointer": (stated(strlen={"entry": ".behind (.reg 1)"}), r"gives the function whose address stands in x1 a contract of the library\. Nobody knows which function stands there"),
        "system_calls": (stated(strlen={"outside": ".system"}), r"system calls are not opened yet: `outside` of strlen"),
        "call_left_out": (stated(strlen={"calls": "[]"}), r"gives strlen the calls \[\]\. The compared code has \[0x8c0\]"),
        "call_too_many": (stated(strlen={"calls": "[0x8c0, 0x8d0]"}), r"gives strlen the calls \[0x8c0, 0x8d0\]"),
        "call_elsewhere": (stated(strlen={"calls": "[0x8d0]"}), r"gives strlen the calls \[0x8d0\]"),
        "jump_not_there": (stated(strlen={"jumps": "[0x8d0]"}), r"gives strlen the jumps \[0x8d0\]\. The compared code has \[\]"),
        "inner_jump_not_there": (stated(strlen={"inner": "[0x93c]"}), r"gives strlen the inner \[0x93c\]\. The compared code has \[\]"),
        "keeps_a_register": (stated(strlen={"keeps": "[9]"}), r"says that strlen keeps more registers"),
        "own_description_of_strlen": (stated(strlen={"says": ".described adjusts"}, models="fun _ => ((fun _ _ _ => True), ())"), r"gives strlen a description of the author's own"),
        "proved_function_assumed": (stated(assumed="[far_NAME, another]", models="fun _ => ((), (fun _ _ _ => True), ())"), r"has a function at 0x920\. No function given with --library that the compared code calls has its stub there"),
        "exit": (stated({"exits": "[⟨0x6c0, .void⟩]"}), r"`exits` in the header of \S+ is not opened yet"),
        "pointer_into_the_file": (stated({"points": "[(.reg 1, 0x920)]"}), r"`points` in the header of \S+ is not opened yet"),
        "errno": (stated({"errno": "true"}), r"`errno` in the header of \S+ is not opened yet"),
        "a_choice": (stated(choice="Bool"), r"must be chosen from `Unit`"),
        "no_claim": ("def NAME : Prop := True\n", r"must be \S+CertifiedJoint"),
        "claim_in_an_and": (stated(front="True ∧ "), r"must be \S+CertifiedJoint, with nothing in front of it"),
    }


def fixed_cases(count, start, call, adjust):
    """The same for a program with fixed addresses. The numbers: variable, strlen (its code or stub), its call, adjust."""
    right = {"code": "fun _ => OpenDoor.tally.code", "reaches": "fun _ => [OpenDoor.adjust.code]", "arrays": RIGHT["arrays"], "vars": f"[⟨\"total\", {count:#x}, 8, [number], true⟩]",
             "free18": "true", "kept": "18", "answer": ".bits 0 0 64"}
    known = {"entry": f".at_ {start:#x}", "room": "512", "calls": f"[{call:#x}]", "says": ".library .strlen"}

    def stated(header={}, strlen={}, load=".fixed"):
        return (f"def far_NAME : Assumption := {record(known | strlen)}\ndef header_NAME : Header := {record(right | {'assumed': '[far_NAME]'} | header)}\n"
                f"def NAME : Prop := CertifiedJoint header_NAME (Choice := Unit) {load} .back (fun _ => ((), ())) [] [] (fun _ _ => True) (fun _ _ => 544) 544 none (fun _ _ _ _ => True)\n")

    return {
        "right": (stated(), r"^accepted: vectors kept, one answer false, counted false, rooms \[\(strlen, 512\)\], not listed \[strlen\], variables that may change \[true\]$"),
        "anywhere": (stated(load=".anywhere"), r"must say `\.fixed`: this program has fixed addresses"),
        "other_code": (stated({"code": "fun _ => OpenDoor.adjust.code"}), r"`code` in the header of \S+ must be fun _ => OpenDoor\.tally\.code"),
        "code_by_the_address": (stated({"code": "fun base => if base = 0 then OpenDoor.tally.code else OpenDoor.adjust.code"}), r"`code` in the header of \S+ must be fun _ => OpenDoor\.tally\.code"),
        "callee_left_out": (stated({"reaches": "fun _ => []"}), r"`reaches` in the header of \S+ leaves out OpenDoor\.adjust\.code"),
        "callee_by_the_address": (stated({"reaches": "fun base => [if base = 0 then OpenDoor.adjust.code else OpenDoor.tally.code]"}), r"write each code in `reaches` in the header of \S+ as `NAME\.code`"),
        "itself_called": (stated({"reaches": "fun _ => [OpenDoor.adjust.code, OpenDoor.tally.code]"}), r"and not OpenDoor\.tally\.code itself"),
        "a_guard": (stated({"guard": "some 0x6041ffe0"}), r"`guard` in the header of \S+ must be `none`"),
        "variable_elsewhere": (stated({"vars": f"[⟨\"total\", {count + 8:#x}, 8, [number], true⟩]"}), r"the variable total has another address than in the program file"),
        "place_of_the_loader": (stated({"links": f"[({count:#x}, {adjust:#x})]"}), r"The program file does not say so"),
        "strlen_elsewhere": (stated(strlen={"entry": f".at_ {adjust:#x}"}), r"No function given with --library that the compared code calls has its code or its stub there"),
        "strlen_left_out": (stated(strlen={}, header={"assumed": "[]"}).replace("((), ())", "()"), r"leaves out strlen, which the compared code calls"),
        "other_contract": (stated(strlen={"says": ".library .strcmp"}), r"another contract than that of strlen"),
        "call_left_out": (stated(strlen={"calls": "[]"}), r"gives strlen the calls \[\]"),
        "call_elsewhere": (stated(strlen={"calls": f"[{call + 4:#x}]"}), r"gives strlen the calls"),
    }


def main():
    import re
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("--elf", "--dir"):
        parser.add_argument(name, required=True, type=pathlib.Path)
    parser.add_argument("--lean", required=True)
    parser.add_argument("--module", default="CertiFFI.Card.Entry.CallSafety.JointClaim")
    opts = parser.parse_args()
    folder, data = opts.dir.resolve(), opts.elf.read_bytes()
    moved = shifted.movable(data)
    never, library, places = ["__stack_chk_fail"] if moved else [], ["strlen"], ["total"]
    outside, links, edges = {}, {}, {}
    order, _, _ = paths.reached(opts.elf, "tally", ["adjust"], never, edges=edges, library=library, outside=outside, places=places)
    if moved:
        file = shifted.File(data)
        spans = [(fn, at, len(words)) for fn in (*order, "tally") for at, words in [file.read_one(fn)]]
        ranges = listing.ranges_of(data, (), places, spans)
        codes = {fn: file.function(fn, order, ranges, library, never, links) for fn in ("tally", *order)}
        slot, _, _ = check.guards(data, edges, codes)
    else:
        codes, slot = {fn: check.function(data, fn) for fn in ("tally", *order)}, None
        spans = [(fn, at, len(words)) for fn, (at, words) in codes.items()]
    functions = joint.far(codes, outside)
    variable, = check.variables_of(data, places, spans)
    tried = cases() if moved else fixed_cases(variable.at, functions[0]["start"], functions[0]["calls"][0], codes["adjust"][0])
    marks = {"«total»": variable.at, "«total-8»": variable.at - 8, **({"«slot»": slot, "«slot-8»": slot - 8, "«slot-16»": slot - 16} if moved else {})}
    placed = lambda text: re.sub("«[^»]*»", lambda m: hex(marks[m[0]]), text)
    tried = {name: (placed(body), placed(wanted)) for name, (body, wanted) in tried.items()}
    text = HEAD.format(module=opts.module) + OWN + "\n".join(body.replace("NAME", name) for name, (body, _) in tried.items()) + "\nend OpenDoor.trials\nend\n"
    source = folder / "OpenDoor" / "trials.lean"
    source.write_text(text, encoding="utf-8")
    command = opts.lean.replace("{dir}", str(folder)).split()
    for part in (folder / "OpenDoor" / f"{fn}.lean" for fn in codes):
        status, said = (0, "") if part.with_suffix(".olean").exists() else check.run(command, folder, part, "-o", str(part.with_suffix(".olean")))
        if status:
            raise SystemExit(f"NOT TRIED: {part.name} does not compile:\n{said[:2000]}")
    status, said = check.run(command, folder, source, "-o", str(source.with_suffix(".olean")))
    if status:
        raise SystemExit(f"NOT TRIED: the file with the statements does not compile:\n{said[:4000]}")
    status, said = ask(command, folder, "--joint-forms", ["OpenDoor.tally", "OpenDoor.adjust", "OpenDoor.trials"], "OpenDoor.tally.code", "OpenDoor.adjust.code",
                             joint.facts(slot, False, links, functions, moved), f"variable:{variable.name}:{variable.at}:{variable.size}:rw", *(f"OpenDoor.trials.{name}" for name in tried))
    try:
        answers = {x["name"].rsplit(".", 1)[1]: x["said"] for x in json.loads(said.strip().splitlines()[-1])}
    except (ValueError, TypeError, IndexError):
        raise SystemExit("NOT TRIED: the judging program broke off:\n" + said[-3000:])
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
