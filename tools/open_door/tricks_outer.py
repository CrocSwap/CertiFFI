# SPDX-License-Identifier: Apache-2.0
"""Trials for `outer` in the joint claim: variables that the loader finds by their names, such as stderr. A right statement, and others that differ from it in ONE point and must be refused, each for its own reason.
None is proved: `check` looks at the form first.

    python3 -B -m tools.open_door.tricks_outer --elf FILE --dir DIR --lean "COMMAND {dir}" [--module MODULE]

FILE is a library linked with -z now and -z relro, made from this:

    #include <stdio.h>
    FILE *which(int n) { return n ? stderr : stdout; }
    int flush_out(void) { return fflush(stdout); }
    int hand_out(int (*f)(FILE *)) { return f(stdout) + 1; }

DIR holds what `listing` has written for the three functions: with --outer stderr and --outer stdout; with --outer stdout and --assumed fflush; with --outer stdout."""
import argparse
import json
import pathlib
import re
import sys

from . import check, joint, outer, paths, shifted
from .tricks_common import ask
from .tricks_joint import record

HEAD = """import {module}
import OpenDoor.which
import OpenDoor.flush_out
import OpenDoor.hand_out
noncomputable section
namespace OpenDoor.trials
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std
set_option autoImplicit false
def loud : Described := {{ library := true, inputs := [⟨0, 0, 64, []⟩], answer := .bits 0 0 32, allowed := fun _ _ => True }}
def calm : Described := {{ inputs := [⟨0, 0, 64, []⟩], answer := .bits 0 0 32, allowed := fun _ _ => True }}
def hooks : Variable := ⟨"hooks", {hooks:#x}, 8, [⟨0, 8, 1, []⟩], false⟩
"""
HOOKS = 0x9000          # A variable of the program that `hand_out` doesn't really have. Only the form is asked, so that doesn't matter.


def block(place, size=8):
    return f"⟨{place}, {size}, 8, [⟨0, 8, 1, []⟩], .read, false, false⟩"


def slot(d):
    return block(f".start {d}")


def variable(d, offset=0):
    return block(f".stored (.start {d}) {offset}")


def shown(name, d, read="true", beside="", behind=""):
    """How the judging program shows one variable: name, distance, whether the header names the variable itself, the assumed functions beside it, and the structs behind it."""
    return rf"\({name}, \({d}, \({read}, \(\[{beside}\], \[{behind}\]\)\)\)\)"


def cases(codes, places, far, back):
    """{name: (function, its definitions, the facts about `outer`, a pattern for the answer)}. `places`: {function: [(distance, name)]}. `back`: the call of `hand_out` to an address in a register."""
    (err, _), (out, _) = places["which"]
    (one, _), = places["flush_out"]
    empty = next(d for d in range(err + 8, err + 32, 8) if d != out)          # Here the file names no variable.
    (its, _), = places["hand_out"]

    def stated(*blocks, arrays=(), facts=None, fn="which", assumed=None, name="stdout", also=None):
        head = {"code": f"OpenDoor.{fn}.code", "blocks": f"[{', '.join(blocks)}]", "arrays": f"[{', '.join(arrays)}]", "inputs": "[⟨0, 0, 32, []⟩]" if fn == "which" else "[]", "kept": "18", "answer": ".bits 0 0 64" if fn == "which" else ".bits 0 0 32"}
        models = "()"
        if fn == "hand_out":          # `f` behind the pointer in x0, or malloc behind the variable `hooks`.
            head |= {"answer": ".bits 0 0 32", "assumed": "[" + record({"entry": ".behind (.reg 0)", "room": "64", "calls": f"[{back:#x}]"} | assumed) + "]"}
            head |= {"vars": "[hooks]"} if "behindVar" in assumed.get("entry", "") else {}
            models = "((), ())" if "behindVar" in assumed.get("entry", "") else "(fun _ _ _ => True, ())"
        if fn == "flush_out":
            f, = far
            entry = {"entry": f".at_ {f['start']:#x}", "room": "4096", "calls": str(f["calls"]), "jumps": str(f["jumps"])}
            head["assumed"] = f"[{record(entry | assumed)}]"
            models = "(fun _ _ _ => True, ())"
        head |= also or {}
        said = f"def header_NAME : Header := {record(head)}\ndef NAME : Prop := CertifiedJoint header_NAME (Choice := Unit) .anywhere .back (fun _ => {models}) [] [] (fun _ _ => True) (fun _ _ => 4096) 4096 none (fun _ _ _ _ => True)\n"
        return fn, said, [(one, name)] if fn == "flush_out" else [(its, name)] if fn == "hand_out" else places["which"] if facts is None else facts

    four = [slot(err), variable(err), slot(out), variable(out)]
    form = r"in a form that is not supported\. Only `\.start d`"
    unknown = lambda d: rf"says that {d} bytes after the first instruction stands the address of something that the loader finds by its name\. The program file does not say so, or no compared code loads it"
    loud, quiet, calm = ({"outside": ".system .none", "says": ".described loud"}, {"says": ".described loud"}, {"says": ".described calm"})
    elsewhere = r"in `coded`, `points`, `structs`, `lists`, the length of an array, or a description in `assumed`\. `Header\.sound` in the library is false for it"
    beside = rf"^accepted: .*, variables of other files \[{shown('stdout', one, 'true', 'fflush')}\]$"
    pointer, held = "the function whose address stands in x0", "the function whose address stands in the variable hooks"
    alone = lambda who: rf"may change the memory of the C library: {who}\. That they leave environ alone would be an assumption\. This check supports it only for stdin, stdout, stderr"
    malloc = {"entry": f".behindVar {HOOKS:#x}", "outside": ".system (.gives (.reg 0))", "says": ".library .malloc"}
    beside_it = lambda **more: stated(slot(its), variable(its), fn="hand_out", **more)
    return {
        "right": (*stated(*four), rf"^accepted: .*, variables of other files \[{shown('stderr', err)}, {shown('stdout', out)}\]$"),
        "another_order": (*stated(*reversed(four)), rf"^accepted: .*{shown('stderr', err)}, {shown('stdout', out)}\]$"),
        "only_the_places": (*stated(slot(err), slot(out)), rf"^accepted: .*\[{shown('stderr', err, 'false')}, {shown('stdout', out, 'false')}\]$"),
        "as_an_array": (*stated(slot(err), slot(out), variable(out), arrays=[f"⟨8, .stored (.start {err}) 0, .fixed 1, .read⟩"]), rf"^accepted: .*\[{shown('stderr', err)}, {shown('stdout', out)}\]$"),
        "without_stdout": (*stated(*four[:2]), rf"leaves out the place {out} bytes after the first instruction\. The compared code loads the address of stdout from there"),
        "without_both": (*stated(), rf"leaves out the place {err} bytes"),
        "beside_the_place": (*stated(slot(empty), *four), unknown(empty)),
        "another_place_instead": (*stated(slot(empty), variable(empty), *four[2:]), unknown(empty)),
        "the_file_says_nothing": (*stated(*four, facts=[]), unknown(rf"({err}|{out})")),
        "place_twice": (*stated(*four, slot(err)), rf"names the place {err} bytes after the first instruction a second time"),
        "variable_twice": (*stated(*four, variable(out)), rf"names the variable whose address stands {out} bytes after the first instruction a second time"),
        "block_and_array": (*stated(*four, arrays=[f"⟨8, .stored (.start {err}) 0, .fixed 1, .read⟩"]), rf"names the variable whose address stands {err} bytes after the first instruction a second time"),
        "variable_without_its_place": (*stated(variable(err), *four[2:]), rf"names a variable by the address {err} bytes after the first instruction, but not the 8 bytes there"),
        "behind_the_variable": (*stated(*four, block(f".stored (.stored (.start {err}) 0) 0")), rf"^accepted: .*{shown('stderr', err, behind='the struct that the variable stderr points to')}"),
        "behind_the_variable_beside_an_assumed_one": (*stated(slot(one), variable(one), block(f".stored (.stored (.start {one}) 0) 0"), fn="flush_out", assumed=loud), r"names the struct that the variable stdout points to, and .* That they leave this struct alone would be an assumption"),
        "beside_the_variable": (*stated(*four, variable(err, 8)), form),
        "counted_on": (*stated(*four, block(f".after (.start {err}) 8")), form),
        "counted_back": (*stated(*four, block(f".before (.start {err + 8}) 8")), form),
        "by_an_index": (*stated(*four, block(f".plus (.reg 1) (.start {err}) 0 8")), form),
        "an_array_behind_it": (*stated(*four, arrays=[f"⟨1, .stored (.stored (.start {err}) 0) 0, .fixed 4, .read⟩"]), rf"^accepted: .*{shown('stderr', err, behind='the struct that the variable stderr points to')}"),
        "beside_an_assumed_one": (*stated(slot(one), variable(one), fn="flush_out", assumed=loud), beside),
        "it_makes_no_system_call": (*stated(slot(one), variable(one), fn="flush_out", assumed=quiet), beside),
        "it_leaves_the_library_alone": (*stated(slot(one), variable(one), fn="flush_out", assumed=calm), rf"^accepted: .*\[{shown('stdout', one)}\]$"),
        "another_variable_beside_it": (*stated(slot(one), variable(one), fn="flush_out", assumed=loud, name="environ"), r"may change the memory of the C library: fflush\. That they leave environ alone would be an assumption\. This check supports it only for stdin, stdout, stderr"),
        "beside_a_callback": (*beside_it(assumed=loud), rf"^accepted: .*\[{shown('stdout', its, 'true', pointer)}\]$"),
        "beside_a_callback_that_makes_no_system_call": (*beside_it(assumed=quiet), rf"^accepted: .*\[{shown('stdout', its, 'true', pointer)}\]$"),
        "beside_a_calm_callback": (*beside_it(assumed=calm), rf"^accepted: .*\[{shown('stdout', its)}\]$"),
        "beside_malloc_behind_a_variable": (*beside_it(assumed=malloc), rf"^accepted: .*\[{shown('stdout', its, 'true', held)}\]"),
        "another_variable_beside_a_callback": (*beside_it(assumed=loud, name="environ"), alone(pointer)),
        "another_variable_beside_a_calm_callback": (*beside_it(assumed=calm, name="environ"), rf"^accepted: .*\[{shown('environ', its)}\]$"),
        "another_variable_beside_malloc_behind_a_variable": (*beside_it(assumed=malloc, name="environ"), alone(held)),
        "a_function": (*stated(*four[2:], slot(err), facts=[(err, outer.Number("free")), (out, "stdout")]), rf"^accepted: .*\[{shown('free', err, 'false')}, {shown('stdout', out)}\]$"),
        "memory_behind_a_function": (*stated(*four, facts=[(err, outer.Number("free")), (out, "stdout")]), rf"names memory behind the address {err} bytes after the first instruction\. The program file has the address of a function there"),
        "an_array_behind_a_function": (*stated(slot(err), *four[2:], arrays=[f"⟨8, .stored (.start {err}) 0, .fixed 1, .read⟩"], facts=[(err, outer.Number("free")), (out, "stdout")]), rf"names memory behind the address {err} bytes after the first instruction\. The program file has the address of a function there"),
        "without_the_place_of_a_function": (*stated(*four[2:], facts=[(err, outer.Number("free")), (out, "stdout")]), rf"leaves out the place {err} bytes after the first instruction\. The compared code loads the address of free from there"),
        "a_coded_argument_behind_a_function": (*stated(slot(err), *four[2:], also={"coded": f"[⟨.stored (.start {err}) 0, fun _ => some 1⟩]"}, facts=[(err, outer.Number("free")), (out, "stdout")]), elsewhere),
        "a_coded_argument_behind_a_variable": (*stated(*four, also={"coded": f"[⟨.stored (.start {err}) 0, fun _ => some 1⟩]"}), elsewhere),
        "the_length_of_an_array_in_a_variable": (*stated(*four, arrays=[f"⟨1, .reg 1, .stored (.stored (.start {err}) 0) 0 4, .read⟩"]), elsewhere),
        "the_place_as_a_pointer_into_the_file": (*stated(slot(err), *four[2:], also={"points": f"[(.stored (.start {err}) 0, {codes['which'][0]:#x})]"}, facts=[(err, outer.Number("free")), (out, "stdout")]), elsewhere),
        "a_call_through_the_place": (*stated(slot(its), fn="hand_out", assumed=loud | {"entry": f".behind (.stored (.start {its}) 0)"}, name=outer.Number("free")), rf"^accepted: .*\[{shown('free', its, 'false')}\]$"),
        "a_call_through_the_place_of_a_variable": (*stated(slot(its), fn="hand_out", assumed=loud | {"entry": f".behind (.stored (.start {its}) 0)"}), r"says that stdout itself is a function\. In the program file it is a variable"),
        "a_call_to_the_place_itself": (*stated(slot(its), fn="hand_out", assumed=loud | {"entry": f".behind (.start {its})"}, name=outer.Number("free")), rf"names the place {its} bytes after the first instruction itself as a function"),
        "a_function_beside_an_assumed_one": (*stated(slot(one), fn="flush_out", assumed=loud, name=outer.Number("free")), rf"^accepted: .*\[{shown('free', one, 'false')}\]$"),
        "another_variable_beside_a_calm_one": (*stated(slot(one), variable(one), fn="flush_out", assumed=calm, name="environ"), rf"^accepted: .*\[{shown('environ', one)}\]$"),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("--elf", "--dir"):
        parser.add_argument(name, required=True, type=pathlib.Path)
    parser.add_argument("--lean", required=True)
    parser.add_argument("--module", default="CertiFFI.Card.Entry.CallSafety.JointClaim")
    opts = parser.parse_args()
    folder, data = opts.dir.resolve(), opts.elf.read_bytes()
    codes, places, far = {}, {}, []
    for fn, names, told in (("which", ["stderr", "stdout"], []), ("flush_out", ["stdout"], ["fflush"]), ("hand_out", ["stdout"], [])):
        outside = {}
        paths.reached(opts.elf, fn, [], [], edges={}, described=told, outside=outside, foreign=names)
        file = shifted.File(data)
        file.assumed, file.late, file.outer, file.outside_names = tuple(told), True, {}, names
        codes[fn] = file.function(fn, [], (), told, (), None, True)
        places[fn] = outer.distances(file.outer, codes[fn][0], names)
        far = joint.far({fn: codes[fn]}, outside, told) if told else far
    if [n for _, n in places["which"]] != ["stderr", "stdout"] or len(far) != 1:
        raise SystemExit("NOT TRIED: this is not the program that these trials are about")
    places_of = joint.registers({"hand_out": codes["hand_out"]})
    if len(places_of["calls"]) != 1:
        raise SystemExit("NOT TRIED: this is not the program that these trials are about")
    tried = cases(codes, places, far, places_of["calls"][0])
    source = folder / "OpenDoor" / "trials.lean"
    source.write_text(HEAD.format(module=opts.module, hooks=HOOKS) + "\n".join(body.replace("NAME", name) for name, (_, body, _, _) in tried.items()) + "\nend OpenDoor.trials\nend\n", encoding="utf-8")
    command = opts.lean.replace("{dir}", str(folder)).split()
    for part in [*(folder / "OpenDoor" / f"{fn}.lean" for fn in codes), source]:
        status, said = check.run(command, folder, part, "-o", str(part.with_suffix(".olean")))
        if status:
            raise SystemExit(f"NOT TRIED: {part.name} does not compile:\n{said[:4000]}")
    turns = {}
    for name, (fn, _, facts, _) in tried.items():
        turns.setdefault((fn, tuple((d, one, isinstance(one, outer.Number)) for d, one in facts), "malloc_behind" in name), []).append(name)
    bad = 0
    for (fn, facts, held), names in turns.items():
        status, said = ask(command, folder, "--joint-forms", [*(f"OpenDoor.{x}" for x in codes), "OpenDoor.trials"], f"OpenDoor.{fn}.code", "",
                           joint.facts(slot=None, signs=False, links={}, functions=far if fn == "flush_out" else [], moved=True, codes={fn: codes[fn]}, outer=[(d, outer.Number(one) if code else one) for d, one, code in facts], places=places_of if fn == "hand_out" else None), *([f"variable:hooks:{HOOKS}:8:rw"] if held else []), *(f"OpenDoor.trials.{name}" for name in names))
        try:
            answers = {x["name"].rsplit(".", 1)[1]: x["said"] for x in json.loads(said.strip().splitlines()[-1])}
        except (ValueError, TypeError, IndexError):
            raise SystemExit("NOT TRIED: the judging program broke off:\n" + said[-3000:])
        for name in names:
            one, got = tried[name][3], " ".join(answers.get(name, "no answer").split())
            right = bool(re.search(one if one.startswith("^") else "^refused: .*(" + one + ")", got))
            bad += not right
            print(f"{'ok' if right else 'BAD'} {name}: {got[:900]}")
    print(f"END: {len(tried)} trials, " + ("all as expected" if not bad else f"{bad} BAD"))
    return int(bad > 0)


if __name__ == "__main__":
    sys.exit(main())
