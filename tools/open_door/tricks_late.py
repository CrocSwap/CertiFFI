# SPDX-License-Identifier: Apache-2.0
"""Trials for `slots` in the joint claim: places in the loader's table that glibc's loader fills at the first call of a function. A right statement, and others that differ from it in ONE point and must be refused, each for its own reason.
None is proved: `check` looks at the form first.

    python3 -B -m tools.open_door.tricks_late --elf FILE --dir DIR --lean "COMMAND {dir}" [--module MODULE]

FILE is a library linked with -z lazy and -z relro, and without a mark for BTI, made from this:

    #include <stdlib.h>
    #include <string.h>
    extern long told(long);
    long three(const char *s, void *p) { long n = strlen(s); n += told(n); free(p); return n; }
    void *fresh(const char *s) { return malloc(strlen(s)); }
    void *moved(void *p, const char *s) { return realloc(p, strlen(s)); }

DIR holds what `listing` has written for the three functions. The judge reads the statements about `three` twice: as the file is, and as if it were linked with -z now."""
import argparse
import json
import pathlib
import re
import sys

from . import check, joint, paths, shifted, stubs
from .tricks_joint import record
from .tricks_common import ask

HEAD = """import {module}
import CertiFFI.Card.Entry.CallSafety.JointHanded
import OpenDoor.three
import OpenDoor.fresh
import OpenDoor.moved
noncomputable section
namespace OpenDoor.trials
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std
set_option autoImplicit false
def loud : Described := {{ library := true, inputs := [⟨0, 0, 64, []⟩], answer := .bits 0 0 64, allowed := fun _ _ => True }}
def calm : Described := {{ inputs := [⟨0, 0, 64, []⟩], answer := .bits 0 0 64, allowed := fun _ _ => True }}
"""
NOT_YET_END = r"The two are not supported together yet\. Link the file with -z now"
NOT_YET = r"this file is not linked with -z now, and .* blocks of memory.*The two are not supported together yet\. Link the file with -z now"
DEALS = {"strlen": ".system .none", "told": ".system .none", "free": ".system (.takes 0)", "malloc": ".system (.gives (.reg 0))", "realloc": ".system (.moves 0 (.reg 1))"}


def cases(own, far):
    """{name: (function, its definitions, a pattern for the answer)}. `far`: {function: what the judge knows of the functions that it calls}."""
    def stated(fn="three", header={}, **changed):
        said, models = [], []
        for f in far[fn]:
            entry = {"entry": f".at_ {f['start']:#x}", "room": "976", "calls": hexes(f["calls"]), "jumps": hexes(f["jumps"]), "outside": DEALS[f["name"]], "says": ".described loud" if f["name"] == "told" else f".library .{f['name']}"}
            said.append(record(entry | changed.get(f["name"], {})))
            models.append("(fun _ _ _ => True)" if f["name"] == "told" else "()")
        head = {"code": f"OpenDoor.{fn}.code", "assumed": f"[{', '.join(said)}]", "inputs": "[⟨0, 0, 64, []⟩, ⟨1, 0, 64, []⟩]", "free18": "true", "kept": "18", "answer": ".bits 0 0 64", "slots": hexes(f["late"] for f in far[fn])} | header
        return (fn, f"def header_NAME : Header := {record({k: v for k, v in head.items() if v is not None})}\ndef NAME : Prop := CertifiedJoint header_NAME (Choice := Unit) .anywhere .back (fun _ => {'(' + ', '.join([*models, '()']) + ')'}) [] [] "
                "(fun _ _ => True) (fun _ _ => 1072) 1072 none (fun _ _ _ _ => True)" + (" (handedAt header_NAME [(.reg 1, 0)])" if fn == "three" else "") + "\n")

    slot = {f["name"]: f["late"] for f in far["three"]}
    all_ = sorted(slot.values())
    first = {n: rf"The first call of {n} runs the loader's own code, for this file is not linked with -z now" for n in slot}
    return {
        "right": (*stated(), r"^accepted: "),
        "another_order": (*stated(header={"slots": hexes(reversed(all_))}), r"^accepted: "),
        "no_slots": (*stated(header={"slots": None}), rf"`slots` in the header of \S+ must name {all_[0]:#x}"),
        **{f"without_{n}": (*stated(header={"slots": hexes(x for x in all_ if x != at)}), rf"`slots` in the header of \S+ must name {at:#x}: this file is not linked with -z now, so the loader fills the slot of {n}") for n, at in slot.items()},
        "one_too_many": (*stated(header={"slots": hexes([*all_, max(all_) + 8])}), rf"`slots` in the header of \S+ names {max(all_) + 8:#x}\. No assumed function"),
        "beside_the_slot": (*stated(header={"slots": hexes([*all_[1:], all_[0] + 4])}), rf"`slots` in the header of \S+ names {all_[0] + 4:#x}\. No assumed function"),
        "the_stub_itself": (*stated(header={"slots": hexes([*all_[1:], far["three"][0]["start"]])}), r"`slots` in the header of \S+ names \S+\. No assumed function"),
        "one_twice": (*stated(header={"slots": hexes([*all_, all_[0]])}), r"`slots` in the header of \S+ names a place twice"),
        "a_name_for_a_place": ("three", "def place_NAME : Nat := " + hex(all_[0]) + "\n" + stated(header={"slots": f"[place_NAME, {', '.join(map(hex, all_[1:]))}]"})[1], r"^accepted: "),
        **{f"room_of_{n}": (*stated(**{n: {"room": "960"}}), first[n] + rf"\. It may change 976 bytes below the stack pointer, and .* gives {n} a `room` of 960\. Write at least 976") for n in slot},
        **{f"{n}_makes_no_system_call": (*stated(**{n: {"outside": ".quiet"}}), first[n] + r", and that code may make a system call\. .* says of " + n) for n in ("strlen", "told")},
        "told_leaves_the_library_alone": (*stated(told={"says": ".described calm"}), first["told"] + r", and that code changes the slot, .*Write `library := true`"),
        "told_quiet_and_calm": (*stated(told={"says": ".described calm", "outside": ".quiet"}), first["told"] + r", and that code may make a system call"),
        **{f"told_keeps_x{r}": (*stated(told={"keeps": f"[{r}]"}), first["told"] + rf", and that code changes x{r}\.") for r in range(10, 16)},
        "told_keeps_x9": (*stated(told={"keeps": "[9]"}), r"^accepted: "),
        "new_memory": (*stated("fresh"), r"^accepted: "),
        "new_memory_of_our_own": (*stated("fresh", malloc={"outside": ".system (.gives (.reg 0) (.every 8))", "says": ".library (.allocator (.gives (.reg 0) (.every 8)) false)"}), r"neither malloc nor calloc of the C library.*" + NOT_YET_END),
        "new_memory_told": (*stated("fresh", malloc={"outside": ".system (.told [] 8)"}), r"neither malloc nor calloc of the C library.*" + NOT_YET_END),
        "all_bound": (*stated(header={"slots": None}, strlen={"outside": ".quiet"}), rf"`slots` in the header of \S+ must name {all_[0]:#x}"),
        "moved_memory": (*stated("moved"), NOT_YET),
    }


def hexes(numbers):
    return f"[{', '.join(map(hex, numbers))}]"


NOW = {"all_bound": r"^accepted: ", "no_slots": r"`outside` of strlen in \S+ in the header of \S+ must be `\.quiet`: a contract of the library is only for functions without system calls", "right": r"`slots` in the header of \S+ names \S+\. No assumed function .*This code has no such slot: leave `slots` out"}


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("--elf", "--dir"):
        parser.add_argument(name, required=True, type=pathlib.Path)
    parser.add_argument("--lean", required=True)
    parser.add_argument("--module", default="CertiFFI.Card.Entry.CallSafety.JointClaim")
    opts = parser.parse_args()
    folder, data = opts.dir.resolve(), opts.elf.read_bytes()
    library = {"three": ["strlen", "free"], "fresh": ["strlen", "malloc"], "moved": ["strlen", "realloc"]}
    codes, far = {}, {}
    for fn, names in library.items():
        outside, told = {}, ["told"] if fn == "three" else []
        paths.reached(opts.elf, fn, [], [], edges={}, library=names, described=told, outside=outside)
        file = shifted.File(data)
        file.assumed, file.late = tuple(told), True
        codes[fn] = file.function(fn, [], (), (*names, *told), (), None, True)
        far[fn] = joint.far({fn: codes[fn]}, outside, told)
    if stubs.at_once(shifted.File(data)) or shifted.bti(data) or any("late" not in f for fs in far.values() for f in fs) or [len(fs) for fs in far.values()] != [3, 2, 2]:
        raise SystemExit("NOT TRIED: this is not the program that these trials are about")
    tried = cases(codes["three"][0], far)
    source = folder / "OpenDoor" / "trials.lean"
    source.write_text(HEAD.format(module=opts.module) + "\n".join(body.replace("NAME", name) for name, (_, body, _) in tried.items()) + "\nend OpenDoor.trials\nend\n", encoding="utf-8")
    command = opts.lean.replace("{dir}", str(folder)).split()
    for part in [*(folder / "OpenDoor" / f"{fn}.lean" for fn in codes), source]:
        status, said = check.run(command, folder, part, "-o", str(part.with_suffix(".olean")))
        if status:
            raise SystemExit(f"NOT TRIED: {part.name} does not compile:\n{said[:4000]}")
    bound = {fn: [{k: v for k, v in f.items() if k != "late"} for f in fs] for fn, fs in far.items()}
    turns = [("", fn, far[fn], {name: wanted for name, (of, _, wanted) in tried.items() if of == fn}) for fn in codes] + [("linked_with_z_now.", "three", bound["three"], NOW)]
    bad = count = 0
    for turn, fn, functions, wanted in turns:
        status, said = ask(command, folder, "--joint-forms", [*(f"OpenDoor.{x}" for x in codes), "OpenDoor.trials"], f"OpenDoor.{fn}.code", "",
                           joint.facts(slot=None, signs=False, links={}, functions=functions, moved=True, codes={fn: codes[fn]}), *(f"OpenDoor.trials.{name}" for name in wanted))
        try:
            answers = {x["name"].rsplit(".", 1)[1]: x["said"] for x in json.loads(said.strip().splitlines()[-1])}
        except (ValueError, TypeError, IndexError):
            raise SystemExit("NOT TRIED: the judging program broke off:\n" + said[-3000:])
        for name, one in wanted.items():
            got = " ".join(answers.get(name, "no answer").split())
            right = bool(re.search(one if one.startswith("^") else "^refused: .*(" + one + ")", got))
            bad, count = bad + (not right), count + 1
            print(f"{'ok' if right else 'BAD'} {turn}{name}: {got[:300]}")
    print(f"END: {count} trials, " + ("all as expected" if not bad else f"{bad} BAD"))
    return int(bad > 0)


if __name__ == "__main__":
    sys.exit(main())
