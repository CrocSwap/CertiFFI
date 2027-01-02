# SPDX-License-Identifier: Apache-2.0
"""Trials for assumed functions whose address is found from the program file on: in the table of the loader, or in a struct that a variable points to. Right statements, and others that differ
from them in ONE point and must be refused, each for its own reason. None is proved: `check` looks at the form first.

    python3 -B -m tools.open_door.tricks_pointed --elf FILE --dir DIR --lean "COMMAND {dir}" [--module MODULE]

FILE is a library linked with -z now, and compiled with -fno-plt and -fPIC, made from this:

    struct object { long count; };
    struct ops { long size; long (*open)(long); };
    struct class { long size; struct ops *ops; void (*finalize)(struct object *); };
    extern struct class *parent_class;
    static struct class *mine;
    extern void (*hook)(struct object *);
    extern void note(struct object *);
    void set_mine(struct class *c) { mine = c; }
    long finish(struct object *o) { note(o); parent_class->finalize(o); return 7; }
    long finish_mine(struct object *o) { note(o); mine->finalize(o); return 7; }
    long open_it(long x) { return parent_class->ops->open(x) + 1; }
    long drop(struct object *o) { note(o); hook(o); return 7; }

DIR holds what `listing` has written for the last four functions, with --outer note, --outer parent_class, --outer hook and --variable mine where the code uses them."""
import argparse
import json
import pathlib
import re
import sys

from . import check, joint, listing, outer, paths, shifted
from .tricks_common import ask
from .tricks_joint import record

HEAD = """import {module}
import OpenDoor.finish
import OpenDoor.finish_mine
import OpenDoor.open_it
import OpenDoor.drop
noncomputable section
namespace OpenDoor.trials
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std
set_option autoImplicit false
def loud : Described := {{ library := true, inputs := [⟨0, 0, 64, []⟩], answer := .bits 0 0 64, allowed := fun _ _ => True }}
def calm : Described := {{ inputs := [⟨0, 0, 64, []⟩], answer := .bits 0 0 64, allowed := fun _ _ => True }}
"""
WORD = "⟨{}, 8, 1, []⟩"


def block(place, size=8, use=".read", null="false"):
    return f"⟨{place}, {size}, 8, [{', '.join(WORD.format(8 * i) for i in range(size // 8))}], {use}, {null}, false⟩"


def stored(place, *offsets):
    for o in offsets:
        place = f"(.stored {place} {o})"
    return place


def cases(places, own, calls, mine):
    """{name: (function, its definitions, a pattern for the answer)}. `places`: {function: {name: distance}}. `own`: the distance of `mine` from finish_mine. `calls`: {function: its calls to an address in a register}."""
    note, parent = places["finish"]["note"], places["finish"]["parent_class"]
    near, deep = places["finish_mine"]["note"], places["open_it"]["parent_class"]
    by, held = places["drop"]["note"], places["drop"]["hook"]
    at = lambda d: f"(.start {d})"

    def stated(fn, blocks, entries, says=("loud", "loud"), also=None):
        assumed = [record({"entry": f".behind {one}", "room": "64", "calls": f"[{call:#x}]", "says": f".described {kind}"} | ({"outside": ".system .none"} if kind == "loud" else {})) for one, call, kind in zip(entries, calls[fn], says)]
        head = {"code": f"OpenDoor.{fn}.code", "blocks": f"[{', '.join(blocks)}]", "inputs": "[⟨0, 0, 64, []⟩]", "kept": "18", "answer": ".bits 0 0 64", "assumed": f"[{', '.join(assumed)}]"} | (also or {})
        models = "(" + "fun _ _ _ => True, " * len(assumed) + "())"
        return fn, (f"def header_NAME : Header := {record(head)}\n"
                    f"def NAME : Prop := CertifiedJoint header_NAME (Choice := Unit) .anywhere .back (fun _ => {models}) [] [] (fun _ _ => True) (fun _ _ => 4096) 4096 none (fun _ _ _ _ => True)\n")

    first = block(at(note))
    far = [first, block(at(parent)), block(stored(at(parent), 0)), block(stored(at(parent), 0, 0), 24)]
    both = [stored(at(note), 0), stored(at(parent), 0, 0, 16)]
    here = [block(at(near)), block(at(own)), block(stored(at(own), 0), 24)]
    through = [stored(at(near), 0), stored(at(own), 0, 16)]
    chain = [block(at(deep)), block(stored(at(deep), 0)), block(stored(at(deep), 0, 0), 24), block(stored(at(deep), 0, 0, 8), 16)]
    last = [stored(at(deep), 0, 0, 8, 8)]
    table = "the function that the loader has entered for note"
    struct = "the struct that the variable {} points to"
    behind = "the function at byte 16 of the struct behind {}"
    vars_ = f'[⟨"mine", {mine:#x}, 8, [{WORD.format(0)}], false⟩]'
    got = lambda name, d, beside, structs: re.escape(f"({name}, ({d}, (true, ([{beside}], [{structs}]))))")
    return {
        "behind_a_variable": (*stated("finish", far, both), rf"^accepted: .*{got('parent_class', parent, table + ', ' + behind.format('parent_class'), struct.format('parent_class'))}"),
        "beside_calm_ones_too": (*stated("finish", far, both, ("calm", "calm")), rf"^accepted: .*{got('parent_class', parent, table + ', ' + behind.format('parent_class'), struct.format('parent_class'))}"),
        "behind_a_variable_of_this_file": (*stated("finish_mine", here, through), rf"^accepted: .*variables of this file \[{re.escape(f'(mine, ({own}, ([' + table + ', ' + behind.format('mine') + '], [' + struct.format('mine') + '])))')}\]"),
        "a_struct_behind_a_struct": (*stated("open_it", chain, last), rf"^accepted: .*the function at byte 8 of the struct behind byte 8 of the struct behind parent_class"),
        "in_a_variable_of_another_file": (*stated("drop", [block(at(by)), block(at(held)), block(stored(at(held), 0))], [stored(at(by), 0), stored(at(held), 0, 0)]),
            rf"^accepted: .*{got('hook', held, table + ', the function whose address stands in the variable hook', '')}"),
        "that_variable_is_missing": (*stated("drop", [block(at(by)), block(at(held))], [stored(at(by), 0), stored(at(held), 0, 0)]), r"has the function whose address stands in the variable hook, and .* doesn't name the variable hook"),
        "the_struct_is_missing": (*stated("finish", far[:3], both), r"`assumed` .*doesn't name the struct that the variable parent_class points to"),
        "the_variable_is_missing": (*stated("finish", [*far[:2], far[3]], both), r"names the struct that the variable parent_class points to, but not the variable parent_class, where its address stands"),
        "its_place_is_missing": (*stated("finish", [first, *far[2:]], both), rf"{parent} bytes after the first instruction, but not the 8 bytes there"),
        "the_place_of_note_is_missing": (*stated("finish", far[1:], both), rf"leaves out the place {note} bytes after the first instruction"),
        "the_middle_struct_is_missing": (*stated("open_it", [*chain[:2], chain[3]], last), r"but not the struct that the variable parent_class points to, where its address stands"),
        "the_last_struct_is_missing": (*stated("open_it", chain[:3], last), r"doesn't name the struct to which byte 8 of the struct that the variable parent_class points to points"),
        "code_behind_a_function": (*stated("finish", far, [stored(at(note), 0, 0), both[1]]), r"is found in the memory behind note\. The program file has the address of a function there"),
        "a_variable_as_a_function": (*stated("finish", far, [both[0], stored(at(parent), 0)]), r"says that parent_class itself is a function\. In the program file it is a variable"),
        "a_place_that_the_file_does_not_have": (*stated("finish", far, [both[0], stored(at(parent + 800), 0, 0, 16)]), rf"is found from the place {parent + 800} bytes after the first instruction on\. The program file has no address there"),
        "this_file_s_variable_in_vars_too": (*stated("finish_mine", here, through, also={"vars": vars_}), r"names 1, --variable gives 0 \(beside mine, which `blocks` names by the distance from the first instruction\)"),
        "this_file_s_variable_only_in_vars": (*stated("finish_mine", here[:1], through, also={"vars": vars_}), r"doesn't name the struct that the variable mine points to"),
        "this_file_s_variable_nowhere": (*stated("finish_mine", here[:1], through), r"has 0 variables, and 1 are given with --variable"),
        "the_function_in_this_file_s_variable_itself": (*stated("finish_mine", here, [through[0], stored(at(own), 0)]), r"For a variable of this file itself write `\.behindVar`"),
        "this_file_s_variable_for_nothing": (*stated("finish_mine", here, [through[0], "(.reg 1)"]), r"supports that only for a variable through which the address of a function in `assumed` is found"),
        "a_struct_for_nothing": (*stated("finish", far, [both[0], "(.reg 1)"]), r"That they leave parent_class alone would be an assumption"),
        "a_place_beside_this_file_s_variable": (*stated("finish_mine", [*here, block(at(own + 8))], through), rf"says that {own + 8} bytes after the first instruction stands the address of something"),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("--elf", "--dir"):
        parser.add_argument(name, required=True, type=pathlib.Path)
    parser.add_argument("--lean", required=True)
    parser.add_argument("--module", default="CertiFFI.Card.Entry.CallSafety.JointClaim")
    opts = parser.parse_args()
    folder, data = opts.dir.resolve(), opts.elf.read_bytes()
    codes, facts = {}, {}
    for fn, names, told in (("finish", ["note", "parent_class"], []), ("finish_mine", ["note"], ["mine"]), ("open_it", ["parent_class"], []), ("drop", ["note", "hook"], [])):
        paths.reached(opts.elf, fn, [], [], edges={}, described=[], outside={}, foreign=names, places=told)
        file = shifted.File(data)
        file.assumed, file.late, file.outer, file.outside_names = (), True, {}, names
        start = file.read_one(fn)[0]
        spans = [(fn, start, len(file.read_one(fn)[1]))]
        given = check.variables_of(data, told, spans)
        codes[fn] = file.function(fn, [], listing.ranges_of(data, [], told, spans), [], (), None, True)
        facts[fn] = outer.distances(file.outer, codes[fn][0], names), given, joint.registers({fn: codes[fn]})
    calls = {fn: one[2]["calls"] for fn, one in facts.items()}
    if {fn: len(x) for fn, x in calls.items()} != {"finish": 2, "finish_mine": 2, "open_it": 1, "drop": 2}:
        raise SystemExit("NOT TRIED: this is not the program that these trials are about")
    (mine,) = facts["finish_mine"][1]
    tried = cases({fn: {str(name): d for d, name in one[0]} for fn, one in facts.items()}, mine.at - codes["finish_mine"][0], calls, mine.at)
    source = folder / "OpenDoor" / "trials.lean"
    source.write_text(HEAD.format(module=opts.module) + "\n".join(body.replace("NAME", name) for name, (_, body, _) in tried.items()) + "\nend OpenDoor.trials\nend\n", encoding="utf-8")
    command = opts.lean.replace("{dir}", str(folder)).split()
    for part in [*(folder / "OpenDoor" / f"{fn}.lean" for fn in codes), source]:
        status, said = check.run(command, folder, part, "-o", str(part.with_suffix(".olean")))
        if status:
            raise SystemExit(f"NOT TRIED: {part.name} does not compile:\n{said[:4000]}")
    bad = 0
    for fn, (places, given, registers) in facts.items():
        names = [name for name, one in tried.items() if one[0] == fn]
        status, said = ask(command, folder, "--joint-forms", [*(f"OpenDoor.{x}" for x in codes), "OpenDoor.trials"], f"OpenDoor.{fn}.code", "",
                           joint.facts(slot=None, signs=False, links={}, functions=[], moved=True, codes={fn: codes[fn]}, outer=places, places=registers, pointers=outer.own_places(given, codes[fn][0])),
                           *(f"variable:{v.name}:{v.at}:{v.size}:rw" for v in given), *(f"OpenDoor.trials.{name}" for name in names))
        try:
            answers = {x["name"].rsplit(".", 1)[1]: x["said"] for x in json.loads(said.strip().splitlines()[-1])}
        except (ValueError, TypeError, IndexError):
            raise SystemExit("NOT TRIED: the judging program broke off:\n" + said[-3000:])
        for name in names:
            one, got = tried[name][2], " ".join(answers.get(name, "no answer").split())
            right = bool(re.search(one if one.startswith("^") else "^refused: .*(" + one + ")", got))
            bad += not right
            print(f"{'ok' if right else 'BAD'} {name}: {got[:900]}")
    print(f"END: {len(tried)} trials, " + ("all as expected" if not bad else f"{bad} BAD"))
    return int(bad > 0)


if __name__ == "__main__":
    sys.exit(main())
