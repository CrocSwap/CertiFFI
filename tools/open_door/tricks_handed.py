# SPDX-License-Identifier: Apache-2.0
"""Trials for blocks of an allocator that the caller hands over (`handed` in the joint claim): right statements, and others that differ from one in ONE point and must be refused, each for its own reason. None is proved.

    python3 -B -m tools.open_door.tricks_handed --elf FILE [--free FILE2] --dir DIR --lean "COMMAND {dir}"

FILE is the own example, built from C: `drop(b, release)` jumps to `release` with b->data. DIR holds the file that `listing` has written for it.
FILE2 is a second one: `give(b, release)` calls `free` of the C library with b->data, and then jumps to `release` with b. With it the trials for --library free run instead (`listing` for `give`, too).
While judge.lean keeps `handed` closed, the trials run with a copy of it in DIR in which this one name is open, and one trial shows that the real one refuses."""
import argparse
import json
import pathlib
import re
import sys
from unittest import mock

from . import check, joint, paths, shifted, tricks_common
from .tricks_joint import record

HEAD = """import CertiFFI.Card.Entry.CallSafety.JointHandedUnless
import CertiFFI.Card.Entry.CallSafety.JointHandedFrom
import OpenDoor.drop
noncomputable section
namespace OpenDoor.trials
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std
set_option autoImplicit false
def box : Block := ⟨.reg 0, 16, 8, [⟨0, 4, 1, []⟩, ⟨8, 8, 1, []⟩], .read, false, false⟩
def number : Handed.Field := ⟨.reg 0, 0, 4⟩
def rows : StructArray := { first := ⟨.reg 2, 24, 8, [⟨0, 4, 1, []⟩, ⟨8, 8, 1, []⟩], .read, false, false⟩, count := .endsAt (.reg 3) }
def apart : StructArray := { first := ⟨.reg 2, 16, 8, [⟨0, 8, 1, []⟩, ⟨8, 4, 1, []⟩], .read, false, false⟩, count := .is (.fixed 2) }
"""
OPEN = "def jointOpen : List Name :=\n  [`fixed,"


def cases(jump):
    """{name: (its definitions, a pattern for the answer)}. `jump`: the place of the last jump."""
    def stated(handed="handedAt header_NAME [(.stored (.reg 0) 8, 0)]", said={}, told={}, header={}, other=None, more="", box="box"):
        what = {"library": "true", "inputs": "[⟨0, 0, 64, []⟩]", "answer": ".void", "allowed": "fun _ _ => True"}
        entry = {"entry": ".behind (.reg 1)", "room": "64", "calls": "[]", "jumps": f"[{jump:#x}]", "outside": ".system (.takes 0)", "says": ".described says_NAME"}
        text = [f"def says_NAME : Described := {record(what | told)}", f"def release_NAME : Assumption := {record(entry | said)}"]
        if other:
            text += [f"def other_NAME : Assumption := {record(entry | other)}"]
        head = {"code": "OpenDoor.drop.code", "reaches": "fun _ => []", "blocks": f"[{box}]", "free18": "true", "kept": "18", "answer": ".void", "assumed": "[release_NAME, other_NAME]" if other else "[release_NAME]"} | header
        any_ = "(fun _ _ _ => True)"
        return "\n".join(text) + (f"\ndef header_NAME : Header := {record(head)}\n{more}\ndef NAME : Prop := CertifiedJoint header_NAME (Choice := Unit) .anywhere .back (fun _ => ({any_}, {any_ + ', ' if other else ''}())) [] [] "
                                  f"(fun _ _ => True) (fun _ _ => 64) 64 none (fun _ _ _ _ => True) ({handed})\n")

    at = lambda places: f"handedAt header_NAME [{places}]"
    form = r"This check can't say in words which blocks another function names"
    but = lambda buts, header="header_NAME": f"handedUnless {header} [(.stored (.reg 0) 8, 0)] [{buts}]"
    bad_but = r"each exception must name a place of the list, and a byte inside a block of the header"
    place = r"each place must be an argument register, x0 to x7, or a field of 8 bytes"
    fits = r"entry \d of `handed` in \S+ does not fit the header"
    entries = lambda *list_, header="header_NAME": f"handedFrom {header} [{', '.join(list_)}]"
    data = lambda more="": f".computed {{ pointer := .stored (.reg 0) 8, size := {{ fixed := 8 }}{more} }}"
    ranked = {"structs": "[rows]"}
    from_ = lambda said, shown: r"^accepted: .*, handed from \[" + said + r"\], examples for \[" + shown + r"\]" + taken
    # The whole entry as the judge writes it, so no number of it can go astray.
    word = {"struct": "x0", "place": "[x0]", "size": 4}
    computed = json.dumps([{"kind": "computed", "place": "[x0 + 8]", "before": {"fixed": 0, "each": {"times": 8, "power": False, "number": word}, "more": [{"when": {"number": word, "above": 2}, "bytes": 8}]},
                            "size": {"fixed": 8, "each": None, "more": []}, "only": [{"number": word, "clear": 31}]}, {"kind": "at", "place": "x0", "size": 16}], sort_keys=True, separators=(",", ":"))[1:-1]
    taken = r", taken by \(some \(the function whose address stands in x1, 0\)\)$"
    return {
        "right": (stated(), r"^accepted: .*, handed \[\(\[x0 \+ 8\], 0\)\]" + taken),
        "with_a_size": (stated(at("(.stored (.reg 0) 8, 24)")), r"^accepted: .*, handed \[\(\[x0 \+ 8\], 24\)\]" + taken),
        "a_register": (stated(at("(.reg 0, 16)")), r"^accepted: .*, handed \[\(x0, 16\)\]" + taken),
        "two_blocks": (stated(at("(.stored (.reg 0) 8, 0), (.reg 0, 16)")), r"^accepted: .*, handed \[\(\[x0 \+ 8\], 0\), \(x0, 16\)\]" + taken),
        "behind_a_definition": (stated("mine_NAME", more="def mine_NAME : (header_NAME).Seen → (header_NAME).Held → List (BitVec 64 × Nat) := handedAt header_NAME [(.stored (.reg 0) 8, 0)]"), r"^accepted: .*, handed \[\(\[x0 \+ 8\], 0\)\]" + taken),
        "from_a_place": (stated(entries(".at_ (.stored (.reg 0) 8) 24")), from_(r"\{[^{}]*\}", "")),
        "from_computed": (stated(entries(data(", before := { each := some (8, .field number), more := [(.above number 2, 8)] }, only := [.clear number 31]"), ".at_ (.reg 0) 16")), from_(re.escape(computed), "0")),
        "from_two_conditions": (stated(entries(data(", only := [.clear number 0, .above number 2]"))), from_(r'.*"clear":0.*"above":2.*', "0")),
        "from_beside_a_changed_block": (stated(entries(data()), told={"blocks": "[⟨.reg 0, 8, 8, [⟨0, 8, 1, []⟩], .update, false, false⟩]"}),
                                        r"^accepted: .*, descriptions \[\(the function whose address stands in x1 reads \[\], changes \[8 bytes at x0\], double false\)\].*, handed from \[\{.*\}\], examples for \[0\]" + taken),
        "from_two_to_a_byte": (stated(entries(data(", before := { each := some (8, .twoTo ⟨.reg 0, 4, 1⟩) }")), box="{ box with parts := [⟨0, 4, 1, []⟩, ⟨4, 1, 1, []⟩, ⟨8, 8, 1, []⟩] }"), from_(r'.*"power":true.*', "0")),
        "from_an_array": (stated(entries(".at_ (.reg 0) 16", ".array ⟨0⟩", ".each ⟨0, 8⟩"), header=ranked), from_(r'.*"kind":"array".*"offset":8.*', "1, 2")),
        # Buffers behind the structs of an array, in a statement with a block of the heap: the words for both together are not written yet. The same statement without the buffer is right.
        "beside_structs": (stated(header={"structs": "[apart]"}), r"^accepted: .*, handed \[\(\[x0 \+ 8\], 0\)\]" + taken),
        "beside_buffers": (stated(header={"structs": "[{ apart with buffers := [⟨0, (8, 4), none⟩] }]"}), r"has buffers behind the fields \(`buffers`\), and the statement speaks of blocks of the heap, too\. Both together are not opened yet"),
        "from_nothing": (stated(entries()), r"hands over no block.*Name the block in `handed`"),
        "from_another_header": (stated(entries(data(), header="changed_NAME"), more="def changed_NAME : Header := { header_NAME with kept := 0 }"), r"`handedFrom` in .* must get the header of this statement"),
        "from_nobody_takes": (stated(entries(data()), said={"outside": ".quiet"}), r"hands over blocks, but no assumed function takes a block back"),
        "from_beside_the_form": (stated("fun x m => (0x1000, 8) :: " + entries(data()) + " x m"), form),
        "from_a_place_twice": (stated(entries(data(), ".at_ (.stored (.reg 0) 8) 0")), r"names a place twice"),
        "from_an_array_twice": (stated(entries(".at_ (.reg 2) 0", ".array ⟨0⟩"), header=ranked), r"names a place twice"),
        "from_a_bit_outside": (stated(entries(data(", only := [.clear number 32]"))), fits),
        "from_half_a_number": (stated(entries(data(", only := [.above ⟨.reg 0, 0, 2⟩ 1]"))), fits),
        "from_two_to_four_bytes": (stated(entries(data(", before := { each := some (8, .twoTo number) }"))), fits),
        "from_no_such_struct": (stated(entries(data(", only := [.above ⟨.reg 4, 0, 4⟩ 1]"))), fits),
        "from_no_pointer": (stated(entries(".computed { pointer := .stored (.reg 0) 0, size := {} }")), fits),
        "from_no_such_array": (stated(entries(".array ⟨1⟩"), header=ranked), fits),
        "from_each_of_no_array": (stated(entries(".each ⟨1, 8⟩"), header=ranked), fits),
        "from_each_of_4_bytes": (stated(entries(".each ⟨0, 0⟩"), header=ranked), fits),
        "from_an_ended_array": (stated(entries(".array ⟨0⟩"), header={"structs": "[{ rows with count := .until 0 4 [(0, 0)] }]"}), fits),
        "from_a_node": (stated(entries(".node ⟨0, 8, .reg 0⟩")), r"names a node of list 0 \(counted from 0\) by its field at offset 8\. That does not fit the header: the list must be one of its `lists`"),
        "but_a_buffer": (stated(but("(.stored (.reg 0) 8, .reg 0, 4)")), r"^accepted: .*, handed \[\(\[x0 \+ 8\], 0\)\], unless \[\(\[x0 \+ 8\], \(x0, 4\)\)\]" + taken),
        "but_nothing": (stated(but("")), r"^accepted: .*, handed \[\(\[x0 \+ 8\], 0\)\]" + taken),
        "but_behind_the_struct": (stated(but("(.stored (.reg 0) 8, .reg 0, 16)")), bad_but),
        "but_another_pointer": (stated(but("(.reg 0, .reg 0, 4)")), bad_but),
        "but_no_such_struct": (stated(but("(.stored (.reg 0) 8, .reg 2, 4)")), bad_but),
        "but_another_header": (stated(but("", "changed_NAME"), more="def changed_NAME : Header := { header_NAME with kept := 0 }"), r"`handedUnless` in .* must get the header of this statement"),
        "but_no_place": (stated("handedUnless header_NAME [] []"), r"hands over no block.*Name the block in `handed`"),
        "no_block": (stated("fun _ _ => []"), r"takes back the block in x0, but \S+ hands over no block.*Name the block in `handed`"),
        "empty_list": (stated(at("")), r"hands over no block.*Name the block in `handed`"),
        "a_number": (stated("fun _ _ => [(0x1000, 8)]"), form),
        "own_function": (stated("fun x _ => [(x.x 0, 8)]"), form),
        "beside_the_form": (stated("fun x m => (0x1000, 8) :: handedAt header_NAME [(.stored (.reg 0) 8, 0)] x m"), form),
        "another_header": (stated("handedAt changed_NAME [(.stored (.reg 0) 8, 0)]", more="def changed_NAME : Header := { header_NAME with kept := 0 }"), r"must get the header of this statement"),
        "a_field_of_4_bytes": (stated(at("(.stored (.reg 0) 0, 0)")), place),
        "no_field_there": (stated(at("(.stored (.reg 0) 16, 0)")), place),
        "no_such_block": (stated(at("(.stored (.reg 2) 8, 0)")), place),
        "a_field_not_read": (stated(box="{ box with use := .fill }"), place),
        "below_the_stack": (stated(at("(.belowSP 8, 0)")), place),
        "no_argument": (stated(at("(.reg 8, 0)")), place),
        "twice": (stated(at("(.reg 0, 0), (.reg 0, 16)")), place),
        "nobody_takes": (stated(said={"outside": ".quiet"}), r"hands over blocks, but no assumed function takes a block back"),
        "gives_blocks": (stated(said={"outside": ".system (.gives (.reg 0))"}), r"functions that hand out new blocks of memory are not opened yet"),
        "moves_blocks": (stated(said={"outside": ".system (.moves 0 (.reg 1))"}), r"functions that hand out new blocks of memory are not opened yet"),
        "two_take": (stated(other={"entry": ".behind (.reg 2)", "jumps": "[]"}), r"both take blocks back.*Only one such function is supported"),
        "argument_not_told": (stated(told={"inputs": "[]"}), r"doesn't name x0 with all 64 bits"),
        "argument_half_told": (stated(told={"inputs": "[⟨0, 0, 32, []⟩]"}), r"doesn't name x0 with all 64 bits"),
        "another_argument": (stated(said={"outside": ".system (.takes 1)"}), r"takes back the block in x1, but its description .* doesn't name x1"),
        "library_stays": (stated(told={"library": "false"}), r"must say `library := true`"),
    }


def free_cases(stub, call, ways):
    """The same for `free` by name, with the contract of the library. `stub`, `call`: where `free` stands and where it is called. `ways`: the calls and jumps through a register."""
    def stated(handed="handedAt header_NAME [(.stored (.reg 0) 8, 0)]", free={}, release={}, says={}, models="((), (fun _ _ _ => True), ())", more=""):
        entry = {"entry": f".at_ {stub:#x}", "room": "512", "calls": f"[{call:#x}]", "outside": ".system (.takes 0)", "says": ".library .free"}
        other = {"entry": ".behind (.reg 1)", "room": "64", **{k: "[" + ", ".join(map(hex, ways[k])) + "]" for k in ("calls", "jumps")}, "outside": ".quiet", "says": ".described says_NAME"}
        what = {"library": "true", "inputs": "[⟨0, 0, 64, []⟩]", "answer": ".void", "allowed": "fun _ _ => True"}
        head = {"code": "OpenDoor.give.code", "reaches": "fun _ => []", "blocks": "[box]", "free18": "true", "kept": "18", "answer": ".void", "assumed": "[free_NAME, release_NAME]"}
        return (f"def says_NAME : Described := {record(what | says)}\n{more}def free_NAME : Assumption := {record(entry | free)}\ndef release_NAME : Assumption := {record(other | release)}\ndef header_NAME : Header := {record(head)}\n"
                f"def NAME : Prop := CertifiedJoint header_NAME (Choice := Unit) .anywhere .back (fun _ => {models}) [] [] (fun _ _ => True) (fun _ _ => 600) 600 none (fun _ _ _ _ => True) ({handed})\n")

    must = r"`outside` of free in .* must be `\.system \(\.takes 0\)`: the contract of free takes back the block in x0"
    return {
        "right": (stated(), r"^accepted: .*, system calls \[free\].*, handed \[\(\[x0 \+ 8\], 0\)\], taken by \(some \(free, 0\)\)$"),
        "computed": (stated(free={"outside": "(if 1 = 1 then .system (.takes (1 - 1)) else .quiet)"}), r"^accepted: .*, taken by \(some \(free, 0\)\)$"),
        "quiet": (stated(free={"outside": ".quiet"}), must),
        "no_blocks": (stated(free={"outside": ".system .none"}), must),
        "another_argument": (stated(free={"outside": ".system (.takes 1)"}), must),
        "gives": (stated(free={"outside": ".system (.gives (.reg 0))"}), r"functions that hand out new blocks of memory are not opened yet"),
        "two_take": (stated(release={"outside": ".system (.takes 0)"}), r"both take blocks back.*Only one such function is supported"),
        "nothing_handed": (stated("fun _ _ => []"), r"free takes back the block in x0, but \S+ hands over no block"),
        "own_description": (stated(free={"says": ".described says_NAME"}, models="((fun _ _ _ => True), (fun _ _ _ => True), ())"), r"gives free a description of the author's own"),
        "another_contract": (stated(free={"says": ".library .strlen", "outside": ".quiet"}), r"another contract than that of free"),
        "behind_a_pointer": (stated(release={"says": ".library .free", "outside": ".system (.takes 0)"}, models="((), (), ())"), r"gives the function whose address stands in x1 a contract of the library"),
        "own_allocator": (stated(release={"says": ".library (.allocator (.gives (.reg 0) (.every 16)) false)", "outside": ".system (.gives (.reg 0) (.every 16))"}, models="((), (), ())"), r"the function whose address stands in x1 is an allocator of the program's own, and free belongs to the C library"),
        "call_left_out": (stated(free={"calls": "[]"}), r"gives free the calls \[\]"),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("--elf", "--dir"):
        parser.add_argument(name, required=True, type=pathlib.Path)
    parser.add_argument("--free", type=pathlib.Path)
    parser.add_argument("--lean", required=True)
    opts = parser.parse_args()
    folder, data, own = opts.dir.resolve(), (opts.free or opts.elf).read_bytes(), "give" if opts.free else "drop"
    links, outside, functions = {}, {}, []
    if opts.free:
        paths.reached(opts.free, own, [], [], library=["free"], outside=outside)
    codes = {own: shifted.File(data).function(own, [], (), ["free"] if opts.free else (), (), links, True)}
    found = joint.registers(codes)
    if opts.free:
        functions = joint.far(codes, outside, [])
        tried = free_cases(functions[0]["start"], functions[0]["calls"][0], found)
    else:
        tried = cases(found["jumps"][0])
    source = folder / "OpenDoor" / "trials.lean"
    source.write_text(HEAD.replace("OpenDoor.drop", f"OpenDoor.{own}") + "\n".join(body.replace("NAME", name) for name, (body, _) in tried.items()) + "\nend OpenDoor.trials\nend\n", encoding="utf-8")
    command = opts.lean.replace("{dir}", str(folder)).split()
    for part in (folder / "OpenDoor" / f"{own}.lean", source):
        status, said = check.run(command, folder, part, "-o", str(part.with_suffix(".olean")))
        if status:
            raise SystemExit(f"NOT TRIED: {part.name} does not compile:\n{said[:4000]}")

    def ask(judge, names):
        with mock.patch.object(check, "JUDGE", judge):
            status, said = tricks_common.ask(command, folder, "--joint-forms", [f"OpenDoor.{own}", "OpenDoor.trials"], f"OpenDoor.{own}.code", "",
                                 joint.facts(None, False, links, functions, True, found), *(f"OpenDoor.trials.{name}" for name in names))
        try:
            return {x["name"].rsplit(".", 1)[1]: " ".join(x["said"].split()) for x in json.loads(said.strip().splitlines()[-1])}
        except (ValueError, TypeError, IndexError):
            raise SystemExit("NOT TRIED: the judging program broke off:\n" + said[-3000:])

    bad, judge = 0, check.JUDGE
    if "handed" not in joint.opened():
        text = judge.read_text(encoding="utf-8")
        if text.count(OPEN) != 1:
            raise SystemExit("NOT TRIED: the list jointOpen in judge.lean begins in another way")
        said = ask(judge, ["right"])["right"]
        right = "functions that hand out or take back blocks of memory are not opened yet" in said
        bad += not right
        print(f"{'ok' if right else 'BAD'} closed: {said[:300]}")
        judge = folder / "judge_open.lean"
        judge.write_text(text.replace(OPEN, OPEN + " `handed,"), encoding="utf-8")
    answers = ask(judge, tried)
    for name, (_, wanted) in tried.items():
        got = answers.get(name, "no answer")
        right = bool(re.search(wanted if wanted.startswith("^") else "^refused: .*" + wanted, got))
        bad += not right
        print(f"{'ok' if right else 'BAD'} {name}: {got[:360] if right else got}")
    print(f"END: {len(tried)} trials, " + ("all as expected" if not bad else f"{bad} BAD"))
    return int(bad > 0)


if __name__ == "__main__":
    sys.exit(main())
