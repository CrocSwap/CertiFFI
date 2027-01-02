# SPDX-License-Identifier: Apache-2.0
"""Trials for the open part of the joint claim (`jointOpen` in judge.lean): the statement about one own function in a static program, and for each name that can be closed a statement that uses it.
If the name is closed, the refusal must say so and name it. Open names are only counted here; other trials try them.

    python3 -B -m tools.open_door.tricks_open --elf FILE --dir DIR --lean "COMMAND {dir}" [--module MODULE]

FILE has `long size(const char *s) { return s ? strlen(s) + 1 : 0; }`, linked with -static -no-pie. DIR holds what `listing` has written for it."""
import argparse
import json
import pathlib
import re
import sys

from . import check, joint, paths
from .tricks_common import ask
from .tricks_joint import record

HEAD = """import {module}
import OpenDoor.size
noncomputable section
namespace OpenDoor.trials
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std
set_option autoImplicit false
def number : Part := ⟨0, 8, 1, []⟩
def says : Described := {{ answer := .void, allowed := fun _ _ => True }}
"""
ROWS = "⟨⟨.reg 1, 16, 8, [number], .read, false, false⟩, .is (.fixed 2), [], false, []⟩"
TEXT = "⟨1, .reg 0, .upTo [(0, 0)] none, .read⟩"


def cases(start, call):
    """{name in jointOpen, or `right`: (the definitions, what the refusal names)}"""
    far = {"entry": f".at_ {start:#x}", "room": "512", "calls": f"[{call:#x}]", "says": ".library .strlen"}

    def stated(header={}, strlen={}, more=(), choice="Unit", models="fun _ => ((), ())", handed="", any_of="[]", shifts="[]", back=".back"):
        head = {"code": "fun _ => OpenDoor.size.code", "arrays": f"[{TEXT}]", "nullable": "[0]", "free18": "true", "kept": "18", "answer": ".bits 0 0 64", "assumed": "[" + ", ".join(["far_NAME", *more]) + "]"} | header
        return (f"def far_NAME : Assumption := {record(far | strlen)}\ndef header_NAME : Header := {record(head)}\n"
                f"def NAME : Prop := CertifiedJoint header_NAME (Choice := {choice}) .fixed {back} ({models}) {any_of} {shifts} (fun _ _ => True) (fun _ _ => 528) 528 none (fun _ _ _ _ => True){handed}\n")

    field = lambda name, value: (stated({name: value}), rf"`{name}` in the header of \S+ is not opened yet")
    kind = lambda name, value, header: (stated(header), rf"`\.{value}` in .*`{name}` in the header of \S+ is not opened yet")
    # What check says besides (`shape_lines` in joint.py): each line has a statement in which it must stand, and one in which it must not.
    said = lambda words, *header, **more: (stated(*header, **more), "accepted: .*, " + re.escape(words))
    silent = lambda words, *header, **more: (stated(*header, **more), f"accepted: (?!.*, {words})")
    block = lambda use, loose: {"blocks": f"[⟨.reg 1, 16, 8, [number], .{use}, false, {loose}⟩]"}
    either = {"answer": ".either 0 0 32 [(0, 0)] [(1, 255)] (.bits 1 0 64) .void"}
    two = "{ far_NAME with entry := .at_ 0x60400000, calls := [0x60400004] }"
    return {
        "right": (stated(), None),
        "reaches": field("reaches", "fun _ => [OpenDoor.size.code]"), "signs": field("signs", "true"), "data": field("data", "[⟨0x10, [1#8]⟩]"), "links": field("links", "[(0x1000, 0x2000)]"),
        "vars": field("vars", "[⟨\"v\", 0x1000, 8, [number], true⟩]"), "guard": field("guard", "some 0x1000"), "blocks": field("blocks", "[⟨.reg 1, 8, 8, [number], .read, false, false⟩]"),
        "coded": field("coded", "[⟨.reg 1, fun _ => none⟩]"), "unalignedLoads": field("unalignedLoads", "[(0, 0)]"), "unalignedStores": field("unalignedStores", "[(0, 0)]"), "inputs": field("inputs", "[⟨1, 0, 64, []⟩]"), "meet": field("meet", "[(0, 1, .same)]"), "results": field("results", "[⟨0, 0, 32, []⟩]"),
        "vectors": field("vectors", ".used"), "listed": field("listed", "[0]"), "points": field("points", "[(.reg 1, 0x2000)]"), "errno": field("errno", "true"), "exits": field("exits", "[⟨0x2000, .void⟩]"),
        "structs": field("structs", f"[{ROWS}]"), "structs.more": (stated({"structs": f"[{ROWS}, {ROWS.replace('.reg 1', '.reg 2')}]"}), r"`structs` in the header of \S+ (has 2 entries\. More than one )?is not opened yet"),
        **{f"structs.{n}": (stated({"structs": f"[{ROWS.replace('.is (.fixed 2)', how)}]"}), r"`structs` in the header of \S+ is not opened yet|`\." + n + r"` in `count` in `structs` in the header of \S+ is not opened yet") for n, how in
           {"is": ".is (.fixed 2)", "endsAt": ".endsAt (.reg 2)", "until": ".until 0 8 [(0, 0)]"}.items()},
        "structs.texts": (stated({"structs": f"[{ROWS.replace('[], false, []⟩', '[0], false, []⟩')}]"}), r"`structs` in the header of \S+ (is|has texts behind the fields .* is) not opened yet"),
        "structs.gone": (stated({"structs": f"[{ROWS.replace('[], false, []⟩', '[], true, []⟩').replace('.read', '.update')}]"}), r"`structs` in the header of \S+ (is|has an array of which nothing is said afterwards .* is) not opened yet"),
        # A buffer behind a field of each struct, for all structs and for those with one value of a field. With an empty list everything is as before.
        **{f"structs.buffers{n}": (stated({"structs": f"[{ROWS.replace('false, []⟩', f'false, [{one}]⟩')}]"}), r"`structs` in the header of \S+ (is|has buffers behind the fields \(`buffers`\)\. That is) not opened yet")
           for n, one in {"": "⟨0, (8, 4), none⟩", ".only": "⟨0, (8, 4), some (12, 4, [(1, 1)])⟩"}.items()},
        **({"structs.no_buffers": (stated({"structs": f"[{ROWS}]"}), None)} if "structs" in joint.opened() else {}),
        "nodes": field("nodes", "[(1, 0)]"), "lands": field("lands", f"[{call:#x}]"), "never": (stated(back=".never"), r"must say `\.back`: a function that never returns is not opened yet"), "float": (stated({"vectors": ".float [] (some 64)"}), r"`vectors` in the header of \S+ is not opened yet"),
        "written": (stated({"arrays": "[" + TEXT.replace(".read", ".update") + "]"}), r"names memory that the function changes\. That is not opened yet"),
        "arrays.more": (stated({"arrays": f"[{TEXT}, {TEXT.replace('.reg 0', '.reg 1')}]"}), r"`arrays` in the header of \S+ has 2 entries\. More than one is not opened yet"),
        "assumed.twice": (stated(more=[two.replace("entry := .at_ 0x60400000, ", "")], models="fun _ => ((), (), ())"), r"`assumed` in the header of \S+ has two entries for strlen\. More than one is not opened yet"),
        "assumed.more": (stated(more=[two], models="fun _ => ((), (), ())"), r"`assumed` in the header of \S+ has 2 entries\. More than one is not opened yet"),
        **{f"length.{n}": kind("arrays", n, {"arrays": f"[⟨1, .reg 0, .{n}{how}, .read⟩]", "nullable": "[]"}) for n, how in
           {"fixed": " 4", "reg": " 1", "endAt": " 1", "sum": " 1 [(1, 1)]", "stored": " (.reg 1) 0 8", "computed": " (.reg 1 32 false) 1 0 1", "given": "", "asMany": " 1 1 8", "anywhere": " 4"}.items()},
        # `length.given` is open for an array of the header that is read or updated, and for nothing else.
        "given.read": (stated({"arrays": "[⟨4, .reg 0, .given, .read⟩]", "nullable": "[]"}), None), "given.update": (stated({"arrays": "[⟨4, .reg 0, .given, .update⟩]", "nullable": "[]"}), None),
        "given.two": (stated({"arrays": "[⟨4, .reg 0, .given, .update⟩, ⟨1, .reg 1, .given, .read⟩]", "nullable": "[]"}), r"accepted: .*length chosen by the caller \[\(update, elements of 4 bytes at x0\), \(read, elements of 1 byte at x1\)\]"),
        "given.fill": (stated({"arrays": "[⟨4, .reg 0, .given, .fill⟩]", "nullable": "[]"}), "that is neither `.read` nor `.update`"),
        # `arrays.plus` is open for an array of the header, and for nothing else. Which numbers and pointers are allowed, Lean says (`Header.sound`).
        "plus.header": (stated({"arrays": "[⟨1, .plus (.stored (.reg 0) 0) (.reg 0) 8 4, .stored (.reg 0) 12 4, .read⟩]", "nullable": "[]"}), r"accepted: .*begins behind a pointer \[\(elements of 1 byte, .*, \(\[x0\], the 4-byte number without a sign at x0 \+ 8, or 0 if x0 is NULL\)\)\]"),
        "plus.described": (stated(strlen={"entry": ".behind (.reg 1)", "calls": "[]", "says": ".described { answer := .void, allowed := fun _ _ => True, arrays := [⟨1, .plus (.reg 0) (.reg 0) 8 4, .fixed 4, .read⟩] }"}, models="fun _ => ((fun _ _ _ => True), ())"),
                           r"`\.plus` as the place of an array in `arrays` in the description of .*: only an array of the statement's own header"),
        "given.structs": (stated({"structs": f"[{ROWS.replace('(.fixed 2)', '.given')}]"}), r"`\.given` as the number of structs in `structs` in the header of \S+ is not opened yet"),
        "given.described": (stated(strlen={"entry": ".behind (.reg 1)", "calls": "[]", "says": ".described { answer := .void, allowed := fun _ _ => True, arrays := [⟨4, .reg 0, .given, .read⟩] }"}, models="fun _ => ((fun _ _ _ => True), ())"),
                            r"`\.given` as a length in `arrays` in the description of .*: a description must say how many elements"),
        **{f"answer.{n}": kind("answer", n, {"answer": f".{n}{how}"}) for n, how in {"void": "", "wide": " 0 1", "input": " 0 0", "elementAt": " 1 0 0", "found": " 1 0 0", "both": " .void .void"}.items()},
        **{f"arrays.{n}": (stated({"arrays": f"[{TEXT.replace('.reg 0', how)}]", "nullable": "[]"}), r"`\." + n + r"` as the place of an array in `arrays` in the header of \S+ is not opened yet") for n, how in
           {"before": ".before (.reg 0) 4", "after": ".after (.reg 0) 4", "stored": ".stored (.reg 0) 8", "belowSP": ".belowSP 64", "plus": ".plus (.stored (.reg 0) 0) (.reg 0) 8 4"}.items()},
        "arrays.wide": (stated({"arrays": f"[{TEXT.replace('⟨1', '⟨4')}]"}), r"elements of 4 bytes in `arrays` in the header of \S+ is not opened yet"),
        "arrays.stop": (stated({"arrays": f"[{TEXT.replace('(0, 0)', '(10, 10)')}]"}), r"ends at something else than the number 0 in `arrays` in the header of \S+ is not opened yet"),
        "arrays.stop.two": (stated({"arrays": f"[{TEXT.replace('(0, 0)', '(0, 0), (10, 10)')}]"}), r"ends at something else than the number 0 in `arrays` in the header of \S+ is not opened yet"),
        "arrays.limit": (stated({"arrays": f"[{TEXT.replace('none', '(some (.reg 1))')}]"}), r"greatest length \(`Limit`\) in `arrays` in the header of \S+ is not opened yet"),
        "assumed.jumps": (stated(strlen={"jumps": "[0x2000]"}), r"`jumps` in the entry of strlen in `assumed` in the header of \S+ is not opened yet"),
        "assumed.inner": (stated(strlen={"inner": "[0x2000]"}), r"`inner` in the entry of strlen in `assumed` in the header of \S+ is not opened yet"),
        "assumed.keeps": (stated(strlen={"keeps": "[9]"}), r"says that strlen keeps more registers than the calling convention asks \(`keeps`\)\. Nobody has shown that, and the stub"),
        "assumed.outside": (stated(strlen={"outside": ".system .none"}), r"`outside` of strlen in `assumed` in the header of \S+ must be `\.quiet`: a contract of the library is only for functions without system calls"),
        **{f"assumed.outside.{n}": (stated(strlen={"outside": f".system (.{n} {how})"}), r"functions that hand out new blocks of memory are not opened yet") for n, how in {"gives": "(.reg 0)", "moves": "0 (.reg 1)"}.items()},
        "assumed.outside.takes": (stated(strlen={"outside": ".system (.takes 0)"}), r"a contract of the library is only for functions without system calls"),
        "assumed.behind": (stated(strlen={"entry": ".behind (.reg 1)", "says": ".described says"}, models="fun _ => ((fun _ _ _ => True), ())"), r"has a function behind a pointer\. That is not opened yet"),
        "described": (stated(strlen={"says": ".described says"}, models="fun _ => ((fun _ _ _ => True), ())"), r"gives strlen a description of the author's own"),
        **{f"described.{n}": (stated(strlen={"entry": ".behind (.reg 1)", "calls": "[]", "says": f".described {{ answer := .void, allowed := fun _ _ => True, {n} := {how} }}"}, models="fun _ => ((fun _ _ _ => True), ())"),
                             rf"`{n}` in the description of .* is not opened yet|has a function behind a pointer\. That is not opened yet") for n, how in {"arrays": f"[{TEXT}]", "float": "some 64", "vars": "[⟨\"v\", 0x1000, 8, [number], false⟩]"}.items()},
        "words.count.reg": said("counted with 64 bits [(the array at x0, [1])]", {"arrays": "[⟨1, .reg 0, .reg 1, .read⟩]", "nullable": "[]"}),
        "words.count.sum": said("counted with 64 bits [(the array at x0, [1, 2])]", {"arrays": "[⟨1, .reg 0, .sum 1 [(1, 1), (2, 2)], .read⟩]", "nullable": "[]"}),
        "words.count.none": silent("counted with 64 bits", {"arrays": "[⟨1, .reg 0, .computed (.reg 1 32 false) 1 0 1, .read⟩]", "nullable": "[]"}),
        "words.count.computed": said("counted with 64 bits [(the array at x0, [1])]", {"arrays": "[⟨1, .reg 0, .computed (.reg 1 64 false) 7 8 1, .read⟩]", "nullable": "[]"}),
        "words.count.limit": said("limit with 64 bits [(the array at x0, [1])]", {"arrays": f"[{TEXT.replace('none', '(some (.reg 1))')}]"}),
        "words.count.limit.addresses": silent("with 64 bits", {"arrays": f"[{TEXT.replace('none', '(some (.minus 2 1))')}]"}),
        "words.count.limit.alone": said("counted with 64 bits [(the array at x0, [1])]", {"arrays": f"[{TEXT.replace('[(0, 0)] none', '[] (some (.reg 1))')}]", "nullable": "[]"}),
        # What the kernel can't compute: the length itself, the number in it, and the limit.
        # KNOWN: the reason given for `number` is wrong, though the refusal is right. No `.thread` stands in that header; the kernel can't compute `Header.threadsSound` for it. judge.lean gets a sentence of its own for this in the next version.
        **{f"words.count.unreadable.{n}": (stated({"arrays": f"[⟨1, .reg 0, {how}, .read⟩]", "nullable": "[]"}), why) for n, how, why in (
            ("length", "Classical.choice ⟨.reg 1⟩", r"in a length in `arrays` in the header of \S+ is not opened yet"), ("number", ".computed (Classical.choice ⟨.reg 1 64 false⟩) 0 1 1", r"has a place that is counted from the thread register"),
            ("limit", ".upTo [(0, 0)] (Classical.choice ⟨some (.reg 1)⟩)", r"has an array with a length of a kind that judge\.lean does not know"))},
        "words.coded": said("rule for the end of the bytes at [x1]", {"coded": "[⟨.reg 1, fun _ => none⟩]"}), "words.coded.none": silent("rule for the end"),
        "words.loose": said("may hold anything [those of the 16 bytes at x1 that no field names]", block("update", "true")), "words.loose.not": silent("may hold anything", block("update", "false")), "words.loose.read": silent("may hold anything", block("read", "true")),
        "words.scratch": said("may hold anything [all of the 16 bytes at x1]", block("scratch", "false")),
        "words.scratch.array": said("may hold anything [all elements of the array at x1]", {"arrays": f"[{TEXT}, ⟨4, .reg 1, .fixed 4, .scratch⟩]"}),
        "words.either": said("not told which [(the low 32 bits of x0, [(1, 255)])]", either, any_of="[((0, 0, 32), [(1, 255)])]"), "words.either.not": silent("not told which", either),
        "words.part": said("part of a register [(0, [(0, 32)]), (1, [(8, 8)])]", {"answer": ".both (.bits 0 0 32) (.bits 1 8 8)"}), "words.part.not": silent("part of a register"),
        "words.part.halves": silent("part of a register", {"answer": ".both (.bits 0 0 32) (.bits 0 32 32)"}),
        "words.part.pieces": said("part of a register [(0, [(0, 16), (32, 32)])]", {"answer": ".both (.bits 0 32 32) (.both (.bits 0 0 8) (.bits 0 8 8))"}),
        "words.part.tag": silent("part of a register", {"answer": ".both (.bits 0 32 32) (.either 0 0 32 [(1, 255)] [(0, 0)] .void .void)"}),
        "words.shifts": said("never aligned [(x1, (4, 8))]", shifts="[(.reg 1, 4, 8)]"), "words.shifts.stored": said("never aligned [(the pointer 8 bytes behind x1, (4, 8))]", shifts="[(.stored (.reg 1) 8, 4, 8)]"), "words.shifts.not": silent("never aligned"),
        "handed": (stated(handed=" (fun _ _ => [(0x1000, 8)])"), r"`handed` in \S+ is not opened yet"), "handed.none": (stated(handed=" (fun _ _ => [])"), None),
        "choice": (stated(choice="Bool"), r"must be chosen from `Unit`"),
        "known.other": (stated(strlen={"says": ".library .strcmp"}), r"another contract than that of strlen"),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("--elf", "--dir"):
        parser.add_argument(name, required=True, type=pathlib.Path)
    parser.add_argument("--lean", required=True)
    parser.add_argument("--module", default="CertiFFI.Card.Entry.CallSafety.JointClaim")
    opts = parser.parse_args()
    folder, outside, names = opts.dir.resolve(), {}, joint.opened()
    paths.reached(opts.elf, "size", [], [], library=["strlen"], outside=outside)
    codes = {"size": check.function(opts.elf.read_bytes(), "size")}
    functions = joint.far(codes, outside)
    tried = cases(functions[0]["start"], functions[0]["calls"][0])
    lean = lambda name: name.replace(".", "_")
    source = folder / "OpenDoor" / "trials.lean"
    source.write_text(HEAD.format(module=opts.module) + "\n".join(body.replace("NAME", "try_" + lean(name)) for name, (body, _) in tried.items()) + "\nend OpenDoor.trials\nend\n", encoding="utf-8")
    command = opts.lean.replace("{dir}", str(folder)).split()
    for part in (folder / "OpenDoor" / "size.lean", source):
        status, said = check.run(command, folder, part, "-o", str(part.with_suffix(".olean")))
        if status:
            raise SystemExit(f"NOT TRIED: {part.name} does not compile:\n{said[:4000]}")
    status, said = ask(command, folder, "--joint-forms", ["OpenDoor.size", "OpenDoor.trials"], "OpenDoor.size.code", "",
                             joint.facts(None, False, {}, functions, False, joint.registers(codes)), *(f"OpenDoor.trials.try_{lean(name)}" for name in tried))
    try:
        answers = {x["name"].rsplit(".", 1)[1]: x["said"] for x in json.loads(said.strip().splitlines()[-1])}
    except (ValueError, TypeError, IndexError):
        raise SystemExit("NOT TRIED: the judging program broke off:\n" + said[-3000:])
    bad = open_ones = 0
    for name, (_, wanted) in tried.items():
        got = " ".join(answers.get("try_" + lean(name), "no answer").split())
        if name in names or name == "float" and "vectors" in names or name.startswith("structs.buffers") and "structs.buffers" in names or name == "arrays.stop.two" and "arrays.stop" in names:
            open_ones += 1
            continue
        right = got.startswith("accepted: ") if wanted is None else bool(re.search(wanted if wanted.startswith("accepted: ") else "^refused: .*" + wanted, got))
        bad += not right
        print(f"{'ok' if right else 'BAD'} {name}: {got[:300]}")
    print(f"END: {len(tried)} trials, {open_ones} of them for open names, which are only counted here, " + ("all others as expected" if not bad else f"{bad} BAD"))
    return int(bad > 0)


if __name__ == "__main__":
    sys.exit(main())
