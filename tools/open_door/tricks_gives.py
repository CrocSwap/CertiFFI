# SPDX-License-Identifier: Apache-2.0
"""Trials for new blocks from malloc and calloc (`.gives` in the joint claim): right statements, and others that differ from one in ONE point and must be refused, each for its own reason. None is proved.
The theorem `Example.gives_malloc` is tried in whole runs of `check`, for it needs a certificate.

    python3 -B -m tools.open_door.tricks_gives --elf FILE --dir DIR --lean "COMMAND {dir}"

FILE is the own example, built from C with fixed addresses: `copy_text(s)` calls strlen, malloc and memcpy. DIR holds the file that `listing` has written for it.
calloc and free are tried with the same file: the judge is told another name for the function at the address of malloc or strlen."""
import argparse
import json
import pathlib
import re
import sys

from . import check, joint, paths, tricks_common
from .tricks_joint import record

HEAD = """import CertiFFI.Card.Entry.CallSafety.JointHanded
import OpenDoor.copy_text
noncomputable section
namespace OpenDoor.trials
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std
set_option autoImplicit false
"""


def cases(functions):
    """{names of the three functions for the judge: {trial: (its definitions, a pattern for the answer)}}. `functions`: what joint.far has read."""
    at = {x["name"]: x for x in functions}
    size, new, copy = at["strlen"], at["malloc"], at["memcpy"]

    def stated(first={}, second={}, third={}, header={}, handed="", contracts=("strlen", "malloc", "memcpy"), models="((), (), (), ())"):
        text = []
        for name, x, says, changed in zip("abc", (size, new, copy), contracts, (first, second, third)):
            entry = {"entry": f".at_ {x['start']:#x}", "room": "512", "calls": "[" + ", ".join(map(hex, x["calls"])) + "]", "says": f".library .{says}"}
            entry |= {"malloc": {"outside": ".system (.gives (.reg 0))"}, "calloc": {"outside": ".system (.gives (.times 0 1))"}, "free": {"outside": ".system (.takes 0)"}}.get(says, {})
            text += [f"def {name}_NAME : Assumption := {record(entry | changed)}"]
        head = {"code": "fun _ => OpenDoor.copy_text.code", "arrays": "[⟨1, .reg 0, .upTo [(0, 0)] none, .read⟩]", "free18": "true", "kept": "18", "answer": ".bits 0 0 64", "assumed": "[a_NAME, b_NAME, c_NAME]"} | header
        return "\n".join(text) + (f"\ndef header_NAME : Header := {record(head)}\n"
                                  f"def NAME : Prop := CertifiedJoint header_NAME (Choice := Unit) .fixed .back (fun _ => {models}) [] [] (fun _ _ => True) (fun _ _ => 560) 560 none (fun _ _ _ _ => True){handed}\n")

    outside = lambda how: {"outside": how}
    malloc, calloc = (rf"`outside` of {n} in .* must be `\.system \(\.gives {re.escape(how)}\)`" for n, how in (("malloc", "(.reg 0)"), ("calloc", "(.times 0 1)")))
    closed = r"functions that hand out new blocks of memory are not opened yet, but for malloc and calloc given with --library"
    new_from = lambda n: rf"^accepted: .*, new blocks from \[\({n}, 1\)\]$"
    described = "{ inputs := [⟨0, 0, 64, []⟩], answer := .void, allowed := fun _ _ => True, library := true }"
    any_ = "((fun _ _ _ => True), (), (), ())"
    with_calloc = dict(contracts=("strlen", "calloc", "memcpy"))
    with_free = dict(contracts=("free", "malloc", "memcpy"))
    return {
        ("strlen", "malloc", "memcpy"): {
            "right": (stated(), new_from("malloc")),
            "quiet": (stated(second=outside(".quiet")), malloc), "no_blocks": (stated(second=outside(".system .none")), malloc), "takes": (stated(second=outside(".system (.takes 0)")), malloc),
            "moves": (stated(second=outside(".system (.moves 0 (.reg 1))")), closed),
            "strlen_gives": (stated(first=outside(".system (.gives (.reg 0))")), closed),
            "aligned": (stated(second=outside(".system (.gives (.reg 0) (.every 16))")), malloc),
            "own_allocator": (stated(first={"says": ".library (.allocator (.gives (.reg 0) (.every 16)) false)", "outside": ".system (.gives (.reg 0) (.every 16))"}), r"`\.library \(\.allocator \.\.\.\)` for strlen is not opened yet"),
            "as_calloc": (stated(contracts=("strlen", "calloc", "memcpy")), r"another contract than that of malloc"),
            "as_free": (stated(contracts=("strlen", "free", "memcpy")), r"another contract than that of malloc"),
            "own_description": (stated(second={"says": f".described {described}"}, models="((), (fun _ _ _ => True), (), ())"), r"gives malloc a description of the author's own, but it is given with --library"),
            "keeps": (stated(second={"keeps": "[9]"}), r"says that malloc keeps more registers"),
            "another_call": (stated(second={"calls": f"[{new['calls'][0] + 4:#x}]"}), r"gives malloc the calls"),
            "listed": (stated(header={"listed": "[1]"}), r"malloc hands out new blocks, and .*`listed`.* names calls"),
            "handed_without_a_taker": (stated(handed=" (handed := handedAt header_NAME [(.reg 0, 0)])"), r"hands over blocks, but no assumed function takes a block back"),
        },
        ("strlen", "calloc", "memcpy"): {
            "calloc": (stated(**with_calloc), new_from("calloc")),
            "calloc_quiet": (stated(second=outside(".quiet"), **with_calloc), calloc), "calloc_none": (stated(second=outside(".system .none"), **with_calloc), calloc),
        },
        ("free", "malloc", "memcpy"): {
            "with_free": (stated(**with_free), new_from("malloc")),
            "with_free_handed": (stated(handed=" (handed := handedAt header_NAME [(.reg 0, 0)])", **with_free), r"^accepted: .*, handed \[\(x0, 0\)\], taken by \(some \(free, 0\)\), new blocks from \[\(malloc, 1\)\]$"),
            "with_free_a_number": (stated(handed=" (handed := fun _ _ => [(0x1000, 8)])", **with_free), r"This check can't say in words which blocks another function names"),
        },
        ("", "malloc", "memcpy"): {
            "with_a_description": (stated(first={"says": f".described {described}", "outside": ".system .none"}, models=any_), new_from("malloc")),
            "another_taker": (stated(first={"says": f".described {described}", "outside": ".system (.takes 0)"}, models=any_), r"malloc hands out blocks and strlen takes some back\. Nobody has said that both belong to the same allocator"),
            "described_gives": (stated(first={"says": f".described {described}", "outside": ".system (.gives (.reg 0))"}, models=any_), closed),
            "told": (stated(first={"says": f".described {described}", "outside": ".system (.told [.reg 0] 16)"}, models=any_), r"`outside` of strlen in .*: `\.told` is not opened yet"),
            "dealing": (stated(first={"says": f".dealing {described} [.reg 0]", "outside": ".system (.told [.reg 0] 16)"}, models="((fun _ _ _ _ => True), (), (), ())"), r"`\.dealing` for strlen is not opened yet"),
            "one_heap": (stated(first={"says": f".described {described[:-2]}, oneHeap := true }}", "outside": ".system .none"}, models=any_), r"`oneHeap` in the description of strlen in .* is not opened yet"),
        },
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("--elf", "--dir"):
        parser.add_argument(name, required=True, type=pathlib.Path)
    parser.add_argument("--lean", required=True)
    opts = parser.parse_args()
    folder, outside = opts.dir.resolve(), {}
    paths.reached(opts.elf, "copy_text", [], [], library=["strlen", "malloc", "memcpy"], outside=outside)
    codes = {"copy_text": check.function(opts.elf.read_bytes(), "copy_text")}
    functions = joint.far(codes, outside)
    groups = cases(functions)
    tried = {name: x for group in groups.values() for name, x in group.items()}
    source = folder / "OpenDoor" / "trials.lean"
    source.write_text(HEAD + "\n".join(body.replace("NAME", "try_" + name) for name, (body, _) in tried.items()) + "\nend OpenDoor.trials\nend\n", encoding="utf-8")
    command = opts.lean.replace("{dir}", str(folder)).split()
    for part in (folder / "OpenDoor" / "copy_text.lean", source):
        status, said = check.run(command, folder, part, "-o", str(part.with_suffix(".olean")))
        if status:
            raise SystemExit(f"NOT TRIED: {part.name} does not compile:\n{said[:4000]}")
    answers = {}
    for contracts, group in groups.items():
        told = [x | {"contract": c, "name": c or x["name"]} for x, c in zip(sorted(functions, key=lambda x: ("strlen", "malloc", "memcpy").index(x["name"])), contracts)]
        status, said = tricks_common.ask(command, folder, "--joint-forms", ["OpenDoor.copy_text", "OpenDoor.trials"], "OpenDoor.copy_text.code", "",
                                 joint.facts(None, False, {}, told, False, joint.registers(codes), codes=codes), *(f"OpenDoor.trials.try_{name}" for name in group))
        try:
            answers |= {x["name"].rsplit(".", 1)[1].removeprefix("try_"): " ".join(x["said"].split()) for x in json.loads(said.strip().splitlines()[-1])}
        except (ValueError, TypeError, IndexError):
            raise SystemExit("NOT TRIED: the judging program broke off:\n" + said[-3000:])
    bad = 0
    for name, (_, wanted) in tried.items():
        got = answers.get(name, "no answer")
        right = bool(re.search(wanted if wanted.startswith("^") else "^refused: .*" + wanted, got))
        bad += not right
        print(f"{'ok' if right else 'BAD'} {name}: {got[:420]}")
    print(f"END: {len(tried)} trials, " + ("all as expected" if not bad else f"{bad} BAD"))
    return int(bad > 0)


if __name__ == "__main__":
    sys.exit(main())
