# SPDX-License-Identifier: Apache-2.0
"""Trials for ONE list linked by pointers (`lists` in the joint claim), and for the node of it that is given back (`handed.node`): right statements, and others that differ from one in ONE point. Some must be refused, each for its own reason. Others are accepted, and then the line on the order must NOT be printed. None is proved.

    python3 -B -m tools.open_door.tricks_lists --elf FILE --dir DIR --lean "COMMAND {dir}"

FILE is the own example, built from CertiFFI/Card/Tests/JointClaim/Forget/forget.c (it calls `free` of the C library at two places). DIR holds the file that `listing` has written for `forget`."""
import argparse
import json
import pathlib
import re
import sys

from . import check, joint, paths, shifted, tricks_common
from .tricks_joint import record

HEAD = """import CertiFFI.Card.Entry.CallSafety.ListOrder
import CertiFFI.Card.Entry.CallSafety.JointClaimOwn
import OpenDoor.forget
noncomputable section
namespace OpenDoor.trials
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std
set_option autoImplicit false
abbrev number (o : Nat) : Part := ⟨o, 8, 1, []⟩
"""
PLACE = ".stored (.reg 0) 0"
NODE = {"place": PLACE, "size": "24", "align": "8", "parts": "[number 0, number 8, number 16]", "use": ".update", "null": "false", "loose": "false"}


def cases(free, calls, begin=0, only=None):
    """{name: (its definitions, a pattern for the answer)}. `free`: the address of `free`. `calls`: the places of the calls. `begin`: the address of `forget`. `only`: give back this one statement, and no others."""
    def stated(node={}, chain={}, header={}, entry={}, blocks="[⟨.reg 0, 16, 8, [number 0, number 8], .update, false, false⟩]", more_lists="", allowed="fun c m => c.x 1 ≠ 0 ∧ ListOrder.holds header_NAME ⟨0, 0, .stored (.reg 0) 8⟩ c m",
               handed="handedFrom header_NAME [.node ⟨0, 16, .reg 1⟩]", more="", choice="()", assumed="[release_NAME]", extra=""):
        chain = {"start": PLACE, "link": "8", "back": "0"} | chain
        if "start" in chain and "place" not in node:
            node = node | {"place": chain["start"]}
        head = {"code": "fun _ => OpenDoor.forget.code", "reaches": "fun _ => []", "blocks": blocks, "lists": f"[⟨{record(chain)}, {record(NODE | node)}⟩{more_lists}]", "free18": "true", "kept": "18", "answer": ".bits 0 0 32", "assumed": assumed} | header
        head = {k: v for k, v in head.items() if v is not None}
        entry = {"entry": f".at_ {free:#x}", "room": "4096", "calls": f"[{', '.join(map(hex, calls))}]", "outside": ".system (.takes 0)", "says": ".library .free"} | entry
        models = f"({choice}, ())" if choice else "()"
        return (f"def release_NAME : Assumption := {record(entry)}\n{extra}\ndef header_NAME : Header := {record(head)}\n{more}\ndef NAME : Prop := CertifiedJoint header_NAME (Choice := Unit) .fixed .back (fun _ => {models}) [] [] "
                f"({allowed}) (fun _ _ => 4112) 4112 none (fun _ _ _ _ => True) ({handed})\n")

    if only:
        return stated(**only)
    order = lambda last=".stored (.reg 0) 8", back=0, which=0, header="header_NAME", at="c m": f"ListOrder.holds {header} ⟨{which}, {back}, {last}⟩ {at}"
    says = lambda orders, written="true": (r'^accepted: .*, lists \[\{"ends":true,"first":\[\[\["x0",0\],0\]\],"links":\[\{"into":0,"offset":8,"source":0,"target":0\}\],"nodes":\[\{"align":8,"fields":\[\[0,\[8,\[1,\[\]\]\]\],\[8,\[8,\[1,\[\]\]\]\],\[16,\[8,\[1,\[\]\]\]\]\],"size":24,"written":' + written + r'\}\],"orders":\[' + orders + r"\]\}\]")
    found = r'\[0,\["x0",8\]\]'
    with_, without = says(found) + ".*" + r'"kind":"node".*, examples for \[0\], taken by \(some \(free, 0\)\)$', says("")
    unordered = lambda text, **more: (stated(allowed=f"fun c m => {text}", **more), without)
    here = r"`lists` in the header of \S+"
    second = "⟨{ start := .stored (.reg 0) 8, link := 8, back := 0 }, { place := .stored (.reg 0) 8, size := 24, align := 8, parts := [number 0, number 8, number 16], use := .update, null := false, loose := false }⟩"
    return {
        # Beside a list: an array may stand there, and `points` if the function may change the nodes. The others have not been tried, and `check` refuses them.
        "beside_an_array": (stated(header={"arrays": "[⟨1, .reg 3, .reg 2, .read⟩]"}), r"^accepted: .*, lists \["),
        "beside_named_loads": (stated(header={"unalignedLoads": "[(0, 0)]"}), r"^accepted: .*, loads at any address \[\(OpenDoor\.forget\.code, 0\)\], .*lists \["),
        "beside_structs": (stated(header={"structs": "[⟨⟨.reg 3, 16, 8, [number 0, number 8], .read, false, false⟩, .is (.reg 2), [], false, []⟩]"}), here + r" names a list, and `structs` is not empty"),
        "beside_buffers": (stated(header={"structs": "[⟨⟨.reg 3, 16, 8, [number 0, number 8], .read, false, false⟩, .is (.reg 2), [], false, [⟨0, (8, 8), none⟩]⟩]"}), here + r" names a list, and `structs` is not empty"),
        "beside_coded": (stated(header={"coded": "[⟨.reg 3, fun xs => some 1⟩]"}), here + r" names a list, and `coded` is not empty"),
        "beside_points": (stated(header={"points": f"[(.reg 3, {begin:#x})]"}), r"^accepted: .*, lists \["),
        "beside_points_only_read": (stated(node={"use": ".read"}, header={"points": f"[(.reg 3, {begin:#x})]"}), here + r" names a list, and `points` is not empty\. This check supports both together only if"),
        "beside_points_and_meet": (stated(header={"points": f"[(.reg 3, {begin:#x})]", "meet": "[(1, 2, .any)]"}), here + r" names a list, and `points` is not empty\. This check supports both together only if"),
        # Accepted, with the line on the order.
        "right": (stated(), with_),
        "the_order_alone": (stated(allowed=f"fun c m => {order()}"), with_),
        "the_order_first": (stated(allowed=f"fun c m => ({order()} ∧ c.x 1 ≠ 0) ∧ c.x 2 = 0"), with_),
        "behind_a_definition": (stated(allowed="mine_NAME", more=f"def mine_NAME (c : (header_NAME).Seen) (m : (header_NAME).Held) : Prop := c.x 1 ≠ 0 ∧ {order()}"), with_),
        "free_left_out": (stated(node={"use": ".read"}, handed="fun _ _ => []", assumed="[]", choice="", header={"exits": None}), r"^refused: .*leaves out free"),        # The code calls it; what is said of the list is looked at in `reads_and_free`.
        "reads_and_free": (stated(node={"use": ".read"}), says(found, "false")),
        "first_in_a_register": (stated(chain={"start": ".reg 0"}, blocks="[⟨.reg 1, 16, 8, [number 0, number 8], .update, false, false⟩]", allowed="fun _ _ => True", handed="handedFrom header_NAME [.node ⟨0, 16, .reg 2⟩]"), r'^accepted: .*"first":\[\[\["x0",null\],0\]\]'),
        # Accepted, and the line on the order must not be there.
        "no_order": unordered("c.x 1 ≠ 0"),
        "order_under_not": unordered(f"c.x 1 ≠ 0 ∧ ¬ {order()}"),
        "order_in_an_or": unordered(f"c.x 1 = 0 ∨ {order()}"),
        "order_only_if": unordered(f"(m.lists.1 ≠ [] → {order()})"),
        "order_under_some": unordered(f"(∃ _ : Nat, {order()})"),
        "order_iff": unordered(f"(c.x 1 ≠ 0 ↔ {order()})"),
        "last_is_first": unordered(order(last=PLACE)),
        "last_elsewhere": unordered(order(last=".reg 9")),
        "last_from_the_file": unordered(order(last=".stored (.stored (.start 8) 0) 8")),
        "back_is_the_link": unordered(order(back=8)),
        "back_at_no_field": unordered(order(back=4)),
        "no_such_list": unordered(order(which=1)),
        "another_header": unordered(order(header="{ header_NAME with kept := 17 }", at="c m")),
        "a_made_up_call": unordered(order(at="{ c with x := fun _ => 0 } m")),
        "a_made_up_memory": unordered(order(at="c empty_NAME"), more="def empty_NAME : (header_NAME).Held := ⟨((#v[0], #v[0], ()), ()), (), (), (), (), (), ([], ())⟩"),
        "a_place_from_the_call": unordered("ListOrder.holds header_NAME (if c.x 1 = 0 then ⟨0, 0, .stored (.reg 0) 8⟩ else ⟨0, 0, .stored (.reg 0) 8⟩) c m"),
        "order_in_other_words": unordered("(∀ i, i < m.lists.1.length → ListOrder.pointerOf 0 m.lists.1 i = ListOrder.pointerOf 0 m.lists.1 i)"),
        # Refused.
        "two_lists": (stated(more_lists=", " + second), here + r" has 2 entries\. More than one is not opened yet"),
        "into_the_middle": (stated(chain={"back": "8"}), here + r" has a link that points 8 bytes behind the start of the next node \(`back`\)\. That is not opened yet"),
        "a_node_as_result": (stated(header={"nodes": "[(1, 0)]"}), r"`nodes` in the header of \S+ is not opened yet"),
        "link_at_4": (stated(chain={"link": "4"}), r"the pointer to the next node stands at offset 4 of a node\. No field of 8 bytes is described there"),
        "link_outside": (stated(chain={"link": "24"}), r"stands at offset 24 of a node\. No field of 8 bytes is described there"),
        "a_short_node": (stated(node={"size": "16"}), r"has nodes of 16 bytes with a field that ends at byte 24"),
        "first_pointer_limited": (stated(blocks="[⟨.reg 0, 16, 8, [⟨0, 8, 1, [(1, 2^64 - 1)]⟩, number 8], .update, false, false⟩]"), r"no field that holds the first pointer may have a limit \(`valid`\)"),
        "first_pointer_limited_with_0": (stated(blocks="[⟨.reg 0, 16, 8, [⟨0, 8, 1, [(0, 4096)]⟩, number 8], .update, false, false⟩]"), r"no field that holds the first pointer may have a limit \(`valid`\)"),
        "first_pointer_limited_elsewhere": (stated(blocks="[⟨.reg 0, 16, 8, [number 0, number 8], .update, false, false⟩, ⟨.reg 0, 8, 8, [⟨0, 8, 1, [(1, 2^64 - 1)]⟩], .read, false, false⟩]"), r"no field that holds the first pointer may have a limit \(`valid`\)"),
        "last_pointer_limited": (stated(blocks="[⟨.reg 0, 16, 8, [number 0, ⟨8, 8, 1, [(1, 2^64 - 1)]⟩], .update, false, false⟩]"), r"the pointer to the last node, which `ListOrder\.holds` in .* names, has a limit \(`valid`\)"),
        "last_pointer_limited_no_order": (stated(blocks="[⟨.reg 0, 16, 8, [number 0, ⟨8, 8, 1, [(1, 2^64 - 1)]⟩], .update, false, false⟩]", allowed="fun _ _ => True"), says("")),
        "last_register_limited": (stated(header={"inputs": "[⟨2, 0, 64, [(1, 4096)]⟩]"}, allowed=f"fun c m => {order('.reg 2')}"), r"the pointer to the last node, which `ListOrder\.holds` in .* names, has a limit \(`valid`\)"),
        "a_limit_on_the_link": (stated(node={"parts": "[number 0, ⟨8, 8, 1, [(1, 4096)]⟩, number 16]"}), r"limits the values of the field at offset 8, which is the pointer to the next node"),
        "only_written": (stated(node={"use": ".fill"}), r"`use` of a node in \S+ .*must be `\.read` or `\.update`"),
        "null_node": (stated(node={"null": "true"}), r"`null` of a node in .* must be `false`"),
        "loose_node": (stated(node={"loose": "true"}), r"`loose` of a node in .* must be `false`"),
        "node_elsewhere": (stated(node={"place": ".reg 0"}), r"`place` of the node must be the place of the first pointer"),
        "aligned_to_4": (stated(node={"align": "4"}), r"a node must be aligned to 8 or more"),
        "first_not_described": (stated(chain={"start": ".stored (.reg 0) 32"}, allowed="fun _ _ => True"), r"the first pointer of the list must stand in x0 to x7, or in a field of 8 bytes"),
        "first_in_x9": (stated(chain={"start": ".reg 9"}, allowed="fun _ _ => True"), r"the first pointer of the list must stand in x0 to x7"),
        "first_named_twice": (stated(chain={"start": ".reg 0"}, allowed="fun _ _ => True", handed="handedFrom header_NAME [.node ⟨0, 16, .reg 1⟩]"), r"the first pointer of the list is named elsewhere in the header, too"),
        "key_is_the_link": (stated(handed="handedFrom header_NAME [.node ⟨0, 8, .reg 1⟩]"), r"names a node of list 0 \(counted from 0\) by its field at offset 8\. That does not fit the header: the list must be one of its `lists`"),
        "number_in_x9": (stated(handed="handedFrom header_NAME [.node ⟨0, 16, .reg 9⟩]"), r"number that it is compared with must stand in x0 to x7"),
        "key_at_no_field": (stated(handed="handedFrom header_NAME [.node ⟨0, 12, .reg 1⟩]"), r"names a node of list 0 \(counted from 0\) by its field at offset 12\. That does not fit the header: the list must be one of its `lists`"),
        "node_of_no_list": (stated(handed="handedFrom header_NAME [.node ⟨1, 16, .reg 1⟩]"), r"names a node of list 1 \(counted from 0\) by its field at offset 16\. That does not fit the header: the list must be one of its `lists`"),
        "node_and_a_pointer": (stated(handed="handedFrom header_NAME [.node ⟨0, 16, .reg 1⟩, .at_ (.reg 0) 16]"), says(found) + r'.*"kind":"node".*, examples for \[0\], taken by \(some \(free, 0\)\)$'),
        "node_and_computed": (stated(handed="handedFrom header_NAME [.node ⟨0, 16, .reg 1⟩, .computed { pointer := .reg 0, size := { each := some (1, .field ⟨.reg 0, 8, 8⟩) } }]"), r"names a node of a list and something else\. This check supports only one node, and beside it only blocks named by one pointer \(`\.at_`\)"),
        "two_nodes": (stated(handed="handedFrom header_NAME [.node ⟨0, 16, .reg 1⟩, .node ⟨0, 0, .reg 1⟩]"), r"names a node of a list and something else\. This check supports only one node"),
        "written_by_hand": (stated(handed="Handed.Node.handed header_NAME ⟨0, 16, .reg 1⟩"), r"write `handed` in \S+ as `handedAt header"),
    }


VARIABLE = "variable:shared:28672:8:rw"      # The judge is told of it; the program has no such variable.


def beside(free, calls):
    """{names of the functions for the judge, with their contracts: {trial: as in `cases`}}. The judge is told that the second call goes to another function, and it knows only what it is told: so these trials need no program of their own."""
    def stated(first, second, models, handed="handedFrom header_NAME [.node ⟨0, 16, .reg 1⟩]"):
        entries = [record({"entry": f".at_ {free + 4 * i:#x}", "room": "4096", "calls": f"[{at:#x}]"} | x) for i, (at, x) in enumerate(zip(calls, (first, second)))]
        head = {"code": "fun _ => OpenDoor.forget.code", "blocks": "[⟨.reg 0, 16, 8, [number 0, number 8], .update, false, false⟩]", "lists": f"[⟨{{ start := {PLACE}, link := 8, back := 0 }}, {record(NODE)}⟩]", "free18": "true", "kept": "18",
                "answer": ".bits 0 0 32", "assumed": "[a_NAME, b_NAME]"}
        return (f"def a_NAME : Assumption := {entries[0]}\ndef b_NAME : Assumption := {entries[1]}\ndef header_NAME : Header := {record(head)}\ndef NAME : Prop := CertifiedJoint header_NAME (Choice := Unit) .fixed .back (fun _ => {models}) [] [] "
                f"(fun _ _ => True) (fun _ _ => 4112) 4112 none (fun _ _ _ _ => True) ({handed})\n")

    release, new = {"says": ".library .free", "outside": ".system (.takes 0)"}, {"says": ".library .malloc", "outside": ".system (.gives (.reg 0))"}
    own = {"says": ".library (.allocator (.gives (.reg 0) (.every 16)) false)", "outside": ".system (.gives (.reg 0) (.every 16))"}
    mine = lambda outside: {"says": ".described { inputs := [⟨0, 0, 64, []⟩], answer := .void, allowed := fun _ _ => True, library := true }", "outside": f".system {outside}"}
    any_, none, list_ = "(fun _ _ _ => True)", "fun _ _ => []", r"`lists` in the header of \S+ names a list, and "
    return {
        (("free", "free"),): {"beside_a_variable": (cases(free, calls, only=dict(header={"vars": "[⟨\"shared\", 28672, 8, [number 0], true⟩]"})), r"`lists` in the header of \S+ names a list, and `vars` is not empty")},
        (("free", "free"), ("malloc", "malloc")): {
            "beside_malloc": (stated(release, new, "((), (), ())"), list_ + r"malloc hands out new blocks"),
            "beside_malloc_nothing_given": (stated(release, new, "((), (), ())", none), list_ + r"malloc hands out new blocks")},
        (("helper", ""), ("giver", "")): {"beside_an_own_allocator": (stated(mine(".none"), own, f"({any_}, (), ())", none), list_ + r"`assumed` in the header of \S+ an allocator of the program's own")},
        (("helper", ""), ("taker", "")): {
            "another_taker": (stated(mine(".none"), mine("(.takes 0)"), f"({any_}, {any_}, ())"), r"names a node of a list\. This check supports that only with `free` of the C library, or with one described function behind a pointer, as the function that takes it back"),
            "beside_a_description": (stated(mine(".none"), mine(".none"), f"({any_}, {any_}, ())", none), r"^accepted: .*, lists \[")},
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("--elf", "--dir"):
        parser.add_argument(name, required=True, type=pathlib.Path)
    parser.add_argument("--lean", required=True)
    opts = parser.parse_args()
    folder, data, links, outside = opts.dir.resolve(), opts.elf.read_bytes(), {}, {}
    paths.reached(opts.elf, "forget", [], [], library=["free"], outside=outside)
    moved = shifted.movable(data)
    codes = {"forget": shifted.File(data).function("forget", [], (), ["free"], (), links, True) if moved else check.function(data, "forget")}
    found = joint.registers(codes)
    functions = joint.far(codes, outside, [])
    free = functions[0]
    more = beside(free["start"], free["calls"])
    first = cases(free["start"], free["calls"], codes["forget"][0])
    tried = first | {name: x for group in more.values() for name, x in group.items()}
    command = opts.lean.replace("{dir}", str(folder)).split()

    def compiled(text):
        source = folder / "OpenDoor" / "trials.lean"
        source.write_text(text, encoding="utf-8")
        return check.run(command, folder, source, "-o", str(source.with_suffix(".olean")))

    status, said = check.run(command, folder, folder / "OpenDoor" / "forget.lean", "-o", str(folder / "OpenDoor" / "forget.olean"))
    if status:
        raise SystemExit(f"NOT TRIED: forget.lean does not compile:\n{said[:4000]}")
    status, said = compiled(HEAD + "\n".join(body.replace("NAME", name) for name, (body, _) in tried.items()) + "\nend OpenDoor.trials\nend\n")
    if status:
        raise SystemExit(f"NOT TRIED: trials.lean does not compile:\n{said[:6000]}")
    asked = [(functions, first)] + [([free | {"name": name, "contract": contract, "start": free["start"] + 4 * i, "calls": [free["calls"][i]] if len(names) > 1 else free["calls"]} for i, (name, contract) in enumerate(names)], group) for names, group in more.items()]
    answers = {}
    for told, group in asked:
        status, said = tricks_common.ask(command, folder, "--joint-forms", ["OpenDoor.forget", "OpenDoor.trials"], "OpenDoor.forget.code", "", joint.facts(None, False, links, told, moved, found, codes=codes), *[VARIABLE for name in group if name == "beside_a_variable"], *(f"OpenDoor.trials.{name}" for name in group))
        try:
            answers |= {x["name"].rsplit(".", 1)[1]: " ".join(x["said"].split()) for x in json.loads(said.strip().splitlines()[-1])}
        except (ValueError, TypeError, IndexError):
            raise SystemExit("NOT TRIED: the judging program broke off:\n" + said[-3000:])
    bad = 0
    for name, (_, wanted) in tried.items():
        got = answers.get(name, "no answer")
        right = bool(re.search(wanted if wanted.startswith("^") else "^refused: .*" + wanted, got))
        bad += not right
        print(f"{'ok' if right else 'BAD'} {name}: {got[:420] if right else got}")
    print(f"END: {len(tried)} trials, " + ("all as expected" if not bad else f"{bad} BAD"))
    return int(bad > 0)


if __name__ == "__main__":
    sys.exit(main())
