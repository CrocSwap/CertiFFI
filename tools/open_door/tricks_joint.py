# SPDX-License-Identifier: Apache-2.0
"""Trials for the joint claim: one right statement, and many that differ from it in ONE point and must be refused, each for its own reason. None of them is proved: `check` looks at the
form first, and a proof without a gap is asked for afterwards.

    python3 -B -m tools.open_door.tricks_joint --elf FILE --dir DIR --lean "COMMAND {dir}" [--module MODULE]

FILE is the own example `tally` (a guard, a local whose address is handed on, a call of strlen through its stub, a variable, a called function `adjust`), or the same source at fixed
addresses and built without the guard, static: then there are fewer trials, for what is different there. (`check` refuses a program variable in a file with fixed addresses and shared libraries.) `«slot»` and `«total»`: what the file has. DIR holds the files that
`listing` has written for both functions. MODULE is the module of the library with the joint claim. All statements stand in one file, so Lean starts twice; only the statements in ALONE have a file each."""
import argparse
import json
import pathlib
import sys

from . import check, joint, listing, paths, shifted
from .tricks_common import ask

LOADS = ("loader_named", "loader_left_out", "loader_other_address")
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
CLAIM = "CertiFFI.Card.Entry.CallSafety.Claim.Joint.CertifiedJoint"
# Each in a file of its own that does NOT import the joint claim. Beside the library's claim Lean itself refuses a second one with that name; without it Lean takes the file, and only judge.lean stands in the way.
ALONE = {
    "own_certificate": (f"structure {CLAIM} : Prop where\n  nothing : True\ndef OpenDoor.own_certificate.NAME : Prop := {CLAIM}\n", r"your files define \S+CertifiedJoint themselves\. It must be the one of the library"),
    "claim_not_imported": ("def OpenDoor.claim_not_imported.NAME : Prop := True\n", r"this check needs the joint claim: the statement of \S+ must be written with \S+CertifiedJoint, and your files don't import it"),
}


def record(fields):
    return "{ " + ", ".join(f"{k} := {v}" for k, v in fields.items()) + " }"


TEXT = "⟨1, .reg 0, .upTo [(0, 0)] none, .read⟩"
DESCRIBED = {"blocks": "[⟨.reg 0, 8, 8, [number], .update, false, false⟩]", "answer": ".void", "allowed": "fun _ _ => True"}


def described(at, call):
    """{name: (text, pattern)} for `adjust` as a function that is only described (--assumed), not compared. `at`, `call`: its address and that of the one call."""
    def stated(told={}, entry={}, header={}, choice="Unit", models="fun _ => ((), (fun _ _ _ => True), ())", assumed="[far_NAME, own_NAME]"):
        entry = {"entry": f".at_ {at:#x}", "room": "0", "calls": f"[{call:#x}]", "says": ".described says_NAME"} | entry
        head = record({k: v for k, v in RIGHT.items() if k != "reaches"} | {"assumed": assumed} | header)
        return (f"def says_NAME : Described := {record(DESCRIBED | told)}\ndef own_NAME : Assumption := {record(entry)}\ndef far_NAME : Assumption := {record(STRLEN)}\n"
                f"def header_NAME : Header := {head}\ndef NAME : Prop := CertifiedJoint header_NAME (Choice := {choice}) .anywhere .back ({models}) [] [] (fun _ _ => True) (fun _ _ => 544) 544 none (fun _ _ _ _ => True)\n")
    closed = lambda n: rf"`{n}` in the description of adjust in .* is not opened yet"
    return {
        "d_right": (stated(), r"^accepted: .*rooms \[\(strlen, 512\), \(adjust, 0\)\], not listed \[strlen, adjust\].*, descriptions \[\(adjust reads \[\], changes \[8 bytes at x0\], double false\)\]$"),
        "d_any_choice": (stated(choice="Bool"), r"^accepted: .*any choice true"),
        "d_left_out": (stated(assumed="[far_NAME]", models="fun _ => ((), ())"), r"leaves out adjust, which the compared code calls"),
        "d_other_place": (stated(entry={"entry": f".at_ {at + 4:#x}"}), rf"has a function at {at + 4:#x}\. No function given with --library or --assumed"),
        "d_other_call": (stated(entry={"calls": f"[{call + 4:#x}]"}), r"gives adjust the calls \["),
        "d_call_as_a_jump": (stated(entry={"calls": "[]", "jumps": f"[{call:#x}]"}), r"gives adjust the calls \[\]"),
        "d_contract_of_the_library": (stated(entry={"says": ".library .strlen"}, models="fun _ => ((), (), ())"), r"gives adjust a contract of the library, but it is given with --assumed"),
        "d_quiet": (stated({"library": "true"}, entry={"outside": ".quiet"}), r"^accepted: (?!.*system calls)"),
        "d_system_calls": (stated({"library": "true"}, entry={"outside": ".system .none"}), r"^accepted: .*system calls \[adjust\]$"),
        "d_system_calls_first": (stated({"library": "true"}, entry={"outside": ".system .none"}, assumed="[own_NAME, far_NAME]", models="fun _ => ((fun _ _ _ => True), (), ())"), r"^accepted: .*system calls \[adjust\]$"),
        "d_system_calls_computed": (stated({"library": "true"}, entry={"outside": "(if 1 = 1 then .system .none else .quiet)"}), r"^accepted: .*system calls \[adjust\]$"),
        "d_system_calls_unknown": (stated({"library": "true"}, entry={"outside": "(Classical.choice ⟨.quiet⟩)"}), r"the kernel can't compute `outside` of adjust"),
        "d_system_blocks_unknown": (stated({"library": "true"}, entry={"outside": ".system (Classical.choice ⟨.none⟩)"}), r"the kernel can't compute `outside` of adjust"),
        "d_system_calls_not_the_library": (stated(entry={"outside": ".system .none"}), r"the description of adjust in .* must say `library := true`"),
        **{f"d_{n}": (stated({"library": "true"}, entry={"outside": f".system (.{n} {how})"}), r"functions that hand out new blocks of memory are not opened yet") for n, how in {"gives": "(.reg 0)", "moves": "0 (.reg 1)"}.items()},
        "d_takes": (stated({"library": "true", "blocks": "[]", "inputs": "[⟨0, 0, 64, []⟩]"}, entry={"outside": ".system (.takes 0)"}), r"adjust takes back the block in x0, but \S+ hands over no block"),
        "d_takes_not_named": (stated({"library": "true"}, entry={"outside": ".system (.takes 1)"}), r"adjust takes back the block in x1, but its description in .* doesn't name x1 with all 64 bits"),
        "d_system_calls_errno": (stated({"library": "true", "errno": "true"}, entry={"outside": ".system .none"}, header={"errno": "true"}), r"^accepted: .*system calls \[adjust\], errno \[\(adjust, told\)\]$"),
        "d_system_calls_lands": (stated({"library": "true"}, entry={"outside": ".system .none"}, header={"lands": "[0x920]"}), r"`lands` in the header of \S+ names 0x920\. No instruction of the compared code begins there"),
        "d_keeps": (stated(entry={"keeps": "[9, 1]"}), r"^accepted: .*descriptions \[\(adjust reads \[\], changes \[8 bytes at x0\], double false, keeps \[9, 1\]\)\]$"),
        "d_keeps_computed": (stated(entry={"keeps": "List.range 3"}), r"^accepted: .*double false, keeps \[0, 1, 2\]\)\]$"),       # adjust gives no result, so x0 may stand there.
        "d_keeps_result": (stated({"answer": ".bits 0 0 64"}, entry={"keeps": "[9, 0]"}), r"adjust keeps more registers .* names x0, which holds its result"),
        "d_keeps_result_wide": (stated({"answer": ".wide 0 1"}, entry={"keeps": "[1]"}), r"adjust keeps more registers .* names x1, which holds its result"),
        **{f"d_keeps_x{r}": (stated(entry={"keeps": f"[9, {r}]"}), rf"adjust keeps more registers .* names x{r}\. Only x0 to x15 can stand there") for r in (16, 17, 18, 19, 30, 31)},
        "d_keeps_twice": (stated(entry={"keeps": "[9, 9]"}), r"adjust keeps more registers .* names one twice"),
        "d_keeps_unknown": (stated(entry={"keeps": "(Classical.choice ⟨[9]⟩)"}), r"is not a list that the kernel can compute"),
        "d_errno": (stated({"library": "true", "errno": "true"}, header={"errno": "true"}), r"^accepted: .*, errno \[\(adjust, told\)\]$"),
        "d_errno_computed": (stated({"library": "true", "errno": "decide (1 = 1)"}, header={"errno": "!false"}), r"^accepted: .*, errno \[\(adjust, told\)\]$"),
        "d_errno_unknown": (stated({"library": "true", "errno": "(Classical.choice ⟨true⟩)"}, header={"errno": "true"}, models="fun _ => ((), Classical.choice ⟨fun _ _ _ => True⟩, ())"), r"`errno` in the description of adjust in .* has a truth value that the kernel can't compute"),
        "d_errno_not_in_the_header": (stated({"library": "true", "errno": "true"}), r"the description of adjust in .* tells the value of `errno`, so the header must say `errno := true`, too"),
        "d_errno_not_the_library": (stated({"errno": "true"}, header={"errno": "true"}), r"the description of adjust in .* tells the value of `errno`, so it must say `library := true`"),
        "d_errno_left_open": (stated({"library": "true"}, header={"errno": "true"}), r"^accepted: .*, errno \[\(adjust, any\)\]$"),
        "d_errno_not_changed": (stated(header={"errno": "true"}), r"^accepted: .*, errno \[\(adjust, same\)\]$"),
        "d_float": (stated({"float": "some 64"}), r"^accepted: .*descriptions \[\(adjust reads \[\], changes \[8 bytes at x0\], double true\)\]$"),
        "d_float_32": (stated({"float": "some 32"}), r"`float` in the description of adjust in .* is not opened yet for this size"),
        "d_float_hidden": (stated({"float": "(if 1 = 1 then some 32 else some 64)"}), r"`float` in the description of adjust in .* is not opened yet for this size"),
        "d_arrays": (stated({"arrays": f"[{TEXT}]", "blocks": "[]"}), r"^accepted: .*descriptions \[\(adjust reads \[elements of 1 byte at x0, up to the first one that is 0, this one included\], double false\)\]$"),
        "d_arrays_two": (stated({"arrays": "[⟨8, .reg 0, .endAt 1, .read⟩, ⟨4, .reg 2, .asMany 0 1 8, .read⟩]", "blocks": "[]"}),
                         r"^accepted: .*adjust reads \[elements of 8 bytes at x0, up to the address in x1, elements of 4 bytes at x2, as many as the array of the same description that ends at the address in x1 has\]"),
        "d_arrays_limit": (stated({"arrays": "[⟨1, .reg 0, .upTo [(0, 0), (10, 13)] (some (.reg 1)), .read⟩, ⟨1, .reg 2, .upTo [] (some (.minus 3 2)), .read⟩]", "blocks": "[]"}),
                           r"^accepted: .*at x0, up to the first one that is 0 or 10 to 13, this one included, and at most the number in x1, elements of 1 byte at x2, always x3 - x2, and none if that is negative\]"),
        # The array and the place that its length is counted from are two pointers: the text must name the second one.
        **{f"d_arrays_{n}_elsewhere": (stated({"arrays": f"[⟨1, .stored (.reg 0) 0, {how}, .read⟩]", "blocks": "[]"}), rf"^accepted: .*adjust reads \[elements of 1 byte at \[x0\], {said}\], double false\)\]$") for n, (how, said) in {
            "stored": (".stored (.reg 0) 8 8", r"the 8-byte number at x0 \+ 8, or 0 if x0 is NULL"), "stored_deep": (".stored (.stored (.reg 0) 16) 8 8", r"the 8-byte number at \[x0 \+ 16\] \+ 8, or 0 if x0 or \[x0 \+ 16\] is NULL"),
            "stored_behind": (".stored (.before (.reg 2) 8) 0 8", r"the 8-byte number at \(x2 - 8\) \+ 0, or 0 if x2 is NULL"), "stored_on_the_stack": (".stored (.belowSP 0) 0 8", r"the 8-byte number at sp - 0 \+ 0"),
            "computed": (".computed (.stored (.reg 0) 8 4 true) 7 8 1", r"\(N \+ 7\) / 8 \* 1, rounded down, and 0 if negative\. N is the 4-byte number at x0 \+ 8, read with its sign, or 0 if x0 is NULL")}.items()},
        "d_arrays_no_end": (stated({"arrays": "[⟨1, .reg 0, .upTo [] none, .read⟩]", "blocks": "[]"}), r"has an array that ends nowhere"),
        **{f"d_arrays_{use}_{n}": (stated({"arrays": f"[⟨2, .reg 0, .{n}{how}, .{use}⟩]", "blocks": "[]"}), rf"^accepted: .*adjust reads \[\], {does} \[elements of 2 bytes at x0, [^\]]+\], double false\)\]$") for use, does in (("update", "changes"), ("fill", "fills"))
           for n, how in {"fixed": " 4", "reg": " 1", "sum": " 1 [(1, 1)]", "computed": " (.reg 1 32 false) 1 0 1"}.items()},
        **{f"d_arrays_{use}_{n}": (stated({"arrays": f"[⟨1, .reg 0, .{n}{how}, .{use}⟩]", "blocks": "[]"}), rf"`\.{n}` in the length of an array that the function may change, in `arrays` in the description of adjust in .* is not opened yet") for use in ("update", "fill")
           for n, how in {"upTo": " [(0, 0)] none", "endAt": " 1", "stored": " (.reg 1) 0 8", "anywhere": " 4"}.items()},
        **{f"d_arrays_{use}_counted_{n}": (stated({"arrays": f"[⟨4, .reg 0, .computed (.stored (.reg {r}) 0 4 false) 0 1 1, .{use}⟩]", "blocks": blocks}), r"`\.stored` in the count of an array that the function may change, in `arrays` in the description of adjust in .* is not opened yet") for use in ("update", "fill")
           for n, (r, blocks) in {"in_itself": (0, "[]"), "in_a_block": (1, "[⟨.reg 1, 8, 8, [number], .update, false, false⟩]")}.items()},
        # The count stands in a block of the same description. It is the same after the call only if the function reads that block and changes nothing in it.
        **{f"d_arrays_{use}_{n}_{case}": (stated({"arrays": f"[⟨4, .reg 0, {length.format(at)}, .{use}⟩]", "blocks": f"[⟨.reg {r}, 8, 8, [], .{how}, {null}, false⟩]"}),
                                             rf"^accepted: .*, {does} \[elements of 4 bytes at x0, [^\]]*x1 \+ {at}[^\]]*\], double false\)\]$" if case in ("read", "read_to_the_end") else rf"`\.stored` in the {word} of an array that the function may change, in `arrays` in the description of adjust in .* is not opened yet")
           for use, does in (("update", "changes"), ("fill", "fills")) for n, length, word in (("stored", ".stored (.reg 1) {} 4", "length"), ("counted", ".computed (.stored (.reg 1) {} 4 false) 0 1 1", "count"))
           for case, (at, r, how, null) in {"read": (0, 1, "read", "false"), "read_to_the_end": (4, 1, "read", "false"), "written": (0, 1, "update", "false"), "or_null": (0, 1, "read", "true"), "past_the_block": (5, 1, "read", "false"), "other_block": (0, 2, "read", "false")}.items()},
        "d_arrays_changed_as_many": (stated({"arrays": "[⟨8, .reg 0, .endAt 1, .read⟩, ⟨4, .reg 2, .asMany 0 1 8, .fill⟩]", "blocks": "[]"}), r"^accepted: .*adjust reads \[elements of 8 bytes at x0, [^\]]+\], fills \[elements of 4 bytes at x2, as many as the array of the same description that ends at the address in x1 has\], double false\)\]$"),
        "d_arrays_changed_second": (stated({"arrays": f"[{TEXT}, ⟨1, .reg 1, .fixed 4, (if 1 = 1 then .update else .read)⟩]", "blocks": "[]"}), r"^accepted: .*adjust reads \[elements of 1 byte at x0, [^\]]+\], changes \[elements of 1 byte at x1, [^\]]+\], double false\)\]$"),
        "d_arrays_use_unknown": (stated({"arrays": "[⟨1, .reg 0, .fixed 4, Classical.choice ⟨.read⟩⟩]", "blocks": "[]"}), r"the kernel can't compute `use` in `arrays` in the description of adjust"),
        "d_arrays_scratch": (stated({"arrays": "[⟨1, .reg 0, .fixed 4, .scratch⟩]", "blocks": "[]"}), r"`\.scratch` in `arrays` in the description of adjust in .* is not opened yet"),
        **{f"d_blocks_{n}": (stated({"blocks": f"[{b}]"}), rf"^accepted: .*, descriptions \[\(adjust {said}, double false\)\]$") for n, (b, said) in {
            "read": ("⟨.reg 0, 8, 8, [number], .read, false, false⟩", r"reads \[8 bytes at x0\]"), "fill": ("⟨.reg 0, 8, 8, [number], .fill, false, false⟩", r"reads \[\], fills \[8 bytes at x0\]"),
            "null": ("⟨.reg 0, 8, 8, [number], .update, true, false⟩", r"reads \[\], changes \[8 bytes at x0, or nothing if x0 is NULL\]"),
            "null_behind": ("⟨.before (.reg 0) 8, 8, 8, [number], .update, true, false⟩", r"reads \[\], changes \[8 bytes at \(x0 - 8\), or nothing if x0 is NULL\]"),
            "null_in_memory": ("⟨.after (.stored (.reg 0) 8) 16, 8, 8, [number], .read, true, false⟩", r"reads \[8 bytes at \(\[x0 \+ 8\] \+ 16\), or nothing if x0 or \[x0 \+ 8\] is NULL\]"),
            "part": ("⟨.reg 0, 24, 8, [⟨16, 4, 1, []⟩, number], .update, false, false⟩", r"reads \[\], changes \[24 bytes at x0, of these only bytes 0 to 7 and 16 to 19, and the bytes of it that are not named stay as they are\]"),
            "touching": ("⟨.reg 0, 8, 8, [⟨4, 4, 1, []⟩, ⟨0, 1, 4, []⟩], .fill, false, false⟩", r"reads \[\], fills \[8 bytes at x0\]"),
            "one_byte": ("⟨.reg 0, 8, 8, [⟨3, 1, 1, []⟩], .fill, false, true⟩", r"reads \[\], fills \[8 bytes at x0, of these only byte 3, and the bytes of it that are not named may hold anything afterwards\]"),
            "range": ("⟨.reg 0, 24, 8, [⟨0, 8, 1, [(0, 9)]⟩, ⟨8, 2, 8, [(1, 1), (5, 7)]⟩], .update, false, false⟩", r"reads \[\], changes \[24 bytes at x0, and it is assumed that the number of 8 bytes at byte 0 of it is 0 to 9 when the function comes back, "
                      r"and it is assumed that each number of 2 bytes from byte 8 of it on, 8 of them, is 1 or 5 to 7 when the function comes back\]"),
            "range_filled": ("⟨.reg 0, 8, 8, [⟨0, 8, 1, [(0, 9)]⟩], .fill, false, false⟩", r"reads \[\], fills \[8 bytes at x0, and it is assumed that the number of 8 bytes at byte 0 of it is 0 to 9 when the function comes back\]"),
            "range_read": ("⟨.reg 0, 8, 8, [⟨0, 8, 1, [(0, 9)]⟩], .read, false, false⟩", r"reads \[8 bytes at x0\]"),
            "no_part": ("⟨.reg 0, 8, 8, [], .update, false, false⟩", r"reads \[\], changes \[8 bytes at x0, none of them named, and the bytes of it that are not named stay as they are\]")}.items()},
        "d_blocks_scratch": (stated({"blocks": "[⟨.reg 0, 8, 8, [], .scratch, false, false⟩]"}), r"`\.scratch` in `blocks` in the description of adjust in .* is not opened yet"),
        "d_blocks_use_unknown": (stated({"blocks": "[⟨.reg 0, 8, 8, [number], Classical.choice ⟨.read⟩, false, false⟩]"}), r"the kernel can't compute `use` in `blocks` in the description of adjust"),
        "d_blocks_unknown": (stated({"blocks": "(Classical.choice ⟨[]⟩)"}), r"`blocks` in the description of adjust in .* is not a list that the kernel can compute"),
        "d_blocks_size_unknown": (stated({"blocks": "[⟨.reg 0, (Classical.choice ⟨8⟩), 8, [number], .update, false, false⟩]"}), r"`blocks` in the description of adjust"),
        "d_arrays_unknown": (stated({"arrays": "(Classical.choice ⟨[]⟩)", "blocks": "[]"}), r"`arrays` in the description of adjust in .* is not a list that the kernel can compute"),
        "d_nullable": (stated({"arrays": f"[{TEXT}]", "nullable": "[0]", "blocks": "[]"}), closed("nullable")),
        "d_coded": (stated({"coded": "[⟨.reg 1, fun _ => none⟩]"}), closed("coded")),
        "d_floats": (stated({"floats": "[64]"}), closed("floats")),
        "d_fpcr": (stated({"fpcr": "true"}), closed("fpcr")),
        "d_vars": (stated({"vars": "[⟨\"total\", 0x1000, 8, [number], false⟩]"}), r"`vars` in the description of adjust in .* has a variable that is not in `vars` of the header"),
        "d_also_as_code": (stated(header={"reaches": "fun base => [OpenDoor.adjust.code base]"}), r"OpenDoor\.adjust\.code builds a code with Claim\.Code\.mk"),
    }


def cases():
    """{name: (the text of its definitions, a pattern for the answer)}. In a text `NAME` stands for the name of the statement."""
    def stated(header={}, strlen={}, assumed=None, choice="Unit", load=".anywhere", back=".back", front="", more="", value="fun _ _ _ _ => True", steps="none", models="fun _ => MODELS", count=1):
        own = f"{more}def far_NAME : Assumption := {record(STRLEN | strlen)}\n"
        head = record(RIGHT | {"assumed": assumed or "[far_NAME]"} | header)
        units = "((), ())" if count == 1 else "()" if not count else "(" + "(), " * count + "())"
        return (f"{own}def header_NAME : Header := {head}\ndef NAME : Prop := {front}CertifiedJoint header_NAME (Choice := {choice}) {load} {back} ({models.replace('MODELS', units)}) [] [] "
                f"(fun _ _ => True) (fun _ _ => 544) 544 {steps} ({value})\n")

    def replied(test, more=""):
        return stated({"listed": "[0]"}, more=more, value=f"fun _ c _ _ => c.replies.all (fun r => {test}) = true")

    def kept(says):
        return stated({"listed": "[0]"}, more=f"inductive Kept_NAME : Reply → Prop | mk (r : Reply) (h : {says}) : Kept_NAME r\n", value="fun _ c _ _ => ∀ r ∈ c.replies, Kept_NAME r")

    left = r"`value` in \S+ reads what a listed call has left in memory \(`Reply\.left`\)\. That is not opened yet"
    return {
        "right": (stated(), r"^accepted: vectors kept, one answer false, counted false, rooms \[\(strlen, 512\)\], not listed \[strlen\], variables that may change \[true\]$"),
        "listed_call": (stated({"listed": "[0]"}), r"^accepted: .*not listed \[\]"),
        "reply_result": (replied("r.x0 == 0"), r"^accepted: .*not listed \[\]"),
        "reply_errno": (replied("r.errno.isNone"), r"^accepted: .*not listed \[\]"),
        "reply_left": (replied("r.left.isEmpty"), left),
        "reply_word": (replied("(r.word 0 0 8).isNone"), left),
        "reply_element": (replied("(r.element { answer := .void, allowed := fun _ _ => True } 0 8 0).isNone"), left),
        "reply_left_behind_a_name": (replied("sees_NAME r", more="def sees_NAME (r : Reply) : Bool := r.left.isEmpty\n"), left),
        "reply_left_in_an_inductive": (kept("r.left = []"), left),
        "reply_result_in_an_inductive": (kept("r.x0 = 0"), r"^accepted: .*not listed \[\]"),
        "reply_taken_apart": (stated({"listed": "[0]"}, value="fun _ c _ _ => match c.replies with | ⟨_, x, _, _, _, _, _⟩ :: _ => x = 0 | [] => True"), r"`value` in \S+ takes a whole reply of a listed call apart"),
        "behind_a_name": (stated(more="def short_NAME : List Nat := [0x8c0]\n", strlen={"calls": "short_NAME"}), r"^accepted: "),
        "one_answer": (stated(more="def f_NAME {H : Header} (g : H.Seen → H.Held → End H) : Unit → H.Seen → H.Held → End H → Prop := fun _ => exactly g\n",
                              value="f_NAME fun c m => .returns ⟨c.x 0, (), ⟨(), ((), ()), m.vars, (), (), ()⟩, []⟩"), r"^accepted: .*one answer true"),
        "one_answer_equal": (stated(value="fun _ c m e => e = .returns ⟨c.x 0, (), ⟨(), ((), ()), m.vars, (), (), ()⟩, []⟩"), r"^accepted: .*one answer true"),
        "one_answer_and": (stated(value="fun _ c m e => c.x 0 = c.x 0 ∧ .returns ⟨c.x 0, (), ⟨(), ((), ()), m.vars, (), (), ()⟩, []⟩ = e"), r"^accepted: .*one answer true"),
        "one_answer_behind_a_name": (stated(more="def g_NAME {H : Header} (e : End H) (c : H.Seen) (m : H.Held) (g : H.Seen → H.Held → End H) : Prop := e = g c m ∧ True\n",
                                            value="fun _ c m e => g_NAME e c m (fun c m => .returns ⟨c.x 0, (), ⟨(), ((), ()), m.vars, (), (), ()⟩, []⟩)"), r"^accepted: .*one answer true"),
        "two_answers": (stated(value="fun _ c m e => e = .returns ⟨c.x 0, (), ⟨(), ((), ()), m.vars, (), (), ()⟩, []⟩ ∨ e = .returns ⟨c.x 1, (), ⟨(), ((), ()), m.vars, (), (), ()⟩, []⟩"), r"^accepted: .*one answer false"),
        "answer_of_itself": (stated(value="fun _ _ _ e => e = id e"), r"^accepted: .*one answer false"),
        "fixed": (stated(load=".fixed"), r"must say `\.anywhere`"),
        "never_back": (stated(back=".never"), r"says `\.never`: no call comes back\. Then the statement must say where each call ends, and no exit is given"),
        "premise": (stated(front="True → "), r"must be \S+CertifiedJoint, with nothing in front of it"),
        "other_code": (stated({"code": "OpenDoor.adjust.code"}), r"`code` in the header of \S+ must be OpenDoor\.tally\.code itself"),
        "code_moved": (stated({"code": "fun base => OpenDoor.tally.code (base + 4096)"}), r"`code` in the header of \S+ must be OpenDoor\.tally\.code itself"),
        "callee_left_out": (stated({"reaches": "fun _ => []"}), r"`reaches` in the header of \S+ leaves out OpenDoor\.adjust\.code"),
        "callee_twice": (stated({"reaches": "fun base => [OpenDoor.adjust.code base, OpenDoor.adjust.code base]"}), r"names OpenDoor\.adjust\.code twice"),
        "callee_moved": (stated({"reaches": "fun base => [OpenDoor.adjust.code (base + 4096)]"}), r"with the bound load address itself"),
        "callee_at_zero": (stated({"reaches": "fun _ => [OpenDoor.adjust.code 0]"}), r"with the bound load address itself"),
        # Loads and stores at any address: function 0 is `tally`, 1 the first of `reaches`. Only the form is asked here; whether each entry is right, Lean says (`aligned`).
        "loads_named": (stated({"unalignedLoads": "[(1, 0)]"}), r"^accepted: .*loads at any address \[\(OpenDoor\.adjust\.code, 0\)\]"),
        "stores_named": (stated({"unalignedStores": "[(0, 2), (1, 1)]"}), r"^accepted: .*stores at any address \[\(OpenDoor\.tally\.code, 2\), \(OpenDoor\.adjust\.code, 1\)\]"),
        "loads_of_nobody": (stated({"unalignedLoads": "[(1, 0), (2, 0)]"}), r"`unalignedLoads` in the header of \S+ names instruction 0 of function 2\. 0 is OpenDoor\.tally\.code, and `reaches` has 1 more"),
        "stores_computed": (stated({"unalignedStores": "List.replicate 1 (0, 2)"}), r"^accepted: .*stores at any address \[\(OpenDoor\.tally\.code, 2\)\]"),      # The kernel computes the list: the entry is named all the same.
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
        "loader_named": (stated({"links": "[(«slot-16», 0x920)]"}), "^accepted: "),
        "loader_left_out": (stated(), r"`links` in the header of \S+ leaves out \(«slot-16», 0x920\)\. The compared code loads the address that stands there"),
        "loader_other_address": (stated({"links": "[(«slot-16», 0x924)]"}), r"says that the loader writes base \+ 0x924 at «slot-16»\. The program file does not say so"),
        "strlen_left_out": (stated(assumed="([] : List Assumption)", count=0, models="fun _ => ()"), r"`assumed` in the header of \S+ leaves out strlen"),
        "strlen_twice": (stated(assumed="[far_NAME, far_NAME]", count=2), r"has two entries for strlen\. A function with a contract of the library can stand there only once"),
        "other_contract": (stated(strlen={"says": ".library .strcmp"}), r"another contract than that of strlen"),
        "other_stub": (stated(strlen={"entry": ".at_ 0x6a0"}), r"has a function at 0x6a0\. No function given with --library or --assumed that the compared code calls has its stub there"),
        "strlen_behind_a_pointer": (stated(strlen={"entry": ".behind (.reg 1)"}), r"gives the function whose address stands in x1 a contract of the library\. Nobody knows which function stands there"),
        "system_calls": (stated(strlen={"outside": ".system .none"}), r"`outside` of strlen in `assumed` in the header of \S+ must be `\.quiet`: a contract of the library is only for functions without system calls"),
        "system_calls_and_blocks": (stated(strlen={"outside": ".system (.gives (.reg 0))"}), r"functions that hand out new blocks of memory are not opened yet"),
        "call_left_out": (stated(strlen={"calls": "[]"}), r"gives strlen the calls \[\]\. The compared code has \[0x8c0\]"),
        "call_too_many": (stated(strlen={"calls": "[0x8c0, 0x8d0]"}), r"gives strlen the calls \[0x8c0, 0x8d0\]"),
        "call_elsewhere": (stated(strlen={"calls": "[0x8d0]"}), r"gives strlen the calls \[0x8d0\]"),
        "jump_not_there": (stated(strlen={"jumps": "[0x8d0]"}), r"gives strlen the jumps \[0x8d0\]\. The compared code has \[\]"),
        "inner_jump_not_there": (stated(strlen={"inner": "[0x93c]"}), r"gives strlen the inner \[0x93c\]\. The compared code has \[\]"),
        "keeps_a_register": (stated(strlen={"keeps": "[9]"}), r"says that strlen keeps more registers .* Nobody has shown that, and the stub itself changes x16 and x17"),
        "own_description_of_strlen": (stated(strlen={"says": ".described adjusts"}, models="fun _ => ((fun _ _ _ => True), ())"), r"gives strlen a description of the author's own"),
        "proved_function_assumed": (stated(assumed="[far_NAME, another]", models="fun _ => ((), (fun _ _ _ => True), ())"), r"has a function at 0x920\. No function given with --library or --assumed that the compared code calls has its stub there"),
        "exit": (stated({"exits": "[⟨0x6c0, .void⟩]"}), r"`exits` in the header of \S+ has 1 exits, and 0 are given with --exit"),
        "pointer_into_the_file": (stated({"points": "[(.reg 1, 0x920)]"}), r"^accepted: .*, points \[\(x1, 2336\)\]"),    # adjust, a function that is compared
        "pointer_into_a_function": (stated({"points": "[(.reg 1, 0x924)]"}), r"x1 holds the address 0x924 of the program file\. Nothing that this check has compared begins there"),
        "errno": (stated({"errno": "true"}), r"^accepted: .*, errno \[\]$"),
        "errno_unknown": (stated({"errno": "(Classical.choice ⟨true⟩)"}, value="Classical.choice ⟨fun _ _ _ _ => True⟩"), r"`errno` in the header of \S+ has a truth value that the kernel can't compute"),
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
        "strlen_elsewhere": (stated(strlen={"entry": f".at_ {adjust:#x}"}), r"No function given with --library or --assumed that the compared code calls has its code or its stub there"),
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
    parser.add_argument("--described", action="store_true", help="the trials in which `adjust` is assumed by a description and its code is not compared; only for a file at any address")
    opts = parser.parse_args()
    assumed = ["adjust"] if opts.described else []
    folder, data = opts.dir.resolve(), opts.elf.read_bytes()
    moved = shifted.movable(data)
    never, library, places = ["__stack_chk_fail"] if moved else [], ["strlen"], ["total"]
    outside, links, edges = {}, {}, {}
    order, _, _ = paths.reached(opts.elf, "tally", [] if assumed else ["adjust"], never, edges=edges, library=library, outside=outside, places=places, described=assumed)
    if moved:
        file = shifted.File(data)
        file.assumed = tuple(assumed)
        spans = [(fn, at, len(words)) for fn in (*order, "tally") for at, words in [file.read_one(fn)]]
        ranges = listing.ranges_of(data, (), places, spans)
        codes = {fn: file.function(fn, order, ranges, (*library, *assumed), never, links) for fn in ("tally", *order)}
        slot, _, _ = check.guards(data, edges, codes)
    else:
        codes, slot = {fn: check.function(data, fn) for fn in ("tally", *order)}, None
        spans = [(fn, at, len(words)) for fn, (at, words) in codes.items()]
    functions = joint.far(codes, outside, assumed)
    variable, = check.variables_of(data, places, spans)
    if assumed:
        mine, = [x for x in functions if x["name"] == "adjust"]
    tried = described(mine["start"], mine["calls"][0]) if assumed else cases() if moved else fixed_cases(variable.at, functions[0]["start"], functions[0]["calls"][0], codes["adjust"][0])
    marks = {"«total»": variable.at, "«total-8»": variable.at - 8, **({"«slot»": slot, "«slot-8»": slot - 8, "«slot-16»": slot - 16} if moved else {})}
    placed = lambda text: re.sub("«[^»]*»", lambda m: hex(marks[m[0]]), text)
    tried = {name: (placed(body), placed(wanted)) for name, (body, wanted) in tried.items()}
    text = HEAD.format(module=opts.module) + OWN + "\n".join(body.replace("NAME", name) for name, (body, _) in tried.items()) + "\nend OpenDoor.trials\nend\n"
    source = folder / "OpenDoor" / "trials.lean"
    source.write_text(text, encoding="utf-8")
    command = opts.lean.replace("{dir}", str(folder)).split()
    for part in (folder / "OpenDoor" / f"{fn}.lean" for fn in ("tally", "adjust")):
        status, said = (0, "") if part.with_suffix(".olean").exists() else check.run(command, folder, part, "-o", str(part.with_suffix(".olean")))
        if status:
            raise SystemExit(f"NOT TRIED: {part.name} does not compile:\n{said[:2000]}")
    status, said = check.run(command, folder, source, "-o", str(source.with_suffix(".olean")))
    if status:
        raise SystemExit(f"NOT TRIED: the file with the statements does not compile:\n{said[:4000]}")

    def answers_of(module, names, links=links):
        """{name: what judge.lean says} for the statements `names` of the compiled `module`. `links`: the places of the loader that the tool has found in the code."""
        status, said = ask(command, folder, "--joint-forms", ["OpenDoor.tally", "OpenDoor.adjust", module], "OpenDoor.tally.code", ",".join(f"OpenDoor.{fn}.code" for fn in order),
                           joint.facts(slot=slot, signs=False, links=links, functions=functions, moved=moved, codes=codes), f"variable:{variable.name}:{variable.at}:{variable.size}:rw", *(f"{module}.{name}" for name in names))
        try:
            return {x["name"].rsplit(".", 1)[1]: x["said"] for x in json.loads(said.strip().splitlines()[-1])}
        except (ValueError, TypeError, IndexError):
            raise SystemExit("NOT TRIED: the judging program broke off:\n" + said[-3000:])

    # As if the code loaded an address that the loader writes, two slots before that of the guard: a header must name each such place.
    loads = {name: tried.pop(name) for name in LOADS if name in tried}
    answers = answers_of("OpenDoor.trials", tried)
    if loads:
        answers |= answers_of("OpenDoor.trials", loads, {slot - 16: 0x920})
        tried |= loads
    if moved and not assumed:
        for name, (body, wanted) in ALONE.items():
            source = folder / "OpenDoor" / f"{name}.lean"
            source.write_text("import OpenDoor.tally\n" + body.replace("NAME", name), encoding="utf-8")
            status, said = check.run(command, folder, source, "-o", str(source.with_suffix(".olean")))
            if status:
                raise SystemExit(f"NOT TRIED: {source.name} does not compile:\n{said[:2000]}")
            answers |= answers_of(f"OpenDoor.{name}", [name])
            tried[name] = body, wanted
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
