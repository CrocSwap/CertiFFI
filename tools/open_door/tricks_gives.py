# SPDX-License-Identifier: Apache-2.0
"""Trials for new blocks from malloc, calloc and realloc (`.gives` and `.moves` in the joint claim): right statements, and others that differ from one in ONE point and must be refused, each for its own reason. None is proved.
The theorems `Example.gives_malloc` and `Example.moves_realloc` are tried in whole runs of `check`, for it needs a certificate.

    python3 -B -m tools.open_door.tricks_gives --elf FILE --dir DIR --lean "COMMAND {dir}"

FILE is the own example, built from C with fixed addresses: `copy_text(s)` calls strlen, malloc and memcpy. DIR holds the file that `listing` has written for it.
calloc, realloc and free are tried with the same file: the judge is told another name for the function at the address of malloc, strlen or memcpy."""
import argparse
import json
import pathlib
import re
import sys

from . import check, joint, paths, tricks_common
from .tricks_joint import record

HEAD = """import CertiFFI.Card.Entry.CallSafety.JointHanded
import CertiFFI.Card.Entry.CallSafety.JointHandedFrom
import OpenDoor.copy_text
noncomputable section
namespace OpenDoor.trials
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std
set_option autoImplicit false
"""


# An exit that the program doesn't have, so many bytes behind malloc: only the judge is asked about it.
QUIT = 0x40


def cases(functions):
    """{names of the three functions for the judge, and "exit" where it is told of an exit: {trial: (its definitions, a pattern for the answer)}}. `functions`: what joint.far has read."""
    at = {x["name"]: x for x in functions}
    size, new, copy = at["strlen"], at["malloc"], at["memcpy"]

    def stated(first={}, second={}, third={}, header={}, handed="", contracts=("strlen", "malloc", "memcpy"), models="((), (), (), ())", value="fun _ _ _ _ => True"):
        text = []
        for name, x, says, changed in zip("abc", (size, new, copy), contracts, (first, second, third)):
            entry = {"entry": f".at_ {x['start']:#x}", "room": "512", "calls": "[" + ", ".join(map(hex, x["calls"])) + "]", "says": f".library .{says}"}
            entry |= {"malloc": {"outside": ".system (.gives (.reg 0))"}, "calloc": {"outside": ".system (.gives (.times 0 1))"}, "realloc": {"outside": ".system (.moves 0 (.reg 1))"}, "reallocarray": {"outside": ".system (.moves 0 (.times 1 2))"}, "free": {"outside": ".system (.takes 0)"}}.get(says, {})
            text += [f"def {name}_NAME : Assumption := {record(entry | changed)}"]
        head = {"code": "fun _ => OpenDoor.copy_text.code", "arrays": "[⟨1, .reg 0, .upTo [(0, 0)] none, .read⟩]", "free18": "true", "kept": "18", "answer": ".bits 0 0 64", "assumed": "[a_NAME, b_NAME, c_NAME]"} | header
        return "\n".join(text) + (f"\ndef header_NAME : Header := {record(head)}\n"
                                  f"def NAME : Prop := CertifiedJoint header_NAME (Choice := Unit) .fixed .back (fun _ => {models}) [] [] (fun _ _ => True) (fun _ _ => 560) 560 none ({value}){handed}\n")

    outside = lambda how: {"outside": how}
    malloc, calloc = (rf"`outside` of {n} in .* must be `\.system \(\.gives {re.escape(how)}\)`" for n, how in (("malloc", "(.reg 0)"), ("calloc", "(.times 0 1)")))
    closed = r"functions that hand out new blocks of memory are not opened yet, but for malloc, calloc, realloc and reallocarray given with --library"
    new_from = lambda n: rf"^accepted: .*, new blocks from \[\({n}, 1\)\]$"
    described = "{ inputs := [⟨0, 0, 64, []⟩], answer := .void, allowed := fun _ _ => True, library := true }"
    any_ = "((fun _ _ _ => True), (), (), ())"
    with_calloc = dict(contracts=("strlen", "calloc", "memcpy"))
    told, leaves = {"listed": "[1]"}, {"exits": f"[⟨{new['start'] + QUIT:#x}, .void⟩]"}
    def own(size=".reg 0", align=".every 16", zeros="false", outside=None, ends=""):
        does = f"(.gives ({size}) ({align}))"
        return {"says": f".library (.allocator {does} {zeros}{ends})", "outside": outside or f".system {does}"}
    own_new = lambda size, bits, align, zeros, more="", ends="false": rf'^accepted: .*, new blocks from \[\(malloc, 1\)\], own allocator \[\{{"align":{align},"bits":\[{bits}\],"function":"malloc","may_end":{ends},"registers":\[{size}\],"theorem":"gives_malloc","zeros":{zeros}\}}\], beside it \[elements of 1 byte at x0, .*\]{more}'
    ends = f".described {described[:-2]}, mayEnd := true }}"
    def moves(old="0", size=".reg 1", align=".every 16", zeros="false", outside=None, ends=""):
        does = f"(.moves {old} ({size}) ({align}))"
        return {"says": f".library (.allocator {does} {zeros}{ends})", "outside": outside or f".system {does}"}
    own_moves = lambda who, old=0, size="1", bits="64", align=16: rf'\{{"align":{align},"bits":\[{bits}\],"function":"{who}","may_end":false,"moves":{old},"registers":\[{size}\],"theorem":"moves_{who}","zeros":false\}}'
    own_gives = lambda who: rf'\{{"align":16,"bits":\[64\],"function":"{who}","may_end":false,"registers":\[0\],"theorem":"gives_{who}","zeros":false\}}'
    taker = {"says": f".described {described}", "outside": ".system (.takes 0)"}
    all_own, handed = dict(contracts=("", "", "")), " (handed := handedAt header_NAME [(.reg 0, 0)])"
    with_own = dict(contracts=("strlen", "", "memcpy"))
    with_free = dict(contracts=("free", "malloc", "memcpy"))
    # realloc of the C library: its form is the library's own, letter by letter for the kernel.
    realloc = r"`outside` of realloc in .* must be `\.system \(\.moves 0 \(\.reg 1\)\)`: the contract of realloc makes the block in x0 larger or smaller, to as many bytes as x1 says"
    with_realloc, three = dict(contracts=("strlen", "realloc", "memcpy")), dict(contracts=("free", "realloc", "malloc"))
    array = r"`outside` of reallocarray in .* must be `\.system \(\.moves 0 \(\.times 1 2\)\)`: the contract of reallocarray makes the block in x0 larger or smaller, to x1 times x2 bytes"
    with_array = dict(contracts=("strlen", "reallocarray", "memcpy"))
    beside = lambda first="": dict(contracts=(first, "realloc", "memcpy"))
    jumps = "[" + ", ".join(map(hex, new["calls"])) + "]"               # As `return realloc(p, n);` ends: the judge is told that these places are jumps.
    return {
        ("strlen", "malloc", "memcpy"): {
            "right": (stated(), new_from("malloc")),
            "quiet": (stated(second=outside(".quiet")), malloc), "no_blocks": (stated(second=outside(".system .none")), malloc), "takes": (stated(second=outside(".system (.takes 0)")), malloc),
            "moves": (stated(second=outside(".system (.moves 0 (.reg 1))")), closed),
            "strlen_gives": (stated(first=outside(".system (.gives (.reg 0))")), closed),
            "aligned": (stated(second=outside(".system (.gives (.reg 0) (.every 16))")), malloc),
            "own_allocator": (stated(first=own()), r"says that strlen is an allocator of the program's own, but it is given with --library"),
            "may_end_of_the_library": (stated(second=own(ends=" true")), r"says that malloc is an allocator of the program's own, but it is given with --library"),
            "as_calloc": (stated(contracts=("strlen", "calloc", "memcpy")), r"another contract than that of malloc"),
            "as_realloc": (stated(contracts=("strlen", "realloc", "memcpy")), r"another contract than that of malloc"),
            "as_free": (stated(contracts=("strlen", "free", "memcpy")), r"another contract than that of malloc"),
            "own_description": (stated(second={"says": f".described {described}"}, models="((), (fun _ _ _ => True), (), ())"), r"gives malloc a description of the author's own, but it is given with --library"),
            "keeps": (stated(second={"keeps": "[9]"}), r"says that malloc keeps more registers"),
            "another_call": (stated(second={"calls": f"[{new['calls'][0] + 4:#x}]"}), r"gives malloc the calls"),
            "listed": (stated(header=told, value="fun _ x _ _ => ∀ r ∈ x.replies, r.x0 = 0#64"), r"^accepted: .*, not listed \[strlen, memcpy\], .*new blocks from \[\(malloc, 1\)\]$"),
            "all_listed": (stated(header={"listed": "[0, 1, 2]"}), r"^accepted: .*, not listed \[\], .*new blocks from \[\(malloc, 1\)\]$"),
            "listed_dealt": (stated(header=told, value="fun _ x _ _ => ∀ r ∈ x.replies, r.dealt = .none"), r"reads which blocks a listed call has handed out or taken back \(`Reply\.dealt`\)"),
            "listed_whole": (stated(header=told, value="fun _ x _ _ => ∀ r ∈ x.replies, match r with | { x0 := a, .. } => a = 0#64"), r"takes a whole reply of a listed call apart"),
            "handed_without_a_taker": (stated(handed=" (handed := handedAt header_NAME [(.reg 0, 0)])"), r"hands over blocks, but no assumed function takes a block back"),
        },
        ("strlen", "calloc", "memcpy"): {
            "calloc": (stated(**with_calloc), new_from("calloc")),
            "calloc_listed": (stated(header=told, **with_calloc), r"^accepted: .*, not listed \[strlen, memcpy\], .*new blocks from \[\(calloc, 1\)\]$"),
            "calloc_quiet": (stated(second=outside(".quiet"), **with_calloc), calloc), "calloc_none": (stated(second=outside(".system .none"), **with_calloc), calloc),
        },
        ("free", "malloc", "memcpy"): {
            "with_free": (stated(**with_free), new_from("malloc")),
            "with_free_both_listed": (stated(header={"listed": "[0, 1]"}, **with_free), r"^accepted: .*, not listed \[memcpy\], .*new blocks from \[\(malloc, 1\)\]$"),
            "with_free_handed": (stated(handed=" (handed := handedAt header_NAME [(.reg 0, 0)])", **with_free), r"^accepted: .*, handed \[\(x0, 0\)\], taken by \(some \(free, 0\)\), new blocks from \[\(malloc, 1\)\]$"),
            "with_free_a_number": (stated(handed=" (handed := fun _ _ => [(0x1000, 8)])", **with_free), r"This check can't say in words which blocks another function names"),
        },
        ("strlen", "realloc", "memcpy"): {
            "realloc": (stated(**with_realloc), new_from("realloc")),
            "realloc_written_out": (stated(second=outside(".system (.moves 0 (.reg 1 64) .c)"), **with_realloc), new_from("realloc")),
            "realloc_listed": (stated(header=told, value="fun _ x _ _ => ∀ r ∈ x.replies, r.x0 = 0#64", **with_realloc), r"^accepted: .*, not listed \[strlen, memcpy\], .*new blocks from \[\(realloc, 1\)\]$"),
            "realloc_handed": (stated(handed=handed, **with_realloc), r"^accepted: .*, handed \[\(x0, 0\)\], taken by \(some \(realloc, 0\)\), new blocks from \[\(realloc, 1\)\]$"),
            "realloc_other_block": (stated(second=outside(".system (.moves 2 (.reg 1))"), **with_realloc), realloc),
            "realloc_other_size": (stated(second=outside(".system (.moves 0 (.reg 2))"), **with_realloc), realloc),
            "realloc_size_of_32_bits": (stated(second=outside(".system (.moves 0 (.reg 1 32))"), **with_realloc), realloc),
            "realloc_aligned": (stated(second=outside(".system (.moves 0 (.reg 1) (.every 16))"), **with_realloc), realloc),
            "realloc_gives": (stated(second=outside(".system (.gives (.reg 1))"), **with_realloc), realloc),
            "realloc_takes": (stated(second=outside(".system (.takes 0)"), **with_realloc), realloc),
            "realloc_none": (stated(second=outside(".system .none"), **with_realloc), realloc),
            "realloc_quiet": (stated(second=outside(".quiet"), **with_realloc), realloc),
            "realloc_as_malloc": (stated(), r"another contract than that of realloc"),
            "realloc_as_free": (stated(contracts=("strlen", "free", "memcpy")), r"another contract than that of realloc"),
            "realloc_as_own_allocator": (stated(second=moves()), r"says that realloc is an allocator of the program's own, but it is given with --library"),
            "realloc_own_description": (stated(second={"says": f".described {described}"}, models="((), (fun _ _ _ => True), (), ())"), r"gives realloc a description of the author's own, but it is given with --library"),
        },
        ("strlen", "reallocarray", "memcpy"): {
            "array": (stated(**with_array), new_from("reallocarray")),
            "array_written_out": (stated(second=outside(".system (.moves 0 (.times 1 2 64 64) .c)"), **with_array), new_from("reallocarray")),
            "array_handed": (stated(handed=handed, **with_array), r"^accepted: .*, handed \[\(x0, 0\)\], taken by \(some \(reallocarray, 0\)\), new blocks from \[\(reallocarray, 1\)\]$"),
            "array_size_of_realloc": (stated(second=outside(".system (.moves 0 (.reg 1))"), **with_array), array),
            "array_size_of_calloc": (stated(second=outside(".system (.moves 0 (.times 0 1))"), **with_array), array),
            "array_other_order": (stated(second=outside(".system (.moves 0 (.times 2 1))"), **with_array), array),
            "array_size_of_32_bits": (stated(second=outside(".system (.moves 0 (.times 1 2 32 64))"), **with_array), array),
            "array_other_block": (stated(second=outside(".system (.moves 1 (.times 1 2))"), **with_array), array),
            "array_aligned": (stated(second=outside(".system (.moves 0 (.times 1 2) (.every 16))"), **with_array), array),
            "array_gives": (stated(second=outside(".system (.gives (.times 1 2))"), **with_array), array),
            "array_none": (stated(second=outside(".system .none"), **with_array), array),
            "array_quiet": (stated(second=outside(".quiet"), **with_array), array),
            "array_as_realloc": (stated(**with_realloc), r"another contract than that of reallocarray"),
            "array_as_own_allocator": (stated(second=moves(size=".times 1 2")), r"says that reallocarray is an allocator of the program's own, but it is given with --library"),
        },
        ("strlen", "reallocarray", "memcpy", "exit"): {
            "array_and_exit": (stated(header=leaves, **with_array), r"reallocarray moves a block \(`\.moves`\), and the header names exits\. This check doesn't support both together yet"),
        },
        ("strlen", "realloc", "memcpy", "exit"): {
            "realloc_and_exit": (stated(header=leaves, **with_realloc), r"realloc moves a block \(`\.moves`\), and the header names exits\. This check doesn't support both together yet"),
            "realloc_and_exit_listed": (stated(header=told | leaves, **with_realloc), r"realloc moves a block \(`\.moves`\), and the header names exits\. This check doesn't support both together yet"),
        },
        ("strlen", "realloc", "memcpy", "jump"): {
            "realloc_last_jump": (stated(second={"calls": "[]", "jumps": jumps}, **with_realloc), new_from("realloc")),
            "realloc_last_jump_as_a_call": (stated(**with_realloc), r"gives realloc the calls .* The compared code has \[\]"),
            "realloc_last_jump_other_size": (stated(second={"calls": "[]", "jumps": jumps, "outside": ".system (.moves 0 (.reg 2))"}, **with_realloc), realloc),
        },
        ("free", "realloc", "malloc"): {
            "all_three_of_c": (stated(**three), r"^accepted: .*, new blocks from \[\(realloc, 1\), \(malloc, 2\)\]$"),
            "all_three_of_c_handed": (stated(handed=handed, **three), r"^accepted: .*, handed \[\(x0, 0\)\], taken by \(some \(free, 0\)\), new blocks from \[\(realloc, 1\), \(malloc, 2\)\]$"),
        },
        ("", "realloc", "memcpy"): {
            "realloc_with_a_description": (stated(first={"says": f".described {described}", "outside": ".system .none"}, models=any_, **beside()), new_from("realloc")),
            "realloc_beside_may_end": (stated(first={"says": ends, "outside": ".system .none"}, models=any_, **beside()), r"realloc moves a block, and strlen may end the program \(`mayEnd`\)\. This check doesn't support both together yet"),
            "realloc_another_taker": (stated(first=taker, models=any_, **beside()), r"Nobody has said that both belong to the same allocator"),
            "realloc_beside_own_gives": (stated(first=own(), **beside()), r"strlen is an allocator of the program's own, and realloc belongs to the C library"),
            "realloc_beside_own_moves": (stated(first=moves(), **beside()), r"strlen is an allocator of the program's own, and realloc belongs to the C library"),
            "realloc_beside_dealing": (stated(first={"says": f".dealing {described} [.reg 0]", "outside": ".system (.told [.reg 0] 16)"}, models="((fun _ _ _ _ => True), (), (), ())", **beside()), r"strlen is described with `\.dealing`, and realloc of the C library moves a block\. This check doesn't support both together"),
            "realloc_beside_dealing_one_heap": (stated(first={"says": f".dealing {described[:-2]}, oneHeap := true }} [.reg 0]", "outside": ".system (.told [.reg 0] 16)"}, models="((fun _ _ _ _ => True), (), (), ())", **beside()), r"strlen is described with `\.dealing`, and realloc of the C library moves a block\. This check doesn't support both together"),
        },
        ("", "malloc", "memcpy"): {
            "with_a_description": (stated(first={"says": f".described {described}", "outside": ".system .none"}, models=any_), new_from("malloc")),
            "another_taker": (stated(first={"says": f".described {described}", "outside": ".system (.takes 0)"}, models=any_), r"malloc hands out blocks and strlen takes some back\. Nobody has said that both belong to the same allocator"),
            "described_gives": (stated(first={"says": f".described {described}", "outside": ".system (.gives (.reg 0))"}, models=any_), closed),
            "told": (stated(first={"says": f".described {described}", "outside": ".system (.told [.reg 0] 16)"}, models=any_), r"what strlen does with blocks must stand in its description: write `\.dealing d may` in place of `\.described d`"),
            "dealing": (stated(first={"says": f".dealing {described} [.reg 0]", "outside": ".system (.told [.reg 0] 16)"}, models="((fun _ _ _ _ => True), (), (), ())"), r"strlen, malloc deal with blocks of memory\. The claim knows only one heap.* The description of strlen must say that it belongs to the same allocator: `oneHeap := true`"),
            "may_end": (stated(first={"says": ends, "outside": ".system .none"}, models=any_), r"^accepted: .*, may end the program \[strlen\]"),
            "may_end_quiet": (stated(first={"says": ends, "outside": ".quiet"}, models=any_), r"the description of strlen in .* says `mayEnd`, and .* is `\.quiet`\. A function that may end the program makes a system call: give it with system calls"),
            "may_end_dealing": (stated(first={"says": ends.replace(".described", ".dealing") + " [.reg 0]", "outside": ".system (.told [.reg 0] 16)"}, models="((fun _ _ _ _ => True), (), (), ())"), r"strlen, malloc deal with blocks of memory\. The claim knows only one heap.* The description of strlen must say that it belongs to the same allocator: `oneHeap := true`"),
            "one_heap": (stated(first={"says": f".described {described[:-2]}, oneHeap := true }}", "outside": ".system .none"}, models=any_), r"the description of strlen in .* says `oneHeap := true`\. That has a meaning only for a function that hands out or takes back blocks"),
        },
        ("strlen", "", "memcpy"): {
            "own": (stated(second=own(), **with_own), own_new("0", "64", 16, "false", ", taken by none$")),
            "own_32_bits": (stated(second=own(".reg 1 32", ".every 1"), **with_own), own_new("1", "32", 1, "false")),
            "own_product_zeros": (stated(second=own(".times 1 2 32 64", ".every 8", "true"), **with_own), own_new("1,2", "32,64", 8, "true")),
            "own_listed": (stated(second=own(".reg 1"), header=told, value="fun _ x _ e => match x.replies with | [] => e = .asks ⟨1, by decide⟩ [some (x.x 0), some (x.x 1)] | r :: _ => r.x0 = 0#64 ∨ ∃ gives, e = .returns gives", **with_own),
                           r"^accepted: .*, not listed \[strlen, memcpy\], .*own allocator"),
            "own_may_end": (stated(second=own(ends=" true"), **with_own), own_new("0", "64", 16, "false", ends="true")),
            "own_may_end_listed": (stated(second=own(".reg 1", ends=" true"), header=told, **with_own), r'^accepted: .*, not listed \[strlen, memcpy\], .*own allocator .*"may_end":true'),
            "own_may_end_quiet": (stated(second=own(outside=".quiet", ends=" true"), **with_own), r"`outside` of malloc in .* must be `\.system \(\.gives \.\.\.\)`"),
            "own_other_size": (stated(second=own(outside=".system (.gives (.reg 1) (.every 16))"), **with_own), r"`outside` of malloc in .* must be `\.system \(\.gives \.\.\.\)` with the same size"),
            "own_other_align": (stated(second=own(outside=".system (.gives (.reg 0) (.every 8))"), **with_own), r"`outside` of malloc in .* must be `\.system \(\.gives \.\.\.\)` with the same size"),
            "own_quiet": (stated(second=own(outside=".quiet"), **with_own), r"`outside` of malloc in .* must be `\.system \(\.gives \.\.\.\)`"),
            "moves": (stated(second=moves(), **with_own), rf"^accepted: .*, new blocks from \[\(malloc, 1\)\], own allocator \[{own_moves('malloc')}\], beside it \[.*\], taken by none$"),
            "moves_product": (stated(second=moves("2", ".times 0 1 32 64", ".every 1"), **with_own), rf"^accepted: .*, own allocator \[{own_moves('malloc', 2, '0,1', '32,64', 1)}\]"),
            "moves_handed": (stated(second=moves(), handed=handed, **with_own), r"^accepted: .*, handed \[\(x0, 0\)\], taken by \(some \(malloc, 0\)\), new blocks from \[\(malloc, 1\)\]"),
            "moves_block_is_size": (stated(second=moves("1"), **with_own), r"takes the old block from x1 and the new size from \[x1\]: the block must stand in one of x0 to x7, and in no register of the size"),
            "moves_block_in_x8": (stated(second=moves("8"), **with_own), r"takes the old block from x8 and the new size from \[x1\]"),
            "moves_zeros": (stated(second=moves(zeros="true"), **with_own), r"says `\.moves`, and that the new block holds zeros"),
            "moves_may_end": (stated(second=moves(ends=" true"), **with_own), r"says `\.moves`, and that it may end the program \(`mayEnd`\)\. Both together are not opened yet"),
            "moves_align_of_c": (stated(second=moves(align=".c"), **with_own), r"must say `\.every a`"),
            "moves_other_size": (stated(second=moves(outside=".system (.moves 0 (.reg 2) (.every 16))"), **with_own), r"`outside` of malloc in .* must be `\.system \(\.moves \.\.\.\)` with the same block, the same size"),
            "moves_other_block": (stated(second=moves(outside=".system (.moves 2 (.reg 1) (.every 16))"), **with_own), r"`outside` of malloc in .* must be `\.system \(\.moves \.\.\.\)` with the same block"),
            "moves_outside_gives": (stated(second=moves(outside=".system (.gives (.reg 1) (.every 16))"), **with_own), r"`outside` of malloc in .* must be `\.system \(\.moves \.\.\.\)`"),
            "own_takes": (stated(second={"says": ".library (.allocator (.takes 0) false)", "outside": ".system (.takes 0)"}, **with_own), r"must say `\.gives`"),
            "own_align_of_c": (stated(second=own(align=".c"), **with_own), r"must say `\.every a`"),
            "own_align_32": (stated(second=own(align=".every 32"), **with_own), r"says `\.every 32`: only 1, 2, 4, 8 and 16"),
            "own_x8": (stated(second=own(".reg 8"), **with_own), r"these must be different registers of x0 to x7"),
            "own_16_bits": (stated(second=own(".reg 0 16"), **with_own), r"with 32 or 64 bits each"),
            "own_square": (stated(second=own(".times 1 1"), **with_own), r"these must be different registers"),
        },
        ("strlen", "", "memcpy", "exit"): {
            "own_and_exit": (stated(second=own(), header=told | leaves, **with_own), r"^accepted: .*exits \[\(quit, \[\]\)\].*, own allocator "),
            "moves_and_exit": (stated(second=moves(), header=leaves, **with_own), r"malloc hands out new blocks, and the header names exits\. Then `listed` in the header of \S+ must name it, too: number 1\. "),
            "moves_and_exit_listed": (stated(second=moves(), header=told | leaves, **with_own), rf"^accepted: .*exits \[\(quit, \[\]\)\].*, own allocator \[{own_moves('malloc')}\]"),
            "moves_handed_and_exit": (stated(second=moves(), header=told | leaves, handed=handed, **with_own), r"^accepted: .*exits \[\(quit, \[\]\)\].*, handed \[\(x0, 0\)\], taken by \(some \(malloc, 0\)\)"),
            "moves_handed_and_exit_not_listed": (stated(second=moves(), header=leaves, handed=handed, **with_own), r"malloc hands out new blocks, and the header names exits\. Then `listed` in the header of \S+ must name it, too: number 1\. "),
            "moves_handed_from_and_exit": (stated(second=moves(), header=told | leaves, handed=" (handed := handedFrom header_NAME [.at_ (.reg 0) 0])", **with_own), r"with `handedFrom` or `handedUnless`, and the header names exits\. Beside an exit this check supports only `handedAt`"),
            "own_handed_and_exit": (stated(second=own(), header=told | leaves, handed=handed, **with_own), r"`handed` in \S+ names blocks that the caller hands over, and the header names exits\. This check doesn't support both together yet"),
        },
        ("", "", "memcpy", "exit"): {
            "moves_takes_and_exit": (stated(first=taker, second=moves(), header=told | leaves, models=any_), rf"^accepted: .*exits \[\(quit, \[\]\)\].*, own allocator \[{own_moves('malloc')}\], .*taken by \(some \(strlen, 0\)\)"),
            "moves_takes_handed_and_exit": (stated(first=taker, second=moves(), header=told | leaves, models=any_, handed=handed), r"`handed` in \S+ names blocks that the caller hands over, and the header names exits\. This check doesn't support both together yet"),
        },
        ("", "", "memcpy"): {
            "own_with_a_taker": (stated(first={"says": f".described {described}", "outside": ".system (.takes 0)"}, second=own(), models=any_), own_new("0", "64", 16, "false", r", taken by \(some \(strlen, 0\)\)$")),
            "two_own": (stated(first=own(), second=own()), r"strlen and malloc are both allocators of the program's own that hand out a new block"),
            "two_moves": (stated(first=moves(), second=moves()), r"strlen and malloc are both allocators of the program's own that move a block"),
            "gives_and_moves": (stated(first=own(), second=moves()), rf"^accepted: .*, new blocks from \[\(strlen, 0\), \(malloc, 1\)\], own allocator \[{own_gives('strlen')},{own_moves('malloc')}\], .*taken by none$"),
            "moves_and_takes": (stated(first=taker, second=moves(), models=any_), rf"^accepted: .*, own allocator \[{own_moves('malloc')}\], .*taken by \(some \(strlen, 0\)\)$"),
        },
        ("", "", ""): {
            "all_three": (stated(first=own(), second=moves(), third=taker, models="((), (), (fun _ _ _ => True), ())", **all_own), rf"^accepted: .*, own allocator \[{own_gives('strlen')},{own_moves('malloc')}\], .*taken by \(some \(memcpy, 0\)\)$"),
            "all_three_handed": (stated(first=own(), second=moves(), third=taker, models="((), (), (fun _ _ _ => True), ())", handed=handed, **all_own), r"^accepted: .*, handed \[\(x0, 0\)\], taken by \(some \(memcpy, 0\)\)"),
            "moves_and_two_takers": (stated(first=taker, second=moves(), third=taker, models="((fun _ _ _ => True), (), (fun _ _ _ => True), ())", handed=handed, **all_own), r"strlen and memcpy both take blocks back"),
            "two_moves_and_gives": (stated(first=moves(), second=moves(), third=own(), **all_own), r"strlen and malloc are both allocators of the program's own that move a block"),
        },
        ("free", "", "memcpy"): {
            "own_with_free": (stated(second=own(), contracts=("free", "", "memcpy")), r"malloc is an allocator of the program's own, and free belongs to the C library"),
            "moves_with_free": (stated(second=moves(), contracts=("free", "", "memcpy")), r"malloc is an allocator of the program's own, and free belongs to the C library"),
        },
        ("free", "", ""): {
            "dealing_beside_two_takers": (stated(second={"says": f".described {described}", "outside": ".system (.takes 0)"}, third={"says": f".dealing {described} []", "outside": ".system (.told [] 16)"}, contracts=("free", "", ""),
                                                 models="((), (fun _ _ _ => True), (fun _ _ _ _ => True), ())"), r"free and malloc both take back the block in a register\. Beside a function with `\.dealing` only one such function is supported"),
        },
        ("calloc", "", "memcpy"): {
            "own_with_calloc": (stated(second=own(), contracts=("calloc", "", "memcpy")), r"malloc is an allocator of the program's own, and calloc belongs to the C library"),
            "moves_with_calloc": (stated(second=moves(), contracts=("calloc", "", "memcpy")), r"malloc is an allocator of the program's own, and calloc belongs to the C library"),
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
    away = [{"name": "quit", "start": next(x["start"] for x in functions if x["name"] == "malloc") + QUIT, "trap": False}]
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
        if "jump" in contracts:
            told = [x | ({"calls": [], "jumps": x["calls"]} if x["contract"] == "realloc" else {}) for x in told]
        status, said = tricks_common.ask(command, folder, "--joint-forms", ["OpenDoor.copy_text", "OpenDoor.trials"], "OpenDoor.copy_text.code", "",
                                 joint.facts(None, False, {}, told, False, joint.registers(codes), codes=codes, exits=away if "exit" in contracts else ()), *(f"OpenDoor.trials.try_{name}" for name in group))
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
