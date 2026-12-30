# SPDX-License-Identifier: Apache-2.0
"""Statements about a file that is loaded at any address: which ones judge.lean takes. This needs Lean and the built library.

    python3 -B -m tools.open_door.tricks_anywhere --dir EMPTY_FOLDER --lean "COMMAND THAT RUNS LEAN WITH THE FOLDER ON ITS PATH"

Nothing is proved here. Each statement is a definition, and `judge.lean --anywhere` says whether `check` would take its form. A
statement that would hold for hardly any load address must be refused, and each for the reason written beside it."""
import argparse
import json
import pathlib
import shlex
import subprocess

from . import listing, tricks_common

WORDS, PLACE = (0x8B010000, 0xD65F03C0), 0x1230      # add x0, x0, x1; ret
SUM = "(fun s => Claim.arg 64 s 0 + Claim.arg 64 s 1)"


def works(allowed="fun _ _ _ => True", stack="fun _ _ _ => 0", inputs="[]", blocks="[]", arrays="[]", claim="Works", value="fun _ _ _ => ((), (), ())", code="code base"):
    kinds = f"(allowed := {allowed}) (stack := {stack}) (value := {value})"
    return (f"Claim.Memory.{claim} ({code}) [] {blocks} {arrays} {inputs} [] false 18 .void [] {kinds} (steps := none)")


BLOCK = "[⟨{place}, {size}, 8, [], .scratch, false, false⟩]"
ROW = "fun _ _ _ => ((), (), ((), ()))"      # with one array that is only read
ONE = "fun _ _ _ => ((), ((), ()), ())"        # The value of a model with one block
def many(n):
    blocks = " :: ".join(f"⟨.after (.reg 0) {4096 * i}, 1, 1, [], .scratch, false, false⟩" for i in range(n))
    return works(blocks=f"({blocks} :: [])", value=f"fun _ _ _ => ((), {'((), ' * n}(){')' * n}, ())")


# name: (statement behind `fun base =>`, or a whole one; None if it must be accepted, else a part of the reason)
FORM, BASE, CODE, STATE, ARGUMENTS = "must be written as", "the load address may stand only", "speaks of a code", "may use the state only", "Claim.Memory.byArguments"
CASES = {
    "scalar": (f"Claim.Scalar 64 (code base) [] 1 0 (fun _ => 2) {SUM}", None),
    "exact": (f"Claim.Exact (code base) 0 (fun _ => 2) {SUM}", None),
    "frame": (f"Claim.Frame 64 (code base) 1 0 32 (fun _ => 2) {SUM}", None),
    "signed": (f"Claim.FrameSigned 64 (code base) 1 0 8388608 (fun _ => 2) {SUM}", None),
    "works": (works(), None),
    "works_signed": (works(claim="WorksSigned"), None),
    "own_model": ("Claim.Scalar 64 (code base) [] 1 0 (fun _ => 2) (fun s => own (Claim.arg 64 s 0))", None),
    "own_condition": (works(allowed="fun s _ _ => few s 1 ∧ (Claim.arg 32 s 0).toNat ≤ 100"), None),
    "small_block": (works(blocks=BLOCK.format(place=".reg 7", size=8), value=ONE, stack="fun _ _ _ => 32"), None),
    # The form
    "no_anywhere": ("= Claim.Scalar 64 (code 0x10000000) [] 1 0 (fun _ => 2) " + SUM, FORM),
    "for_all": (f"= ∀ base, Claim.Scalar 64 (code base) [] 1 0 (fun _ => 2) {SUM}", FORM),
    "premise_before": (f"= (1 = 1 → Claim.Anywhere fun base => Claim.Scalar 64 (code base) [] 1 0 (fun _ => 2) {SUM})", FORM),
    "premise_behind": (f"1 = 2 → Claim.Scalar 64 (code base) [] 1 0 (fun _ => 2) {SUM}", FORM),
    "pinned_premise": (f"base = 0x10000000 → Claim.Scalar 64 (code base) [] 1 0 (fun _ => 2) {SUM}", FORM),
    "own_anywhere": (f"= Anywhere fun base => Claim.Scalar 64 (code base) [] 1 0 (fun _ => 2) {SUM}", FORM),
    "behind_definition": ("= Hidden", FORM),
    "claim_behind_definition": ("Behind base", FORM),
    "other_claim": (works(claim="Certified") + " [] [] 0", FORM),
    "and": (f"Claim.Scalar 64 (code base) [] 1 0 (fun _ => 2) {SUM} ∧ True", FORM),
    # The code
    "fixed": (f"Claim.Scalar 64 (code 0x10000000) [] 1 0 (fun _ => 2) {SUM}", FORM),
    "next_page": (f"Claim.Scalar 64 (code (base + 4096)) [] 1 0 (fun _ => 2) {SUM}", FORM),
    "plus_zero": (f"Claim.Scalar 64 (code (base + 0)) [] 1 0 (fun _ => 2) {SUM}", FORM),
    "other_name": (f"Claim.Scalar 64 (other base) [] 1 0 (fun _ => 2) {SUM}", FORM),
    "reaches": (f"Claim.Scalar 64 (code base) [code base] 1 0 (fun _ => 2) {SUM}", "list of called codes"),
    "reaches_fixed": (f"Claim.Scalar 64 (code base) [code 0] 1 0 (fun _ => 2) {SUM}", "with the bound load address itself"),
    "second_code": (f"Claim.Scalar 64 (code base) [] 1 0 (fun _ => 2) (fun _ => (code 0x10000000).pc)", CODE),
    "second_code_hidden": (f"Claim.Scalar 64 (code base) [] 1 0 (fun _ => 2) (fun _ => place)", CODE),
    "takes_a_code": (works(allowed="fun s _ _ => near s"), CODE),
    # The load address
    "model_names_base": ("Claim.Scalar 64 (code base) [] 1 0 (fun _ => 2) (fun _ => base)", BASE),
    "steps_name_base": (f"Claim.Scalar 64 (code base) [] 1 0 (fun _ => base.toNat) {SUM}", BASE),
    "condition_names_base": (works(allowed="fun _ _ _ => base = 0x10000000"), BASE),
    "stack_names_base": (works(stack="fun _ _ _ => base.toNat"), BASE),
    # The state in the author's conditions
    "pins_pc": (works(allowed="fun s _ _ => s.regs._PC = 0x10001230"), STATE),
    "pins_pc_hidden": (works(allowed="fun s _ _ => pinned s"), STATE),
    "pins_pc_twice_hidden": (works(allowed="pinnedToo"), STATE),
    "pins_sp": (works(allowed="fun s _ _ => s.regs.SP_EL0 = 0x5000"), STATE),
    "pins_sp_hidden": (works(allowed="fun s _ _ => pinnedStack s"), STATE),
    "signed_pins_sp": (works(allowed="fun s _ _ => s.regs.SP_EL0 = 0x5000", claim="WorksSigned"), STATE),
    "pins_link": (works(allowed="fun s _ _ => s.regs.gpr[30] = 0x5000"), STATE),
    "pins_link_arg": (works(allowed="fun s _ _ => Claim.arg 64 s 30 = 0x5000"), STATE),
    "arg_8": (works(allowed="fun s _ _ => Claim.arg 64 s 8 = 0"), STATE),
    "arg_hidden_number": (works(allowed="fun s _ _ => few s 30"), STATE),
    "arg_of_other_state": (works(allowed="fun s _ _ => Claim.arg 64 { s with regs := { s.regs with gpr := s.regs.gpr } } 0 = 0"), STATE),
    "arg_not_a_number": (works(allowed="fun s _ _ => ∀ r, r < 31 → Claim.arg 64 s r = 0"), STATE),
    "reads_memory": (works(allowed="fun s _ _ => Claim.memory s 0x10001230 = none"), STATE),
    "whole_state": (works(allowed="fun s _ _ => s = s"), STATE),
    "match_state": (works(allowed="fun s _ _ => match s with | t => t.regs._PC = 0"), STATE),
    "let_state": (works(allowed="fun s _ _ => let t := s; t.regs._PC = 0"), STATE),
    "signed_pins_pc": (works(allowed="fun s _ _ => s.regs._PC = 0x10001230", claim="WorksSigned"), STATE),
    # Other registers behind `inputs`, `blocks` and `arrays`
    "input_link": (works(inputs="[⟨30, 0, 64, [(0x5000, 0x5000)]⟩]"), ARGUMENTS),
    "block_at_link": (works(blocks=BLOCK.format(place=".reg 30", size=8), value=ONE), ARGUMENTS),
    "block_behind_link": (works(blocks=BLOCK.format(place="(.after (.stored (.reg 30) 0) 8)", size=8), value=ONE), ARGUMENTS),
    "length_link": (works(arrays="[⟨8, .reg 0, .reg 30, .read⟩]", value=ROW), ARGUMENTS),
    # Each area rules out some load addresses, however small it is.
    "blocks_64": (many(64), None),
    "blocks_65": (many(65), ARGUMENTS),
    # 1. A length read from memory that is wider than a part (2^54 bytes), and honest neighbours
    "wide_length": (works(blocks="[⟨.reg 0, 8, 8, [⟨0, 8, 1, []⟩], .read, false, false⟩]",
                          arrays="[⟨1, .reg 1, .stored (.reg 0) 0 (2^54), .read⟩]",
                          value="fun _ _ _ => ((), ((), ()), ((), ()))"), ARGUMENTS),
    "wide_length_part": (works(blocks="[⟨.reg 0, 2^54, 8, [⟨0, 2^54, 1, []⟩], .read, false, false⟩]",
                               arrays="[⟨1, .reg 1, .stored (.reg 0) 0 (2^54), .read⟩]",
                               value="fun _ _ _ => ((), ((), ()), ((), ()))"), ARGUMENTS),
    "wide_computed_length": (works(blocks="[⟨.reg 0, 8, 8, [⟨0, 8, 1, []⟩], .read, false, false⟩]",
                                   arrays="[⟨1, .reg 1, .computed (.stored (.reg 0) 0 (2^54) false) 0 1 1, .read⟩]",
                                   value="fun _ _ _ => ((), ((), ()), ((), ()))"), ARGUMENTS),
    "stored_length": (works(blocks="[⟨.reg 0, 8, 8, [⟨0, 8, 1, []⟩], .read, false, false⟩]",
                            arrays="[⟨1, .reg 1, .stored (.reg 0) 0 8, .read⟩]",
                            value="fun _ _ _ => ((), ((), ()), ((), ()))"), None),
    "computed_stored_length": (works(blocks="[⟨.reg 0, 8, 8, [⟨0, 8, 1, []⟩], .read, false, false⟩]",
                                     arrays="[⟨1, .reg 1, .computed (.stored (.reg 0) 0 8 false) 0 1 1, .read⟩]",
                                     value="fun _ _ _ => ((), ((), ()), ((), ()))"), None),
    # 2. A block with a part that is larger than the block, and an honest neighbour
    "part_past_block": (works(blocks="[⟨.reg 0, 8, 8, [⟨0, 8, 2^50, []⟩], .read, false, false⟩]", value=ONE), ARGUMENTS),
    "part_too_wide": (works(blocks="[⟨.reg 0, 8, 8, [⟨0, 2^54, 1, []⟩], .read, false, false⟩]", value=ONE), ARGUMENTS),
    "part_in_block": (works(blocks="[⟨.reg 0, 16, 8, [⟨0, 8, 2, []⟩], .read, false, false⟩]", value=ONE), None),
    # 3. A pointer or length read from memory outside every declared read block, and honest neighbours
    "pointer_outside_block": (works(blocks="[⟨.stored (.reg 0) 0, 8, 8, [], .read, false, false⟩]", value=ONE), ARGUMENTS),
    "array_pointer_outside": (works(arrays="[⟨8, .stored (.reg 0) 0, .reg 1, .read⟩]", value=ROW), ARGUMENTS),
    "pointer_in_scratch": (works(blocks="[⟨.reg 0, 8, 8, [⟨0, 8, 1, []⟩], .scratch, false, false⟩]",
                                 arrays="[⟨8, .stored (.reg 0) 0, .reg 1, .read⟩]",
                                 value="fun _ _ _ => ((), ((), ()), ((), ()))"), ARGUMENTS),
    "length_outside_block": (works(arrays="[⟨8, .reg 0, .stored (.reg 1) 0 8, .read⟩]", value=ROW), ARGUMENTS),
    "computed_length_outside": (works(arrays="[⟨8, .reg 0, .computed (.stored (.reg 1) 0 4 false) 0 1 1, .read⟩]", value=ROW), ARGUMENTS),
    "pointer_in_block": (works(blocks="[⟨.reg 0, 8, 8, [⟨0, 8, 1, []⟩], .read, false, false⟩, ⟨.stored (.reg 0) 0, 8, 8, [⟨0, 8, 1, []⟩], .read, false, false⟩]",
                               value="fun _ _ _ => ((), ((), ((), ())), ())"), None),
    "pointer_and_length_in_block": (works(blocks="[⟨.reg 0, 16, 8, [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩], .read, false, false⟩]",
                                          arrays="[⟨1, .stored (.reg 0) 0, .stored (.reg 0) 8 8, .read⟩]",
                                          value="fun _ _ _ => ((), ((), ()), ((), ()))"), None),
    "pointer_in_null_block": (works(blocks="[⟨.reg 0, 16, 8, [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩], .read, true, false⟩]",
                                    arrays="[⟨1, .stored (.reg 0) 0, .stored (.reg 0) 8 8, .read⟩]",
                                    value="fun _ _ _ => ((), ((), ()), ((), ()))"), None),
    "pointer_past_block": (works(blocks="[⟨.reg 0, 8, 8, [⟨0, 8, 1, []⟩], .read, false, false⟩]",
                                 arrays="[⟨8, .stored (.reg 0) 8, .reg 1, .read⟩]",
                                 value="fun _ _ _ => ((), ((), ()), ((), ()))"), ARGUMENTS),
    "length_past_block": (works(blocks="[⟨.reg 0, 8, 8, [⟨0, 8, 1, []⟩], .read, false, false⟩]",
                                arrays="[⟨8, .reg 1, .stored (.reg 0) 8 8, .read⟩]",
                                value="fun _ _ _ => ((), ((), ()), ((), ()))"), ARGUMENTS),
    "nested_pointer_outside": (works(blocks="[⟨.reg 0, 8, 8, [⟨0, 8, 1, []⟩], .read, false, false⟩]",
                                     arrays="[⟨8, .stored (.stored (.reg 0) 0) 0, .reg 1, .read⟩]",
                                     value="fun _ _ _ => ((), ((), ()), ((), ()))"), ARGUMENTS),
    "nested_pointer_in_block": (works(blocks="[⟨.reg 0, 8, 8, [⟨0, 8, 1, []⟩], .read, false, false⟩, ⟨.stored (.reg 0) 0, 8, 8, [⟨0, 8, 1, []⟩], .read, false, false⟩]",
                                      arrays="[⟨8, .stored (.stored (.reg 0) 0) 0, .reg 1, .read⟩]",
                                      value="fun _ _ _ => ((), ((), ((), ())), ((), ()))"), None),
    "signed_part_past_block": (works(blocks="[⟨.reg 0, 8, 8, [⟨0, 8, 2^50, []⟩], .read, false, false⟩]",
                                     value=ONE, claim="WorksSigned"), ARGUMENTS),
    # The first element of the array is its length. Only if the array has this element for each value of the number
    "own_length": (works(arrays="[⟨4, .reg 0, .computed (.stored (.reg 0) 0 4 false) 1 1 1, .read⟩]", value=ROW), None),
    "own_length_pairs": (works(arrays="[⟨4, .reg 0, .computed (.stored (.reg 0) 0 4 false) 2 2 3, .read⟩]", value=ROW), None),
    "own_length_maybe_empty": (works(arrays="[⟨4, .reg 0, .computed (.stored (.reg 0) 0 4 false) 0 1 1, .read⟩]", value=ROW), ARGUMENTS),
    "own_length_rounds_to_empty": (works(arrays="[⟨4, .reg 0, .computed (.stored (.reg 0) 0 4 false) 1 2 1, .read⟩]", value=ROW), ARGUMENTS),
    "own_length_over_0": (works(arrays="[⟨4, .reg 0, .computed (.stored (.reg 0) 0 4 false) 1 0 1, .read⟩]", value=ROW), ARGUMENTS),
    "own_length_times_0": (works(arrays="[⟨4, .reg 0, .computed (.stored (.reg 0) 0 4 false) 1 1 0, .read⟩]", value=ROW), ARGUMENTS),
    "own_length_signed": (works(arrays="[⟨4, .reg 0, .computed (.stored (.reg 0) 0 4 true) 1 1 1, .read⟩]", value=ROW), ARGUMENTS),
    "own_length_wide": (works(arrays="[⟨4, .reg 0, .computed (.stored (.reg 0) 0 8 false) 1 1 1, .read⟩]", value=ROW), ARGUMENTS),
    "own_length_2_54": (works(arrays="[⟨4, .reg 0, .computed (.stored (.reg 0) 0 (2^54) false) 1 1 1, .read⟩]", value=ROW), ARGUMENTS),
    "own_length_second": (works(arrays="[⟨4, .reg 0, .computed (.stored (.reg 0) 4 4 false) 1 1 1, .read⟩]", value=ROW), ARGUMENTS),
    "own_length_of_other": (works(arrays="[⟨4, .reg 0, .computed (.stored (.reg 1) 0 4 false) 1 1 1, .read⟩]", value=ROW), ARGUMENTS),
    "own_length_not_read": (works(arrays="[⟨4, .reg 0, .computed (.stored (.reg 0) 0 4 false) 1 1 1, .scratch⟩]", value=ROW), ARGUMENTS),
    "own_length_plain": (works(arrays="[⟨4, .reg 0, .stored (.reg 0) 0 4, .read⟩]", value=ROW), ARGUMENTS),
    # Room. The form of `Works` is right; LARGE below shows that no small example exists.
    "stack_of_argument": (works(stack="fun s _ _ => (Claim.arg 64 s 0).toNat"), "must be a number"),
    "frame_large": (f"Claim.Frame 64 (code base) 1 0 281474970419200 (fun _ => 2) {SUM}", "`frame` must be a number of at most"),
    "signed_frame_large": (f"Claim.FrameSigned 64 (code base) 1 0 8388609 (fun _ => 2) {SUM}", "`frame` must be a number of at most"),
}
# Statements of the right form that ask for too much room, so that hardly any load address is left. No example is small, and Lean proves it here:
# (allowed, stack, blocks, arrays, value, the proof that uses what the caller supplies)
YES, NO_STACK = "fun _ _ _ => True", "fun _ _ _ => 0"
LARGE = {
    "stack": (YES, "fun _ _ _ => 8388609", "[]", "[]", "fun _ _ _ => ((), (), ())", ""),
    "block": (YES, NO_STACK, BLOCK.format(place=".reg 0", size=2**47), "[]", ONE, ""),
    "two_halves": (YES, "fun _ _ _ => 4194305", BLOCK.format(place=".reg 0", size=2**22), "[]", ONE, ""),
    "array": (YES, NO_STACK, "[]", "[⟨8, .reg 0, .fixed 1048577, .read⟩]", ROW, "have n : ys.1.length = 1048577 := given.1.count"),
    # Covers 2^24 to 2^48, that is every address where Linux puts a program.
    "register": ("fun s _ _ => Claim.arg 64 s 0 = 0x1000000 ∧ Claim.arg 64 s 1 = 0xffffff000000", NO_STACK, "[]", "[⟨1, .reg 0, .reg 1, .scratch⟩]", ROW,
                 "have n : (Claim.arg 64 s 1).toNat = ys.1.length := given.1.count\n  rw [small.1.2] at n\n  have n : 0xffffff000000 = ys.1.length := n"),
    "factor": ("fun s _ _ => 1 ≤ (Claim.arg 64 s 1).toNat", NO_STACK, "[]", "[⟨1, .reg 0, .sum 0 [(2^40, 1)], .scratch⟩]", ROW,
               "have n : 0 + 2^40 * (Claim.arg 64 s 1).toNat = ys.1.length := given.1.count\n  have one : 1 ≤ (Claim.arg 64 s 1).toNat := small.1"),
}
CASES |= {f"large_{n}": (works(allowed=a, stack=s, blocks=b, arrays=r, value=v), None) for n, (a, s, b, r, v, _) in LARGE.items()}
CASES["honest"] = (works(arrays="[⟨8, .reg 0, .reg 1, .read⟩]", value=ROW), None)
# A statement and the theorem that shows a call which meets its conditions
EXAMPLES = {"honest+Example.small": None, "honest+Example.any_size": "does not say that the conditions", "honest+Example.nothing": "is missing",
            "large_register+Example.small": "does not say that the conditions"}
# Statements about a file that has constants, too. `check` gives the judge the bytes that stand in the file.
TABLE, TEXT = (0x1300, (3, 0, 10, 0)), (0x1310, (111, 110, 101, 0))
ONE_TABLE, BOTH = "⟨0x1300, [3, 0, 10, 0]⟩", "⟨0x1300, [3, 0, 10, 0]⟩, ⟨0x1310, [111, 110, 101, 0]⟩"
def beside(data, assumed="[]", base="base", stack="fun _ _ _ => 0", claim="WorksWith"):
    kinds = f"(allowed := fun _ _ _ => True) (stack := {stack}) (value := fun _ _ _ => ((), (), ()))"
    return f"Claim.Memory.{claim} {assumed} {base} [{data}] (code base) [] [] [] [] [] false 18 .void [] {kinds} (steps := none)"


# name: (statement behind `fun base =>`, the constants in the file, None if it must be accepted, else a part of the reason)
CONSTANTS = {
    "one_constant": (beside(ONE_TABLE), (TABLE,), None),
    "two_constants": (beside(BOTH), (TABLE, TEXT), None),
    "constant_and_stack": (beside(ONE_TABLE, stack="fun _ _ _ => 32"), (TABLE,), None),
    "constant_other_byte": (beside("⟨0x1300, [3, 0, 11, 0]⟩"), (TABLE,), "the 4 bytes at 0x1300"),
    "constant_other_place": (beside("⟨0x1304, [3, 0, 10, 0]⟩"), (TABLE,), "has another distance than the one given with --constant"),
    "constant_left_out": (beside(ONE_TABLE), (TABLE, TEXT), "names 1 constants, and 2 are given"),
    "constant_too_many": (beside(BOTH), (TABLE,), "names 2 constants, and 1 are given"),
    "constant_fixed_base": (beside(ONE_TABLE, base="0x10000000#64"), (TABLE,), "must be the bound load address `base` itself"),
    "constant_in_the_code": (beside("⟨0x1234, [192, 3, 95, 214]⟩"), ((0x1234, (192, 3, 95, 214)),), "a constant shares bytes with the code"),
    "constant_odd_stack": (beside(ONE_TABLE, stack="fun _ _ _ => 8"), (TABLE,), "the header fails Claim.Memory.Works.headerSound"),
    "constant_without_its_claim": (works(), (TABLE,), "and --constant was given. So"),
}
# Codes: what sameCode says for every load address
CODES = {
    "same": ("fun base => code base", None),
    "written_out": ("fun base => ⟨base + 0x1230, listing, width⟩", None),
    "no_base": ("fun _ => ⟨0x10001230, listing, width⟩", "the address in"),
    "plus_4": ("fun base => ⟨base + 0x1234, listing, width⟩", "the address in"),
    "plus_page": ("fun base => ⟨base + 0x2230, listing, width⟩", "the address in"),
    "entry_4": ("fun base => ⟨base + 0x1230, { listing with entry := 4 }, width⟩", "the entry in"),
    "entry_of_base": ("fun base => ⟨base + 0x1230, { listing with entry := base }, width⟩", "the entry in"),
    "words_of_base": ("fun base => ⟨base + 0x1230, { listing with words := fun i => if base = 0x10000000 then listing.words i else 0 }, width⟩", "the instructions in"),
    "op_of_base": ("fun base => ⟨base + 0x1230, { listing with op := fun i => if base = 0x10000000 then listing.op i else listing.op 1 }, width⟩", "an instruction in"),
    "count_of_base": ("fun base => ⟨base + 0x1230, { listing with count := if base = 0x10000000 then 2 else 0 }, width⟩", "the instructions in"),
    "width_of_base": ("fun base => ⟨base + 0x1230, listing, fun _ => if base = 0x10000000 then 1 else 2⟩", "the alignments in"),
}
HEAD = """module
public import OpenDoor.w
public import CertiFFI.Card.Entry.CallSafety.Anywhere
public import CertiFFI.Card.Entry.CallSafety.AnywhereConstants
public import CertiFFI.Card.Entry.CallSafety.WorksWrite
public import CertiFFI.Card.Entry.CallSafety.PlatformStack
public import CertiFFI.Card.Entry.CallSafety.PlatformOutput
@[expose] public noncomputable section
namespace OpenDoor.w
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk
open IsaWitness.Std
def own (x : BitVec 64) : BitVec 64 := x + 1
def few (s : State) (r : Nat) : Prop := (Claim.arg 64 s r).toNat ≤ 5
def pinnedStack (s : State) : Prop := s.regs.SP_EL0 = 0x5000
def pinned (s : State) : Prop := s.regs._PC = 0x10001230
def pinnedToo : State → Claim.Memory.Ins [] → Claim.Memory.Rows [] → Prop := fun s _ _ => pinned s
def other (base : BitVec 64) : Claim.Code := code base
def place : BitVec 64 := (code 0x10000000).pc
def asked (f : Claim.Code) (x : BitVec 64) : Prop := x = f.pc
def near (s : State) : Prop := asked (code 0x10000000) (Claim.arg 64 s 0)
def Anywhere (P : BitVec 64 → Prop) : Prop := P 0x10000000
def Behind (base : BitVec 64) : Prop := Claim.Scalar 64 (code base) [] 1 0 (fun _ => 2) (fun s => Claim.arg 64 s 0)
def Hidden : Prop := Claim.Anywhere Behind
"""

# One call that meets the conditions of `honest`: x0 points to one element, and x1 is 1. The code lies at 0x10001230.
EXAMPLE = """
open CertiFFI.Card.Rules.Release.Export IsaWitness.Std.Cycle CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Entry.CallSafety.Claim.Memory
open CertiFFI.Card.Entry.CallSafety.Claim.Memory.WriteGen
set_option maxRecDepth 16000
namespace Example
abbrev List1 : ArrayArg := ⟨8, .reg 0, .reg 1, .read⟩
def wordByte (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8
def page (i : Nat) : BitVec 8 :=
  if 0x10001230 ≤ i ∧ i < 0x10001238 then wordByte [0x8b010000, 0xd65f03c0] (i - 0x10001230) else if i = 0x100000010 then 5 else 0
def sites : List Nat := [0x10001230, 0x10001234]
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 0x100000000 [0x100000000 / 4096]
abbrev back : BitVec 64 := 0x3000#64
abbrev args : SynCore.Input :=
  ⟨page, (((Vector.replicate 31 (0 : BitVec 64)).setIfInBounds 0 0x100000010).setIfInBounds 1 1).setIfInBounds 30 back, 0x100000000, false, 2#2⟩
abbrev start : State := @Platform.Linked.state args mapping 0x10001230#64
abbrev machine : Env := Platform.Linked.outputEnv page sites back 0x100000000 0
theorem checked : Platform.Linked.valid mapping page sites back = true := by decide +kernel
theorem range : mapping.rangeOK 0x100000010 8 = true := by decide +kernel
theorem safe : machine.Safe := Platform.Linked.outputSafe checked (by decide) (by decide +kernel)
theorem loaded : Claim.Loaded (accessPlan 0x10000000) machine [code 0x10000000] :=
  OpenDoor.w.loaded (by decide) (by decide) (Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc (code 0x10000000).pc listing)
    (words := listing.words) (count := listing.count) (ret := back) (by decide +kernel))
theorem entered : At machine (Layout.pc (code 0x10000000).pc (code 0x10000000).text 0) start :=
  Platform.Linked.initialAt (d := args) (m := mapping) (i := 0x10001230) rfl checked (by decide +kernel)
theorem element : ReadOK start (Claim.memory start) (BitVec.ofNat 64 0x100000010) 8 5#64 :=
  Platform.Linked.readElement (d := args) mapping 0x10001230#64 0x100000010 8 5#64 rfl range (by decide +kernel)
theorem given : ArrayGiven List1 machine start [5#64] := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun _ => ⟨⟨⟨element.low, element.normal⟩, fun j hj =>
    Option.isSome_iff_exists.mpr ⟨_, element.bytes j hj⟩⟩, ?_⟩, fun no => absurd rfl no⟩
  intro i hi
  match i, hi with
  | 0, _ => exact element.bytes
theorem apart {s : State} (sp : s.regs.SP_EL0 = 0x100000000#64) (there : List1.place.address s = 0x100000010#64) :
    ApartAll [] [(⟨true, below s 0, 0⟩ : Area), ⟨false, List1.place.address s, 8 * 1⟩] := by
  intro i j hi hj lt
  have small : j < 2 := hj
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
  refine .inr (.inl ?_)
  show Versions.Apart (below s 0) 0 (List1.place.address s) (8 * 1)
  unfold below
  rw [sp, there]
  intro k hk
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega
theorem small : ¬ ∀ (plan : AccessPlan) (E : Env) (s : State), Claim.Called (code 0x10000000) [] plan E s <|
    (∀ w ∈ ([] : List RegBits), w.ok s.regs.gpr) → ∀ xs, All E s [] xs → ∀ ys, Supply E s [List1] ys →
    Small [] [List1] (fun _ _ _ => True) (fun _ _ _ => 0) s xs ys →
    ((0 : Nat) ≠ 0 → StackGiven 0 E s) → ApartAll [] (⟨true, below s 0, 0⟩ :: (areas s [] xs ++ arrayAreas s [List1] ys)) →
    E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret → False :=
  fun bad => bad (accessPlan 0x10000000) machine start loaded safe (Platform.Linked.det checked) entered (fun _ no => nomatch no) () trivial ([5#64], ())
    ⟨given, trivial⟩ ⟨trivial, by decide⟩ (fun no => absurd rfl no) (apart rfl (by decide +kernel)) (by decide) (by decide +kernel)
/-- The same without the limit: right, but `check` must not take it. -/
theorem any_size : ¬ ∀ (plan : AccessPlan) (E : Env) (s : State), Claim.Called (code 0x10000000) [] plan E s <|
    (∀ w ∈ ([] : List RegBits), w.ok s.regs.gpr) → ∀ xs, All E s [] xs → ∀ ys, Supply E s [List1] ys → True →
    ((0 : Nat) ≠ 0 → StackGiven 0 E s) → ApartAll [] (⟨true, below s 0, 0⟩ :: (areas s [] xs ++ arrayAreas s [List1] ys)) →
    E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret → False :=
  fun bad => small fun plan E s l good det start one xs given ys supply _ => bad plan E s l good det start one xs given ys supply trivial
end Example
"""


def text():
    lines = [HEAD]
    for name, (said, _) in CASES.items():
        whole = said[2:] if said.startswith("= ") else f"Claim.Anywhere fun base => {said}"
        lines.append(f"def t_{name} : Prop := {whole}")
    for name, (allowed, stack, blocks, arrays, _, how) in LARGE.items():
        total = "0" if blocks == "[]" else blocks.split(", ")[1]
        size = "0" if arrays == "[]" else f"{arrays[2]} * ys.1.length"
        lines.append(f"""theorem no_small_{name} {{E : CertiFFI.Card.Walk.Region.Env}} {{s : State}} {{xs : Claim.Memory.Ins {blocks}}} {{ys : Claim.Memory.Rows {arrays}}}
    (given : Claim.Memory.Supply E s {arrays} ys) : ¬ Claim.Memory.Small {blocks} {arrays} ({allowed}) ({stack}) s xs ys := by
  intro small
  {how or "skip"}
  have all : {stack.rsplit(" ", 1)[1]} + ({total if total != "0" else size} + 0) ≤ 2^23 := {"small.2" if (total, size) != ("0", "0") else "Nat.le_trans (Nat.le_of_eq rfl) small.2"}
  omega""")
    lines += [f"def k_{name} : Prop := Claim.Anywhere fun base => {said}" for name, (said, _, _) in CONSTANTS.items()]
    lines += [f"def c_{name} : BitVec 64 → Claim.Code := {said}" for name, (said, _) in CODES.items()]
    return "\n".join([*lines, EXAMPLE, "end OpenDoor.w", "end", ""])


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--dir", required=True, type=pathlib.Path)
    parser.add_argument("--lean", required=True)
    opts = parser.parse_args()
    folder, lean = opts.dir.resolve(), shlex.split(opts.lean)
    (folder / "OpenDoor/w").mkdir(parents=True, exist_ok=True)
    rows, gaps = listing.rows_of("w", WORDS)
    files = {"OpenDoor/w.lean": listing.lean("w", PLACE, WORDS, rows, "0" * 64, moved=True), "OpenDoor/w/Proof.lean": text()}
    for name, what in files.items():
        (folder / name).write_text(what, encoding="utf-8")
        done = subprocess.run([*lean, name, "-o", str((folder / name).with_suffix(".olean"))], cwd=folder, capture_output=True, text=True)
        if done.returncode:
            raise SystemExit(f"{name} does not compile:\n{done.stdout}{done.stderr}")
    wanted = {f"OpenDoor.w.{kind}_{n}": why for kind, some in (("t", CASES), ("c", CODES)) for n, (_, why) in some.items()}
    wanted |= {"OpenDoor.w.t_" + n.replace("+", "+OpenDoor.w."): why for n, why in EXAMPLES.items()}
    questions = {(): list(wanted)}                       # Which constants the file has holds for a whole question.
    for n, (_, given, why) in CONSTANTS.items():
        wanted[f"OpenDoor.w.k_{n}"] = why
        questions.setdefault(given, []).append(f"OpenDoor.w.k_{n}")
    said = {}
    for given, names in questions.items():
        data = [f"constant:{at}:{','.join(map(str, raw))}" for at, raw in given]
        _, answer = tricks_common.ask(lean, folder, "--anywhere", ["OpenDoor.w", "OpenDoor.w.Proof"], str(PLACE), ",".join(map(str, WORDS)), "1,1", "OpenDoor.w.code", *data, *names)
        try:
            said |= {x["name"]: x["said"] for x in json.loads(answer.strip().splitlines()[-1])}
        except (IndexError, ValueError, TypeError):
            raise SystemExit(f"the judge broke off:\n{answer}") from None
    bad = 0
    for name, why in wanted.items():
        got = said[name]
        right = got.startswith("accepted") if why is None else got.startswith("refused") and why in got
        bad += not right
        print(f"{'ok ' if right else 'BAD'} {name.removeprefix('OpenDoor.w.')}: {got[:200]}")
    print(f"{len(wanted) - bad} of {len(wanted)} as expected")
    raise SystemExit(bool(bad))


if __name__ == "__main__":
    main()
