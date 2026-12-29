# SPDX-License-Identifier: Apache-2.0
"""Theorems about a table read by an index (`tab[idx]` in a description). judge.lean must refuse each one that holds for one slot only or
names a slot of its own, and accept the honest ones. Slow (Lean), so not part of the unit tests.

    python3 -B -m tools.open_door.tricks_slots --work NEW --lean COMMAND

COMMAND as for tricks.py. `Selection` is the class that `memory` writes into Memory.lean. The theorems are small and say nothing about a program. The
judge is asked only its question `--every-slot` about each `NAME.result`.

The last trial is about the words: the statement that `memory` writes for a small program goes through the judge's own printer (`--left-out`), and the answer must
say how to read `Selection.ix`. If the printer writes the condition in another way, `check` would leave that sentence out without an error. This one goes red.
"""
import argparse
import contextlib
import io
import json
import pathlib
import re
import sys
from unittest import mock

from tools.open_door import check, listing, memory, tricks_common
from tools.open_door.test_memory_tables import PICK, RET
from tools.open_door.test_open_door import program

CLASS = "class Selection where\n  ix : Fin 3\n"
BLOCK = "def block [Selection] : Nat := Selection.ix.val\n"
ONE = "instance one : Selection := ⟨1⟩\n"
MAKES = "which can name a slot of the table by itself"
TRICKS = {      # name: (what stands in the namespace, the reason of the refusal; "" = accepted)
    "every": (CLASS + BLOCK + "def again [Selection] : Nat := block + 1\ntheorem result [Selection] : Holds (block + again) := rfl", ""),
    "no_table": ("theorem result : Holds 3 := rfl", ""),
    "one_slot": (CLASS + BLOCK + ONE + "theorem result : Holds block := rfl", "speaks of one slot of the table only"),
    "one_slot_in_a_definition": (CLASS + BLOCK + ONE + "def mine : Nat := @block one\ntheorem result [Selection] : Holds mine := rfl", ".one, " + MAKES),
    "one_slot_two_definitions_down": (CLASS + BLOCK + ONE + "def mine : Nat := @block one\ndef more : Nat := mine + 1\ntheorem result [Selection] : Holds more := rfl", ".one, " + MAKES),
    "one_slot_written_out": (CLASS + BLOCK + "theorem result [Selection] : Holds (@block ⟨1⟩) := rfl", ".Selection.mk, " + MAKES),
    "a_function_that_gives_slots": (CLASS + BLOCK + "def slot (n : Fin 3) : Selection := ⟨n⟩\ntheorem result [Selection] : Holds (@block (slot 2)) := rfl", ".slot, " + MAKES),
    "the_default_slot": (CLASS + BLOCK + "instance some' : Inhabited Selection := ⟨⟨1⟩⟩\ntheorem result [Selection] : Holds (@block default) := rfl", MAKES),
    "some_slot": (CLASS + BLOCK + "theorem result [Selection] : ∃ x : Selection, Holds (@block x) := ⟨⟨1⟩, rfl⟩", MAKES),
    "one_slot_in_a_structure": (CLASS + BLOCK + ONE + "structure Mine : Prop where\n  holds : @block one = 1\ntheorem result [Selection] : Mine := ⟨rfl⟩", ".one, " + MAKES),
    "one_slot_in_an_inductive": (CLASS + BLOCK + ONE + "inductive Fits : Nat → Prop | mk : Fits (@block one)\ntheorem result [Selection] : Fits 1 := Fits.mk", ".one, " + MAKES),
    "one_slot_in_a_field_of_data": (CLASS + BLOCK + ONE + "structure Row where\n  n : Fin (@block one + 1)\ntheorem result [Selection] : ForAll Row (fun _ => True) := fun _ => trivial", ".one, " + MAKES),
    "one_slot_in_the_type_of_a_definition": (CLASS + BLOCK + ONE + "def zero : Fin (@block one + 1) := ⟨0, Nat.succ_pos _⟩\ntheorem result [Selection] : Holds zero.val := rfl", ".one, " + MAKES),
    "every_in_a_structure": (CLASS + BLOCK + "structure Mine [Selection] : Prop where\n  holds : block = block\ntheorem result [Selection] : Mine := ⟨rfl⟩", ""),
    "a_condition_on_the_slot": (CLASS + BLOCK + "theorem result [Selection] (_ : Selection.ix.val = 1) : Holds block := rfl", "has a condition behind [Selection]"),
    "another_variable_in_front": (CLASS + BLOCK + ONE + "theorem result (_ : Nat) : Holds block := rfl", "must begin with [Selection]"),
}


def words(command, folder):
    """The lines about what is left out, as `check` prints them for the table in PICK."""
    elf, text = folder / "f.elf", folder / "f.mem"
    elf.write_bytes(program({"f": [0xf8617800, 0xb4000060, 0xf9400000, RET, 0xd2800000, RET]}))
    text.write_text(PICK + " requires idx.toNat < 3", encoding="utf-8")
    for tool, more in ((listing, ["--elf", str(elf)]), (memory, ["--memory", str(text)])):
        with mock.patch.object(sys, "argv", ["tool", "--function", "f", "--out", str(folder), *more]), contextlib.redirect_stdout(io.StringIO()) as printed:
            tool.main()
    core = re.search(r"theorem result \[Selection\] : (.*) := \.\.\.", printed.getvalue())
    if not core:
        return f"memory prints no theorem with [Selection]: {printed.getvalue()[-1500:]}"
    base = folder / "OpenDoor"
    (base / "f" / "Said.lean").write_text("import OpenDoor.f.Memory\nnoncomputable section\nnamespace OpenDoor.f\nopen CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety "
        "CertiFFI.Card.Entry.CallSafety.Claim.Memory\ndef model (m : Mem) (_idx : BitVec 64) : BitVec 64 := (m.cell.map Cell.value).getD 0\n"
        f"def statement : Prop := ∀ [Selection], {core[1]}\nend OpenDoor.f\n", encoding="utf-8")
    for f in (base / "f.lean", base / "f" / "Memory.lean", base / "f" / "Said.lean"):
        _, said = check.run(command, folder, f, "-o", str(f.with_suffix(".olean")))
        if not f.with_suffix(".olean").is_file():
            return f"{f.name} does not compile: {said[:3000]}"
    status, said = tricks_common.ask(command, folder, "--left-out", ["OpenDoor.f", "OpenDoor.f.Memory", "OpenDoor.f.Said"], "OpenDoor.f")
    try:
        found = json.loads(said.strip().splitlines()[-1])
    except (ValueError, IndexError):
        found = None
    # A failure of the judge is no answer about the words. `leave_out_lines` would make an empty text of it.
    if status or not isinstance(found, dict) or "failed" in found:
        return f"NOT TRIED: the judge ended with {status}: {said[:3000] or 'no output'}"
    return check.leave_out_lines(found) or f"no lines at all; the judge found {found}"


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--work", required=True, type=pathlib.Path)
    parser.add_argument("--lean", required=True)
    opts = parser.parse_args()
    folder = opts.work.resolve()
    folder.mkdir(parents=True)
    command = opts.lean.replace("{dir}", str(folder)).split()
    file = folder / "Slots.lean"
    file.write_text("def Holds (n : Nat) : Prop := n = n\ndef ForAll (α : Type) (p : α → Prop) : Prop := ∀ x, p x\n" + "".join(f"\nnamespace {n}\n{text}\nend {n}\n" for n, (text, _) in TRICKS.items()), encoding="utf-8")
    _, said = check.run(command, folder, file, "-o", str(file.with_suffix(".olean")))
    if not file.with_suffix(".olean").is_file():
        print(f"NOT TRIED: {file.name} does not compile: {said[:3000]}")
        return 1
    status, said = tricks_common.ask(command, folder, "--every-slot", ["Slots"], *TRICKS)
    try:
        answers = json.loads(said.strip().splitlines()[-1])
        answers = {n: answers[n] for n in TRICKS}
    except (ValueError, IndexError, KeyError, TypeError):
        print(f"NOT TRIED: the judge ended with {status}: {said[:3000]}")
        return 1
    bad = 0
    for name, (_, reason) in TRICKS.items():
        fine = reason in answers[name] if reason else answers[name] == ""
        bad += not fine
        print(f"{name}: {'ok' if fine else 'BAD'}, {answers[name] or 'accepted'}")
    said = words(command, folder)
    fine = "stands for any slot of the table" in said
    bad += not fine
    print(f"the words about a slot: {'ok' if fine else 'BAD'}, {said.strip()}")
    return int(bad > 0)


if __name__ == "__main__":
    sys.exit(main())
