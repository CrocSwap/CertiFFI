# SPDX-License-Identifier: Apache-2.0
"""Theorems about a table read by an index (`tab[idx]` in a description). judge.lean must refuse each one that holds for one slot only or
names a slot of its own, and accept the honest ones. Slow (Lean), so not part of the unit tests.

    python3 -B -m tools.open_door.tricks_slots --work NEW --lean COMMAND

COMMAND as for tricks.py. `Selection` is the class that `memory` writes into Memory.lean. The theorems are small and say nothing about a program. The
judge is asked only its question `--every-slot` about each `NAME.result`.
"""
import argparse
import json
import pathlib
import sys

from tools.open_door import check, tricks_common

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
    return int(bad > 0)


if __name__ == "__main__":
    sys.exit(main())
