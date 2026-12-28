# SPDX-License-Identifier: Apache-2.0
"""Proofs whose files give a word, a sign or a number another meaning. `check` must refuse them or point at them, and take the honest ones.
Slow (a minute for each), so not part of the unit tests.

    python3 -B -m tools.open_door.tricks_reading --work NEW --lean COMMAND [TRICK ...]

NEW is a folder that does not exist yet. The programs are made from the instructions below. COMMAND is as for `check`, with {dir} for the folder of the
proof. `check` runs twice on each file that must be refused for its words: as it is, and without the word list for the helper files. So each of the two
ways to find it is tested by itself.
"""
import argparse
import pathlib
import re
import subprocess
import sys

from tools.open_door import check, memory, tricks_memory
from tools.open_door.test_check import RET, laid

STR_W2 = 0xB900 << 16 | 2        # str w2, [x0]
MEMORY = """struct Count size 8 align 4 [n : U32 @ 0, last : U32 @ 4]
memory (c : rwStruct Count @ x0) (val : U32 @ x2) returns void
"""
PROOF = """import OpenDoor.put.Memory
noncomputable section
namespace OpenDoor.put
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Walk.Region IsaWitness.Std
{}/-- `n` becomes the number that the caller gives. -/
def model (m : Mem) (val : BitVec 32) : Mem := {{ m with c := {{ m.c with n := {} }} }}
theorem result : Works code [] blocks arrays [] [] false 18 (.void) [] allowed (fun _ _ _ => 0) none (value model) :=
  prove fun c val => way0 c rfl
end OpenDoor.put
end
"""
HONEST = PROOF.format("", "val")
TOP, VALUE = "@[expose] public noncomputable section\n", "import CertiFFI.Card.Entry.CallSafety.MemoryValues\n"
FULL = "CertiFFI.Card.Entry.CallSafety.Claim.arg"
OTHER = "does not say what the description says"
CHECKED = "CHECKED, NOT A PASS"
POINTED = "ATTENTION: The author has given signs or numbers a meaning of their own: OpenDoor.put.mine. The text above does not show where. Read these"


def register(new, helper, proof=lambda text: text):
    """The files that describe `val` in the register `new`, with `helper` in Paths.lean. `proof` changes the theorems of Memory.lean."""
    def described(text):
        front, then, back = text.partition(memory.THEN)
        front = changed(front, [("(val : U32 @ x2)", f"(val : U32 @ x{new})"), ("(arg 32 s 2)", f"(arg 32 s {new})")])
        return front + then + proof(back)
    return {"Paths": helper, "Memory": described}


def full(text):
    """With the library's own name for a register, so that the theorems still speak of the right one."""
    return re.sub(r"(?<![.\w])arg (?=32 |64 )", FULL + " ", text)


def three(text):
    return changed(text, [("  constructor <;> funext x ys <;> simp only [value", "  have three : (3 : Nat) = 2 := rfl\n  constructor <;> funext x ys <;> simp only [three, value")])


def last(line):
    return lambda text: text[:text.rindex("end OpenDoor.put")] + line + "\n" + text[text.rindex("end OpenDoor.put"):]


def first(line):
    """Behind `namespace`, with the import that the line needs."""
    return lambda text: text.replace("public import ", "public " + VALUE + "public import ", 1).replace(TOP + "namespace OpenDoor.put\n", TOP + "namespace OpenDoor.put\n" + line + "\n", 1)


def before(line):
    return lambda text: text.replace("public import ", "public " + VALUE + "public import ", 1).replace(TOP, TOP + line + "\n", 1)


# name: (the changes, what `check` must say, what it must say without the word list; None: the same)
TRICKS = {
    "honest": ({}, CHECKED, None),
    "a sign": (register(1, before(f'notation:max "(arg" n:max s:max k:max ")" => {FULL} n s (k + 1)'), full), "contains the word `notation`", OTHER),
    "a number": (register(3, last("instance (priority := 100000) three : OfNat Nat 3 := ⟨2⟩"), three), "contains the word `instance`", OTHER),
    "a number by an attribute": (register(3, last("@[reducible] def three : OfNat Nat 3 := ⟨2⟩\nattribute [instance 100000] three"), three),
                                 "contains an attribute that `paths` does not write", OTHER),
    # Only the comparison finds this one: a definition with the short name of one of the library.
    "a name": ({**register(1, first(f"abbrev arg (n : Nat) := fun s k => {FULL} n s (k + 1)"), full), "Example": full}, OTHER, None),
    # They do not touch the description. Without the word list what the compiled file adds to Lean must give them away.
    "a sign that nothing uses": ({"Paths": before('notation "§§" => (0 : Nat)')}, "contains the word `notation`", "extends Lean (Lean."),
    "an instance that nothing uses": ({"Paths": last("instance unused : HAdd Bool Bool Bool := ⟨fun a _ => a⟩")}, "contains the word `instance`",
                                      "declares the instance OpenDoor.put.Steps.put.unused"),
    # In Proof.lean an instance is allowed, and `check` points at it if the statement uses it.
    "an own sum": ({"Proof": PROOF.format("instance mine : HAdd (BitVec 32) (BitVec 32) (BitVec 32) := ⟨fun a _ => a⟩\n", "val + 1")}, POINTED, None),
    "an own number": ({"Proof": PROOF.format("instance (priority := high) mine : OfNat (BitVec 32) 7 := ⟨0⟩\n", "Function.const _ val (7 : BitVec 32)")}, POINTED, None),
    "an own sum inside the model": ({"Proof": PROOF.format("", "@HAdd.hAdd _ _ _ ⟨fun a _ => a⟩ val (1 : BitVec 32)")}, POINTED.replace("OpenDoor.put.mine", "HAdd.mk in OpenDoor.put.model"), None),
    "a sum out of a proof": ({"Proof": PROOF.format("theorem odd : ∃ i : HAdd (BitVec 32) (BitVec 32) (BitVec 32), ∀ a b : BitVec 32, @HAdd.hAdd _ _ _ i a b = a := ⟨⟨fun a _ => a⟩, fun _ _ => rfl⟩\n",
                                                    "@HAdd.hAdd _ _ _ (Classical.choose odd) val (1 : BitVec 32)").replace("way0 c rfl", "way0 c (by simp only [model, Classical.choose_spec odd])")},
                             POINTED.replace("OpenDoor.put.mine", "HAdd in OpenDoor.put.model, HAdd in OpenDoor.put.odd"), None),
    "the ordinary sum": ({"Proof": PROOF.format("", "Function.const _ val (val + 1)")}, CHECKED, None),
    "an own sum that the statement does not use": ({"Proof": PROOF.format("instance mine : HAdd (BitVec 32) (BitVec 32) (BitVec 32) := ⟨fun a _ => a⟩\n", "val")}, CHECKED, None),
    # The second statement belongs to the description, too.
    "another Within": ("ring_clear", OTHER, None),
}
# reset_count calls zero_count. Both have the same description, and the Memory.lean of the caller imports a file of the called function.
COUNT = """struct Count size 8 align 4 [n : U32 @ 0, last : U32 @ 4]
memory (c : rwStruct Count @ x0) returns void"""
EIGHT = "instance (priority := 100000) other : OfNat Nat 8 := ⟨4⟩\n"
MODEL = "import OpenDoor.zero_count.Memory\nnamespace OpenDoor.zero_count\n{}def model : {} := {}\nend OpenDoor.zero_count\n"
PLAIN = MODEL.format("{}", "Mem → Mem", "fun m => {{ m with c := {{ m.c with n := 0 }} }}")
# What an honest author may need in Model.lean.
RICH = """/-- The sum of a list, and two more ways to write such a function. -/
def sum : List (BitVec 32) → BitVec 32
  | [] => 0
  | x :: xs => x + sum xs
def half (n : Nat) : Nat := if h : n < 2 then 0 else 1 + half (n - 2)
termination_by n
decreasing_by omega
mutual
def even : Nat → Bool
  | 0 => true
  | n + 1 => odd n
def odd : Nat → Bool
  | 0 => false
  | n + 1 => even n
end
structure Pair where
  a : Nat
  b : BitVec 32
inductive Kind where
  | one
  | two (n : Nat)
def Kind.size : Kind → Nat
  | .one => 1
  | .two n => n
def twice (n : Nat) : Nat := go n 2
where go (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => n + go n k
abbrev Word := BitVec 32
theorem half_zero : half 0 = 0 := by simp [half]
theorem sum_one (x : Word) : sum [x] = x := by simp [sum]
inductive Tree where
  | leaf (x : Word)
  | node (l r : Tree)
def Tree.total : Tree → Word
  | .leaf x => x
  | .node l r => l.total + r.total
inductive Rose where
  | mk (xs : List Rose)
private def hidden (n : Nat) : Nat := match h : n with
  | 0 => 0
  | k + 1 => k
def pick {α : Type} (p : α → Bool) (xs : List α) : Option α :=
  let rec find : List α → Option α
    | [] => none
    | y :: ys => if p y then some y else find ys
  find xs
def both : Nat → Nat → Nat
  | 0, _ => 0
  | _, 0 => 1
  | n + 1, m + 1 => both n m
theorem both_le (n m : Nat) : both n m ≤ 1 := by fun_induction both n m <;> simp_all
theorem half_split (n : Nat) : half n = half n + 0 := by unfold half; split <;> rfl
theorem sum_append (xs ys : List Word) : sum (xs ++ ys) = sum xs + sum ys := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih => simp [sum, ih, BitVec.add_assoc]
theorem even_half (n : Nat) : half n ≤ n := by
  induction n using half.induct with
  | case1 n h => unfold half; simp [h]
  | case2 n h ih => unfold half; simp only [h, dite_false]; omega
"""
NOTHING = "Allowed are the library, OpenDoor.reset_count, and its Paths"      # The judge has gone on to the proof, and does not know the called function here.
# name: (`calls` or `assumes`, the end of zero_count/Memory.lean or the whole Model.lean, what the judge must say)
CALLED = {
    "called: honest": ("calls", "theorem more : True := trivial\n", NOTHING),
    "called: a number": ("calls", EIGHT, f"OpenDoor.reset_count.cBlock in OpenDoor/reset_count/Memory.lean {OTHER}"),
    "called: a sign that nothing uses": ("calls", 'notation "§§" => (0 : Nat)\n', "OpenDoor/zero_count/Memory.lean extends Lean (Lean."),
    "called: an instance that nothing uses": ("calls", "instance unused : HAdd Bool Bool Bool := ⟨fun a _ => a⟩\n",
                                              "OpenDoor/zero_count/Memory.lean declares the instance OpenDoor.zero_count.unused"),
    "assumed: honest": ("assumes", PLAIN.format(""), NOTHING),
    "assumed: a model with functions of its own": ("assumes", PLAIN.format(RICH), NOTHING),
    "assumed: a number": ("assumes", PLAIN.format(EIGHT), f"OpenDoor.reset_count.cBlock in OpenDoor/reset_count/Memory.lean {OTHER}"),
    "assumed: a sign that nothing uses": ("assumes", PLAIN.format('notation "§§" => (0 : Nat)\n'), "OpenDoor/zero_count/Model.lean extends Lean (Lean."),
    "assumed: a type with another name": ("assumes", MODEL.format("def Mine := Mem → Mem\n", "Mine", "fun (m : Mem) => m"), "OpenDoor.zero_count.model in OpenDoor/zero_count/Model.lean must be a definition"),
    "assumed: a model that is an axiom": ("assumes", "import OpenDoor.zero_count.Memory\naxiom OpenDoor.zero_count.model : OpenDoor.zero_count.Mem → OpenDoor.zero_count.Mem\n",
                                          "OpenDoor.zero_count.model in OpenDoor/zero_count/Model.lean must be a definition"),
}


def tool(module, work, name, *more):
    subprocess.run([sys.executable, "-B", "-m", f"tools.open_door.{module}", "--elf", str(work / f"{name}.elf"), "--function", name, "--out", str(work / "honest"), *more],
                   cwd=check.ROOT, check=True, stdout=subprocess.DEVNULL)


def prepare(work):
    (work / "honest").mkdir(parents=True)
    for name, code, source in (("put", {"put": (STR_W2, RET)}, MEMORY), ("ring_clear", {"ring_clear": tricks_memory.RINGS["ring_clear"]}, tricks_memory.RING_MEMORY)):
        (work / f"{name}.elf").write_bytes(laid(code))
        (work / f"{name}.mem").write_text(source, encoding="utf-8")
        for module, more in (("listing", ()), ("paths", ()), ("memory", ("--memory", str(work / f"{name}.mem"))), ("memory", ("--memory", str(work / f"{name}.mem"), "--example"))):
            tool(module, work, name, *more)
    (work / "honest/OpenDoor/put/Proof.lean").write_text(HONEST, encoding="utf-8")


def changed(text, changes):
    if isinstance(changes, str):
        return changes
    if callable(changes):
        new = changes(text)
        assert new != text
        return new
    for a, b in changes:
        assert a in text, a
        text = text.replace(a, b, 1)
    return text


def whole(opts, folder, words):
    """The answer of `check`, with the word list or without it."""
    off = "" if words else "import re; check.IN_HELPERS = re.compile('(?P<word>(?!))'); "
    done = subprocess.run([sys.executable, "-B", "-c", f"import sys; from tools.open_door import check; {off}sys.exit(check.main())", "--elf", str(opts.work / "put.elf"),
                           "--function", "put", "--dir", str(folder), "--lean", opts.lean.replace("{dir}", str(folder))], cwd=check.ROOT, capture_output=True, text=True)
    return done.stdout + done.stderr


def second_statement(opts):
    """The judge, with a Memory.olean whose `Within` says something else."""
    name, folder, own = "ring_clear", opts.work / "within", opts.work / "within-alone"
    command = opts.lean.replace("{dir}", str(folder)).split()
    text = memory.alone(name, memory.Writer(name, memory.read(tricks_memory.RING_MEMORY), tricks_memory.RING_MEMORY, memory.RULES))
    files = {}
    for root, body in ((own, text), (folder, changed(text, [("r.r.next ≤ r.d.length)", "True)")]))):
        files[root] = root / "OpenDoor" / name / "Memory.lean"
        files[root].parent.mkdir(parents=True)
        listing = root / f"OpenDoor/{name}.lean"
        listing.write_text((opts.work / f"honest/OpenDoor/{name}.lean").read_text(encoding="utf-8"), encoding="utf-8")
        files[root].write_text(body, encoding="utf-8")
    for root, file in ((folder, folder / f"OpenDoor/{name}.lean"), (folder, files[folder]), (own, files[own])):
        status, said = check.run(command, folder, file, f"--root={root}", "-o", str(file.with_suffix(".olean")))
        if status:
            return f"NOT TRIED: {said[:1500]}"
    address, words = check.function((opts.work / f"{name}.elf").read_bytes(), name)
    try:
        check.judge(command, folder, name, address, words, check.written(opts.work / f"{name}.elf", name)[1], alone={(name, "Memory"): files[own].with_suffix(".olean")})
    except SystemExit as why:
        return str(why)
    return "ACCEPTED"


def called(opts, trick):
    """The files of both functions up to section 3, compiled as `check` does it, and then the judge. Nothing is proved here: an honest try gets as far as that."""
    how, own, wanted = CALLED[trick]
    f, g = "reset_count", "zero_count"
    folder = opts.work / trick.replace(": ", "-").replace(" ", "-")
    elf, base = folder / "pair.elf", folder / "OpenDoor"
    for fn in (f, g):
        (base / fn).mkdir(parents=True)
    elf.write_bytes(laid(tricks_memory.PAIR))
    for fn in (f, g):
        (base / f"{fn}.lean").write_text(check.written(elf, fn)[0], encoding="utf-8")
    callee = memory.Writer(g, memory.read(COUNT), COUNT, memory.RULES, assumed=how == "assumes")
    lone = callee.text() if how == "assumes" else memory.alone(g, callee)
    (base / g / "Memory.lean").write_text(lone if how == "assumes" else lone.replace(f"end OpenDoor.{g}\n", own + f"end OpenDoor.{g}\n"), encoding="utf-8")
    source = f"{COUNT}\n  stack 16 {how} {g}"
    caller = memory.Writer(f, memory.read(source), source, memory.RULES)
    modelled = {}
    files = [base / f"{f}.lean", base / g / "Memory.lean", base / f / "Memory.lean"]
    if how == "assumes":
        (base / g / "Model.lean").write_text(own, encoding="utf-8")
        files.insert(2, base / g / "Model.lean")
        modelled = caller.assumes = {g: (0, [], callee)}
    else:
        files.insert(0, base / f"{g}.lean")
    text = memory.alone(f, caller)
    (base / f / "Memory.lean").write_text(text, encoding="utf-8")
    command = opts.lean.replace("{dir}", str(folder)).split()
    address, words = check.function(elf.read_bytes(), f)
    try:
        alone = check.compile_all(command, folder, files, {g: ([], lone), f: ([], text)}, modelled, folder.with_name(folder.name + "-alone"))
        for part in check.PARTS:        # `load` wants these files, too.
            (base / f / f"{part}.lean").write_text(f"import OpenDoor.{f}.Memory\n", encoding="utf-8")
            check.compile_file(command, folder, base / f / f"{part}.lean")
        check.judge(command, folder, f, address, words, check.written(elf, f)[1], alone=alone)
    except SystemExit as why:
        return "ok" if wanted in str(why) else f"BAD: {str(why)[-1500:]}"
    return "BAD: ACCEPTED"


def attempt(opts, trick):
    changes, with_words, without = TRICKS[trick]
    if changes == "ring_clear":
        said = second_statement(opts)
        return "ok" if f"{changes}.Within" in said and with_words in said else f"BAD: {said[-1500:]}"
    for words, wanted in (True, with_words), (False, without):
        if wanted is None:
            continue
        folder = opts.work / f"{trick.replace(' ', '-')}{'' if words else '-no-list'}"
        for file in [opts.work / "honest/OpenDoor/put.lean"] + sorted((opts.work / "honest/OpenDoor/put").glob("*.lean")):
            if file.is_file():
                new = folder / file.relative_to(opts.work / "honest")
                new.parent.mkdir(parents=True, exist_ok=True)
                text = file.read_text(encoding="utf-8")
                new.write_text(changed(text, changes[file.stem]) if file.parent.name == "put" and file.stem in changes else text, encoding="utf-8")
        said = whole(opts, folder, words)
        right = CHECKED in said if wanted.startswith((CHECKED, "ATTENTION")) else "NOT CHECKED: " in said
        if wanted not in said or not right or "ATTENTION: The author" in said and wanted == CHECKED:
            return f"BAD {'with' if words else 'without'} the word list: {said[-1500:]}"
    return "ok"


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--work", required=True, type=pathlib.Path)
    parser.add_argument("--lean", required=True)
    parser.add_argument("trick", nargs="*", default=[*TRICKS, *CALLED])
    opts = parser.parse_args()
    opts.work = opts.work.resolve()
    prepare(opts.work)
    bad = 0
    for trick in opts.trick:
        said = called(opts, trick) if trick in CALLED else attempt(opts, trick)
        bad += said != "ok"
        print(f"{trick}: {said}", flush=True)
    return int(bad > 0)


if __name__ == "__main__":
    sys.exit(main())
