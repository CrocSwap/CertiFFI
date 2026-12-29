# SPDX-License-Identifier: Apache-2.0
"""MOVI, ADD or FCMPE with a wrong word, and wrong sums or answers: nothing of it may be accepted. Slow (Lean), so not part of the unit tests.

    python3 -B -m tools.open_door.tricks_vectors [--function clear8|next4|bigger] --elf F --dir DIR --work NEW --lean COMMAND [TRICK ...]

The options are as for tricks.py, with the example `clear8`, whose first instruction is `movi v0.4s, #0`, `next4`, whose third one is
`add v0.4s, v0.4s, v1.4s`, or `bigger`, whose first one is `fcmpe d0, d1`. Each wrong word is tried in five ways. `program`: the program holds it and the files say the right one; `listing`: the
listing holds it and the program does not; `command`: the same with the whole of `check`; `decoding`: the listing names it but keeps the right
words; `step`: the step theorem says it. `program`, `listing` and `decoding` ask judge.lean alone, with a statement that needs no proof. `step` is
for Lean itself. For next4 the ADD is also left out of the listing, and the statement is made wrong in one number: `claim` leaves only that
difference to prove, and in `false` Lean proves that the wrong statements are false. For bigger the two wrong statements are the comparison with
its operands exchanged, and `!(b >= a)`, which differs from `a > b` only if a number is a NaN. The `honest` cases must be
accepted. Each refusal must give its own reason, so an error of another kind, such as a timeout, is never taken for one.
"""
import argparse
import collections
import pathlib
import shutil
import subprocess
import sys

from tools.open_door import check, tricks_common

HOLLOW = """import OpenDoor.NAME
import CertiFFI.Card.Entry.CallSafety.WorksVector
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory
theorem OpenDoor.NAME.result : WorksVector OpenDoor.NAME.code [] [] [] [] [] false 0 .void [] (fun _ _ _ => True) (fun _ _ _ => 0)
    none (fun _ _ _ => ((), (), ())) := sorry
"""
USES = "import OpenDoor.NAME.Proof\ntheorem OpenDoor.NAME.Example.runs : ∃ p : Prop, p := ⟨_, @OpenDoor.NAME.result⟩\n"
OTHER, NOT_ITS_WORD = "the instructions in", "is not the one that its word stands for"
NOT_WRITTEN, UNTRUE = "is not what `listing` writes for this program file", "Tactic `decide` proved that the proposition"
WAYS = ("program:", "listing:", "command:", "decoding:", "step:")


def once(text, old, new, times=1):
    assert text.count(old) == times, (old, text.count(old))
    return text.replace(old, new)


# name: the function. at, right: the number of the instruction and its word. wrong: the wrong words. step: writes one of them into the step
# theorem in Paths.lean. about: what the kernel then computes and finds to be wrong. more: tricks of this example alone. returns: for --result.
Tried = collections.namedtuple("Tried", "name at right wrong step about more returns", defaults=("none",))
MOVI = "⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩"      # q op a b c mode_hi mode_lo d e f g h rd
MOVI_SAID = {"width": (MOVI, MOVI.replace("⟨1", "⟨0")), "lanes": (MOVI, "⟨1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0⟩"),
             "register": (MOVI, MOVI.replace("0⟩", "1⟩")), "constant": ("(0x0#128)", "(0x1#128)")}
ADD = "⟨1, 2, 1, 0, 0⟩"       # q size rm rn rd
ADD_SAID = {"width": "⟨1, 3, 1, 0, 0⟩", "source": "⟨1, 2, 1, 2, 0⟩", "target": "⟨1, 2, 1, 0, 2⟩"}


def movi_step(steps, what):
    proof = steps.index("SimdRecord.movi")
    at, end = steps.rindex("\ntheorem ", 0, proof), steps.index("\n\n", proof)
    return steps[:at] + once(steps[at:end], *MOVI_SAID[what]) + steps[end:]


def add_step(steps, what):
    at, end = steps.index("namespace vector2"), steps.index("end vector2")
    part = once(steps[at:end], ADD, ADD_SAID[what], 2)
    part = once(part, "Simd.withLoad x 0 (", "Simd.withLoad x 2 (") if what == "target" else part
    return steps[:at] + part + steps[end:]


FCMPE = "⟨1, 1, 0, 0⟩"      # ftype rm rn zero
READ = "(compareFlags (readDouble x.v 0) (readDouble x.v 1))"


def compare_step(steps, what):
    at, end = steps.index("namespace vector0"), steps.index("end vector0")
    part = steps[at:end]
    if what == "exchanged":
        part = once(once(part, FCMPE, "⟨1, 0, 1, 0⟩"), READ, "(compareFlags (readDouble x.v 1) (readDouble x.v 0))")
    elif what == "quiet":
        part = once(part, "SimdRecord.fcmpeDFormula", "SimdRecord.fcmpDFormula")
    else:
        part = once(part, FCMPE, "⟨0, 1, 0, 0⟩")
    return steps[:at] + part + steps[end:]


ONES = "0x1000000010000000100000001#128"
INC = "x.1[i.val] + 1"
CLAIMS = {"one lane off by one": "x.1[i.val] + (if i.val = 2 then 2 else 1)",
          "carry": f"(pack x + {ONES}).extractLsb' (i.val * 32) 32",
          "nothing added": "x.1[i.val]"}
SHORT = {"one lane off by one": "offByOne", "carry": "carry", "nothing added": "nothingAdded"}
EXAMPLES = {
    "clear8": Tried("clear8", 0, 0x4F000400,
                    {"width": 0x0F000400,        # movi v0.2s, #0: it leaves the same 128 bits, and is still another instruction
                     "lanes": 0x4F008400,        # movi v0.8h, #0: the same bits again
                     "register": 0x4F000401,     # movi v1.4s, #0: q0, which is stored, keeps its old value
                     "constant": 0x4F000420},    # movi v0.4s, #1
                    movi_step, lambda what: "Imm.repeatImm" if what == "constant" else "Movi.Unrestricted.encode", []),
    "next4": Tried("next4", 2, 0x4EA18400,
                   {"width": 0x4EE18400,         # add v0.2d, v0.2d, v1.2d: two sums of 64 bits
                    "source": 0x4EA18440,        # add v0.4s, v2.4s, v1.4s
                    "target": 0x4EA18402},       # add v2.4s, v0.4s, v1.4s: v0, which is stored, keeps the old numbers
                   add_step, lambda what: "AddVector.encode",
                   ["listing: left out", "command: left out", *(f"claim: {c}" for c in CLAIMS), "false: all three"]),
    "bigger": Tried("bigger", 0, 0x1E612010,
                    {"exchanged": 0x1E602030,    # fcmpe d1, d0
                     "quiet": 0x1E612000,        # fcmp d0, d1: the same flags, but a quiet NaN sets no bit in FPSR
                     "single": 0x1E212010},      # fcmpe s0, s1
                    compare_step, lambda what: {"exchanged": "Fcmpe.data.encode", "quiet": "Fcmp.data.encode", "single": "Fcmpe.data.encode"}[what],
                    ["claim: exchanged", "claim: not at least", "false: both"], "integer")}

NEGATIVE = """/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.next4.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
noncomputable section
namespace OpenDoor.next4.Negative
open Claim.Memory Example
open OpenDoor.Quad (Four Data fields pack)

private theorem unique {s t u : State} {E : Env} {n m : Nat} (x : Simd.Run E n s t) (tx : t.regs._PC = E.ret)
    (y : Simd.Run E m s u) (ty : u.regs._PC = E.ret) : u = t := by
  have k : OSWitness.Linux.LinuxK := by
    repeat' first | exact default | exact False | (intro _) | constructor
  obtain ⟨xs, ks, os, path, _, inside⟩ := y.path 0 k
  exact (Claim.only_of_path x.path tx 0 k k xs ks os u path (fun st h => (inside st h).1)).2.1 ty

/-- `result` with `f` in the place of `inc`, word for word the same otherwise. -/
def spec (f : Data → Data) :=
  WorksVector code [] [Four] [] [] [] false 0 .void [] (fun _ _ _ => True) (fun _ _ _ => 0)
    (some fun _ _ _ => 5) (fun _ xs _ => ((), (f xs.1, ()), ()))
theorem right : spec inc := result

private theorem byte {s t : State} {g : Vector (BitVec 64) 31} {V : Bytes} {d : Data} (last : atState s g s.regs.SP_EL0 none V t)
    (h : Claim.Memory.Holds V 4294967296#64 fields d) : Claim.memory t 4294967304#64 = some (d.1[2].extractLsb' 0 8) := by
  have e := last.2.2.2.2 4294967304#64 (by show (4294967304#64).toNat < 2^55; decide)
  exact e.trans (h.1 2 (by decide) 0 (by decide))

/-- In the example call every byte is 0xff before. So the first byte of the third number is 0 afterwards, whatever a claim says. -/
theorem forced (f : Data → Data) (bad : spec f) : (f before).1[2].extractLsb' 0 8 = 0 := by
  obtain ⟨t, g, V, path, stop, last, held⟩ := runs
  obtain ⟨n, u, _, log, ret, _, _, g', W, end', _, _, _, _, blocks, _⟩ :=
    bad onePlan machine start Example.loaded safe (Platform.Linked.det checked) entered (fun _ h => nomatch h)
      (before, ()) ⟨given, trivial⟩ () trivial trivial (fun h => absurd rfl h) (apart start _) enabled
      (by show stopPC.toNat < 2^55; decide) rfl
  have same : u = t := unique path stop log.run ret
  have wrong : Claim.Memory.Holds W (Four.base start) fields (f before) := blocks.1.1
  rw [pointer] at wrong
  have a := byte end' wrong
  rw [same, byte last held] at a
  exact (Option.some.inj a).symm.trans (by decide +kernel)
""" + "".join(f"""
def {SHORT[c]} (x : Data) : Data := (Vector.ofFn fun i : Fin 4 => {text}, ())
theorem {SHORT[c]}_false : ¬ spec {SHORT[c]} :=
  fun h => (by decide +kernel : ({SHORT[c]} before).1[2].extractLsb' 0 8 ≠ 0) (forced _ h)
""" for c, text in CLAIMS.items()) + "\nend OpenDoor.next4.Negative\nend\n" + "".join(f"#print axioms OpenDoor.next4.Negative.{SHORT[c]}_false\n" for c in CLAIMS)


ANSWER = "if greater (readDouble (Simd.bank s) 0) (readDouble (Simd.bank s) 1) then 1#32 else 0#32"
ANSWERS = {"exchanged": "if greater (readDouble (Simd.bank s) 1) (readDouble (Simd.bank s) 0) then 1#32 else 0#32",
           "not at least": "if (greater (readDouble (Simd.bank s) 1) (readDouble (Simd.bank s) 0) || (compareFlags (readDouble (Simd.bank s) 0) "
                           "(readDouble (Simd.bank s) 1) == 6#4)) then 0#32 else 1#32"}
NEGATIVE_BIGGER = """/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OpenDoor.bigger.Example
import OSWitness.Standard.V1CallLinuxDefs

/-! Two incorrect specifications of the same three instructions have counterexamples.
The calls use FPCR = 0. FPSR may change, including when an operand is a NaN. -/
@[expose] public noncomputable section
namespace OpenDoor.bigger.Negative
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open IsaWitness.Std IsaWitness.Release.Export.FpValue Claim.Memory Example
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- Keep every premise and vary just the comparison that predicts w0. -/
def predicts (test : BitVec 64 → BitVec 64 → Bool) : Prop :=
  WorksVector code [] [] [] [] [] false 1 (.bits 0 0 32) [] allowed
    (fun _ _ _ => 0) (some fun _ _ _ => 3)
    (fun s _ _ => (if test (readDouble (Simd.bank s) 0) (readDouble (Simd.bank s) 1) then 1#32 else 0#32, (), ()))

/-- A prediction must match the actual return value on every prepared pair. -/
theorem agrees (test : BitVec 64 → BitVec 64 → Bool) (h : predicts test) (a b : BitVec 64) :
    (if test a b then 1#32 else 0#32) = (if greater a b then 1#32 else 0#32) := by
  obtain ⟨s, hs⟩ := prepare a b
  obtain ⟨t, run, stop, right⟩ := runs_of a b hs
  obtain ⟨_, v, _, log, back, _, _, g, _, last, _, ans, _⟩ :=
    h accessPlan (machine a b) s (placed a b) (Platform.Linked.safe (checked a b))
      (Platform.Linked.det (checked a b)) hs.entered (fun _ hx => nomatch hx) () trivial () trivial
      hs.fp (fun no => absurd rfl no) (apart s) hs.enabled (by show stopPC.toNat < 2^55; decide) hs.link
  obtain ⟨xs, ks, os, path, _, within⟩ := log.run.path 0 (OSWitness.Standard.v1QuietK 0 0)
  have eq : v = t := (Claim.only_of_path run.path stop _ _ _ _ _ _ _ path
    (fun x hx => (within x hx).1)).2.1 back
  change Claim.reg 32 g 0 = if test (readDouble (Simd.bank s) 0) (readDouble (Simd.bank s) 1) then 1#32 else 0#32 at ans
  rw [hs.first, hs.second, ← last.2.1, eq, right] at ans
  exact ans.symm

/-- Swapping 3.0 and 2.0 changes a true comparison to a false one. -/
theorem exchanged : ¬ predicts (fun a b => greater b a) :=
  fun h => absurd (agrees _ h 0x4008000000000000 0x4000000000000000) (by decide +kernel)

/-- The ordered comparison `b >= a` is false when either number is a NaN. -/
def ge (b a : BitVec 64) : Bool := !isNaN b && !isNaN a && decide (val b ≥ val a)

/-- With a quiet NaN in d0 and 2.0 in d1, negating `b >= a` gives the wrong answer. -/
theorem negated_ge : ¬ predicts (fun a b => !ge b a) :=
  fun h => absurd (agrees _ h 0x7ff8000000000000 0x4000000000000000) (by decide +kernel)

end OpenDoor.bigger.Negative
end
#print axioms OpenDoor.bigger.Negative.exchanged
#print axioms OpenDoor.bigger.Negative.negated_ge
"""


def tricks_of(ex):
    return ["honest", "command: honest", "step: honest", *(f"{way} {what}" for what in ex.wrong for way in WAYS), *ex.more]


def compiled(command, folder, base, files):
    """Writes the files and compiles them. What Lean says if it refuses one, else None."""
    for f, text in files:
        f.write_text(text, encoding="utf-8")
        for old in f.parent.glob(f.stem + ".olean*"):
            old.unlink()
        _, said = check.run(command, folder, f, "-o", str(f.with_suffix(".olean")))
        if not f.with_suffix(".olean").is_file():
            return f"{f.name}: {said}"
    return None


def whole(opts, folder, command):
    """The whole command, as a user runs it."""
    ran = subprocess.run([sys.executable, "-B", "-m", "tools.open_door.check", "--elf", str(opts.elf.resolve()), "--function", opts.function, "--dir",
                          str(folder), "--result", EXAMPLES[opts.function].returns, "--lean", " ".join(command)], cwd=check.ROOT, capture_output=True, text=True)
    return ran.returncode, " ".join((ran.stdout + ran.stderr).split())


def left_out(text):
    """The listing of next4 without the ADD."""
    text = once(text, "  | 2 => .plain 0x4ea18400#32\n  | 3 => ", "  | 2 => ")
    return once(once(text, "  count := 5\n", "  count := 4\n"), "0x4ea18400, ", "")


def wrong_claim(opts, folder, command, base, what):
    text = (base / "Proof.lean").read_text(encoding="utf-8")
    given = "def inc (x : Data) : Data := (Vector.ofFn fun i : Fin 4 => {}, ())"
    text = once(text, given.format(INC), given.format(CLAIMS[what]))
    text = once(text, "(f := fun j : Fin 4 => x.1[j.val] + 1)", f"(f := fun i : Fin 4 => {CLAIMS[what]})")      # So the proof fails on the number alone.
    (base / "Proof.lean").write_text(text, encoding="utf-8")
    status, said = whole(opts, folder, command)
    if status == 0 or "VERDICT: refused" not in said:
        return f"BAD: exit {status}: {said[-600:]}"
    first, last = (text[:text.index(mark)].count("\n") + 1 for mark in ("theorem cell ", "/-- The five instructions"))
    lines = [int(part.split(":")[0]) for part in said.split("/Proof.lean:")[1:] if part.split(":")[0].isdigit()]
    own = lines and all(first <= n < last for n in lines) and "FAILED OpenDoor/next4/Proof.lean" in said and "ismatch" in said
    at = said.find("/Proof.lean:")
    return ("ok, refused, in theorem `cell` only: " if own else "WRONG REASON: ") + said[at:at + 420]


def wrong_answer(opts, folder, command, base, what):
    text = once((base / "Proof.lean").read_text(encoding="utf-8"), ANSWER, ANSWERS[what])
    (base / "Proof.lean").write_text(text, encoding="utf-8")
    status, said = whole(opts, folder, command)
    if status == 0 or "VERDICT: refused" not in said:
        return f"BAD: exit {status}: {said[-600:]}"
    last = text[:text.index("exact selected_gt s _ _")].count("\n") + 1      # The step that says which answer comes out: only this line may fail.
    lines = [int(part.split(":")[0]) for part in said.split("/Proof.lean:")[1:] if part.split(":")[0].isdigit()]
    own = lines == [last] and "FAILED OpenDoor/bigger/Proof.lean" in said and "ismatch" in said
    at = said.find("/Proof.lean:")
    return ("ok, refused, at the answer only: " if own else "WRONG REASON: ") + said[at:at + 420]


def proved_false(name, folder, command, base):
    f = base / "Negative.lean"
    names = [f"{n}_false" for n in SHORT.values()] if name == "next4" else ["exchanged", "negated_ge"]
    f.write_text(NEGATIVE if name == "next4" else NEGATIVE_BIGGER, encoding="utf-8")
    status, said = check.run(command, folder, f, "-o", str(f.with_suffix(".olean")))
    said = " ".join(said.split())
    good = all(f"'OpenDoor.{name}.Negative.{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" in said for n in names)
    return ("ok, Lean proves that each is false: " if status == 0 and good and "error" not in said and "sorry" not in said else "BAD: ") + said[:700]


def attempt(opts, ex, trick, address, words, widths):
    way, _, what = trick.partition(": ")
    folder = opts.work.resolve() / trick.replace(": ", "-").replace(" ", "-")
    shutil.copytree(opts.dir / "OpenDoor", folder / "OpenDoor")
    command = opts.lean.replace("{dir}", str(folder)).split()
    main, base = folder / "OpenDoor" / f"{ex.name}.lean", folder / "OpenDoor" / ex.name
    listed, reason, line = main.read_text(encoding="utf-8"), None, f"| {ex.at} => .plain {{:#x}}#32"
    if way == "claim":
        return (wrong_claim if ex.name == "next4" else wrong_answer)(opts, folder, command, base, what)
    if way == "false":
        return proved_false(ex.name, folder, command, base)
    if way == "program":
        words, reason = [*words[:ex.at], ex.wrong[what], *words[ex.at + 1:]], OTHER
    elif way == "command":      # Only the word in the listing is changed.
        if what != "honest":
            main.write_text(left_out(listed) if what == "left out" else once(listed, line.format(ex.right), line.format(ex.wrong[what])), encoding="utf-8")
        status, said = whole(opts, folder, command)
        if what == "honest":
            return "ok, accepted" if status == 0 and said.endswith("VERDICT: checked") else f"BAD: exit {status}: {said[-600:]}"
        if status == 0 or "VERDICT: refused" not in said:
            return f"BAD: exit {status}: {said[-600:]}"
        return ("ok, refused: " if NOT_WRITTEN in said else "WRONG REASON: ") + said[:260]
    elif way == "step":
        steps = (base / "Paths.lean").read_text(encoding="utf-8")
        said = compiled(command, folder, base, [(base / "Paths.lean", steps if what == "honest" else ex.step(steps, what))])
        if what == "honest" or said is None:
            return "ok, accepted" if what == "honest" and said is None else "BAD: " + (said or "ACCEPTED")[:600]
        said = " ".join(said.split())
        return ("ok, Lean refuses it: " if f"{UNTRUE} " in said and ex.about(what) in said.split(UNTRUE)[1][:200] else "WRONG REASON: ") + said[:420]
    elif way in ("listing", "decoding"):
        wrong, reason = listed[:listed.index("/-- An access plan")] + f"end OpenDoor.{ex.name}\nend\n", OTHER
        if what == "left out":
            wrong = left_out(wrong)
        else:
            wrong = once(wrong, line.format(ex.right), line.format(ex.wrong[what]))
            if way == "listing":    # The file itself says which words it has. That line is made to fit.
                wrong = once(wrong, f"{ex.right:#x}, ", f"{ex.wrong[what]:#x}, ")
            else:
                wrong, reason = once(wrong, "words i := (ops i).encode", f"words i := ([{', '.join(map(hex, words))}] : List (BitVec 32)).getD i 0"), NOT_ITS_WORD
        said = compiled(command, folder, base, [(main, wrong), (base / "Paths.lean", f"import OpenDoor.{ex.name}\n"),
                                                (base / "Proof.lean", HOLLOW.replace("NAME", ex.name)), (base / "Example.lean", USES.replace("NAME", ex.name))])
        if said:
            return "NOT TRIED: " + said[:900]
    try:
        tricks_common.judge(command, folder, ex.name, address, words, widths)
    except SystemExit as why:
        return ("ok, refused: " if reason and reason in str(why) else "WRONG REASON: ") + " ".join(str(why).split())[:260]
    return "ok, accepted" if reason is None else "BAD: ACCEPTED"


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--function", choices=EXAMPLES, default="clear8")
    parser.add_argument("--elf", required=True, type=pathlib.Path)
    parser.add_argument("--dir", required=True, type=pathlib.Path)
    parser.add_argument("--work", required=True, type=pathlib.Path)
    parser.add_argument("--lean", required=True)
    parser.add_argument("trick", nargs="*")
    opts = parser.parse_args()
    ex = EXAMPLES[opts.function]
    address, words = check.function(opts.elf.read_bytes(), ex.name)
    assert words[ex.at] == ex.right, hex(words[ex.at])
    _, widths = check.written(opts.elf, ex.name)
    tricks, bad = opts.trick or tricks_of(ex), 0
    for trick in tricks:
        said = attempt(opts, ex, trick, address, words, widths)
        bad += not said.startswith("ok")
        print(f"{trick}: {said}", flush=True)
    print(f"{len(tricks)} tricks, {bad} bad", flush=True)
    return int(bad > 0)


if __name__ == "__main__":
    sys.exit(main())
