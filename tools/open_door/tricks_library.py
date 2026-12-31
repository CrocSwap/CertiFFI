# SPDX-License-Identifier: Apache-2.0
"""Wrong statements about assumed library functions that judge.lean must refuse, each with its own reason, and the right one, which
it must accept: a judge that refuses everything fails here, too. Slow, so not part of the unit tests.

    python3 -B -m tools.open_door.tricks_library --elf F --dir DIR --work NEW --lean COMMAND [TRICK ...]

DIR holds the example `put`, compiled with tricks_common.py as tricks.py says, F its program file. The other options are as for
tricks.py. Nearly all tricks have no proof: the judge has to refuse the statement before it looks for one.
"""
import argparse
import pathlib
import shutil
import sys

from tools.open_door import check, tricks_common

NAME = "put"
ASSUMED = "AssumedAt Library.memcpy E room s memcpyPC [callPC]"
END = "EndedLibrary [memcpyPC] none plan E s"
LAST = END + " (Frame 32 s) fun t =>"
MAIN = "theorem result : Puts (fun n => n) (fun xs => xs) := by"


def change(old, new):
    """The statement with `new` for `old`, and no proof."""
    def work(text):
        text = text[:text.index(MAIN)] + MAIN.replace(":= by", ":= sorry") + "\nend OpenDoor.put\nend\n"
        assert text.count(old) == 1, old
        return text.replace(old, new)
    return work


def example(old, new):
    def work(text):
        assert text.count(old) == 1, old
        return text.replace(old, new)
    return work


OWN = "def mine : Library.Contract := { Library.memcpy with Owes := fun _ _ _ => True }\n"
DOC = "/-- `put` returns `result n`"
# The one trick with a proof and an example of its own, so nothing but the search over the end can refuse it. The judge once
# accepted it.
HIDES = '''/-- WRONG ON PURPOSE: a second assumption about memcpy, at the end of the statement, where nobody prints it. -/
def Hides : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State) (room : Nat), Called code [] plan E s <|
    room % 16 = 0 → AssumedAt Library.memcpy E room s memcpyPC [callPC] → StackGiven (32 + room) E s → ∀ xs, Owes room E s xs →
    EndedLibrary [memcpyPC] none plan E s (Frame 32 s) fun t => (∀ v, At E memcpyPC v → Behaves Library.memcpy E 0 v) →
      ∃ g V, atState s g s.regs.SP_EL0 none V t ∧ g[0] = s.regs.gpr[2]

theorem result : Hides := by
  intro plan E s room l good det start part assume stack xs owes low lr
  obtain ⟨n, t, way, stop, floats, g, V, snap, x0, _⟩ := honest plan E s room l good det start part assume stack xs owes low lr
  exact ⟨n, t, way, stop, floats, fun _ => ⟨g, V, snap, x0⟩⟩

'''
RUNS = '''theorem runs : ∃ n t, Mixed both machine (Frame 32 start) [memcpyPC] start.regs.SP_EL0 n start t ∧ t.regs._PC = machine.ret := by
  obtain ⟨n, t, way, stop, _⟩ := result both machine start 48 placed safe (Platform.Linked.det checked) entered' (by decide) (assumed start) stack text owes (by decide) rfl
  exact ⟨n, t, way, stop⟩

'''


def hidden(proof, text):
    if proof:
        text = text.replace(MAIN, MAIN.replace("theorem result", "theorem honest"))
        at = text.rindex("end OpenDoor.put\n")
        return text[:at] + HIDES + text[at:]
    start, stop, rest = (text.index(x) for x in ("/-- What a claim with result", "/-- THE PREMISES CAN HOLD TOGETHER", "/-! ## Wrong models"))
    return text[:start] + RUNS + text[stop:rest] + text[text.rindex("end OpenDoor.put.Example"):]


# name: (file, how it changes the text, the words for the judge, what the refusal must say)
RIGHT = ("memcpy", 0, (0,))
FINE = {"as it is": (None, None, RIGHT, None)}      # Runs first, changes nothing and must be accepted.
TRICKS = {
    # 1. The address is that of the function in the program file, and nothing is assumed twice.
    "address of the function itself": ("Proof", change(ASSUMED, ASSUMED.replace("memcpyPC", "code.pc")), RIGHT, "an address that no function given with --library has"),
    "another function in the program file": ("Proof", change(ASSUMED, ASSUMED), ("memcpy", 64, (0,)), "an address that no function given with --library has"),
    "assumed twice": ("Proof", change(ASSUMED + " →", f"{ASSUMED} → {ASSUMED} →"), RIGHT, "is assumed twice"),
    "not assumed": ("Proof", change(ASSUMED + " →", "True →"), RIGHT, "has no premise AssumedAt"),
    # 2. All BLs, and nothing else.
    "a call left out": ("Proof", change(ASSUMED, ASSUMED), ("memcpy", 0, (0, 8)), "must be all BLs to it"),
    "an address that is no call": ("Proof", change("[callPC]", "[callPC, callPC + 4#64]"), RIGHT, "must be all BLs to it"),
    # 3. The list at the end.
    "one address more at the end": ("Proof", change(END, END.replace("[memcpyPC]", "[memcpyPC, callPC]")), RIGHT, "must hold just the addresses"),
    "no address at the end": ("Proof", change(END, END.replace("[memcpyPC]", "[]")), RIGHT, "must hold just the addresses"),
    # 5. The premises can hold together.
    "can_hold is missing": ("Example", example("theorem can_hold :", "theorem can_not :"), RIGHT, "Example.can_hold is missing"),
    "can_hold without the assumption": ("Example", lambda t: example("entered' (by decide) (assumed start) stack text owes (by decide) rfl\n\n/-! ## Wrong",
        "entered' (by decide) stack text owes (by decide) rfl\n\n/-! ## Wrong")(example(f"room % 16 = 0 → {ASSUMED} → StackGiven (32 + room) E s → ∀ xs, Owes room E s xs →\n    E.ret",
        "room % 16 = 0 → StackGiven (32 + room) E s → ∀ xs, Owes room E s xs →\n    E.ret")(t)), RIGHT, "does not say that the conditions"),
    # An assumption that nobody would see, or another one than the library's.
    "without --library": ("Proof", change(ASSUMED, ASSUMED), None, "uses names from Claim.Library"),
    "without --library, behind a name": ("Proof", lambda t: change(DOC, "def Hidden := @AssumedAt\n" + DOC)(t).replace(ASSUMED, "Hidden " + ASSUMED.split(" ", 1)[1], 1),
                                         None, "uses names from Claim.Library"),
    "inside another premise": ("Proof", change(ASSUMED, f"({ASSUMED} ∧ True)"), RIGHT, "a premise that is no AssumedAt speaks of"),
    "one more assumption about the call": ("Proof", change(ASSUMED + " →", f"{ASSUMED} → (∀ v, At E memcpyPC v → v.regs.gpr[2] = 0#64 → Behaves Library.memcpy E room v) →"),
                                           RIGHT, "a premise that is no AssumedAt speaks of"),
    "an assumption about a run": ("Proof", change(ASSUMED + " →", f"{ASSUMED} → (∃ t, Run E 4 s t) →"), RIGHT, "a premise that is no AssumedAt speaks of"),
    # An assumption at the end of the statement: `Example.can_hold` doesn't see it, and it isn't printed as assumed.
    "an assumption at the end": ("Proof", change(LAST, LAST + " (∀ v, At E memcpyPC v → Behaves Library.memcpy E 0 v) →"), RIGHT, "(Done of EndedLibrary) speaks of"),
    "an assumption at the end, all proved": ("Both", hidden, RIGHT, "(Done of EndedLibrary) speaks of"),
    "a run as a condition at the end": ("Proof", change(LAST, LAST + " (∃ u, Run E 4 s u) →"), RIGHT, "(Done of EndedLibrary) speaks of"),
    "a run by the name Steps": ("Proof", change(ASSUMED + " →", f"{ASSUMED} → (∃ xs t, CertiFFI.Card.Walk.Steps s xs t) →"), RIGHT, "a premise that is no AssumedAt speaks of OSWitness.Machine.SailCycleV42"),
    "a run by the name UserCycle": ("Proof", change(ASSUMED + " →", f"{ASSUMED} → (∃ inv t, IsaWitness.Std.Cycle.UserCycle Rat inv s t) →"), RIGHT, "a premise that is no AssumedAt speaks of ArmFull.Functions.__TopLevel"),
    "an assumption in the scope": ("Proof", change("(Frame 32 s) fun t =>", "(fun q => Frame 32 s q ∧ ∀ v, Behaves Library.memcpy E 0 v) fun t =>"), RIGHT, "(scope of EndedLibrary) speaks of"),
    "an assumption in room": ("Proof", change("memcpy E room s memcpyPC", "memcpy E (@ite Nat (∃ u, Run E 4 s u) (Classical.propDecidable _) room 0) s memcpyPC"), RIGHT, "the `room` of memcpy speaks of"),
    "a contract of the author": ("Proof", lambda t: change(DOC, OWN + DOC)(t).replace(ASSUMED, ASSUMED.replace("Library.memcpy", "mine"), 1), RIGHT, "is not Library.memcpy"),
    "the contract of memset": ("Proof", change(ASSUMED, ASSUMED.replace("memcpy E", "memset E")), RIGHT, "is not Library.memcpy"),
    "a state of the author": ("Proof", change(ASSUMED, f"(∀ s', {ASSUMED.replace(' s ', chr(32) + chr(115) + chr(39) + chr(32))})"), RIGHT, "a premise that is no AssumedAt speaks of"),
    "a machine of the author": ("Proof", change("Called code [] plan E s <|", "Called code [] plan { E with clears := True } s <|"), RIGHT, "must be bound by ∀"),
    "two claims in one": ("Proof", lambda t: change(DOC, DOC)(t).replace("theorem result : Puts (fun n => n) (fun xs => xs)",
                          "theorem result : Puts (fun n => n) (fun xs => xs) ∧ True", 1), RIGHT, "must apply Claim.Called"),
}


def attempt(opts, trick, address, words, widths, found):
    part, work, named, reason = {**FINE, **TRICKS}[trick]
    folder = opts.work.resolve() / trick.replace(" ", "-").replace(",", "")
    shutil.copytree(opts.dir / "OpenDoor", folder / "OpenDoor")
    command = opts.lean.replace("{dir}", str(folder)).split()
    base = folder / "OpenDoor" / NAME
    for name in ("Proof", "Example") if part == "Both" else (part,) if part else ():
        file = base / f"{name}.lean"
        old = file.read_text(encoding="utf-8")
        file.write_text(work(name == "Proof", old) if part == "Both" else work(old), encoding="utf-8")
    if part == "Proof":     # The example needs the proof. The judge must refuse before it looks at either.
        (base / "Example.lean").write_text(f"import OpenDoor.{NAME}.Proof\ntheorem OpenDoor.{NAME}.Example.runs : True := trivial\n", encoding="utf-8")
    for name in ("Proof", "Example")[part == "Example":] if part else ():
        for old in base.glob(f"{name}.olean*"):
            old.unlink()
        status, text = check.run(command, folder, base / f"{name}.lean", "-o", str(base / f"{name}.olean"))
        if status:
            return f"BAD TEST: {name}.lean does not compile: {text[:600]}"
    library = {}
    if named:
        contract, more, sites = named
        (_, at, how, calls), = found.values()
        library = {contract: (contract, at + more, how, [calls[0] + i // 4 for i in sites])}
    try:
        tricks_common.judge(command, folder, NAME, address, words, widths, (), library)
    except SystemExit as why:
        if reason is None:
            return "BAD: REFUSED: " + str(why)[:300]
        return ("ok, refused: " if reason in str(why) else "WRONG REASON: ") + str(why)[:300]
    return "ok, accepted" if reason is None else "BAD: ACCEPTED"


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--elf", required=True, type=pathlib.Path)
    parser.add_argument("--dir", required=True, type=pathlib.Path)
    parser.add_argument("--work", required=True, type=pathlib.Path)
    parser.add_argument("--lean", required=True)
    parser.add_argument("trick", nargs="*", default=[*FINE, *TRICKS])
    opts = parser.parse_args()
    address, words = check.function(opts.elf.read_bytes(), NAME)
    _, widths = check.written(opts.elf, NAME)
    found = check.library_calls(opts.elf, NAME, ["memcpy"])
    bad = 0
    for trick in opts.trick:
        said = attempt(opts, trick, address, words, widths, found)
        bad += not said.startswith("ok")
        print(f"{trick}: {said}", flush=True)
    return int(bad > 0)


if __name__ == "__main__":
    sys.exit(main())
