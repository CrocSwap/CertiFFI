# SPDX-License-Identifier: Apache-2.0
"""Trials for the reviewed descriptions of the library (`reviewedNames` in judge.lean): when may `check` say that what a function does comes from the library's reviewed list? This needs Lean and the built library.

    python3 -B -m tools.open_door.tricks_reviewed --dir EMPTY_FOLDER --lean "COMMAND {dir}"

The function is made up: it calls strtod (or another function, see `told`), then g, and returns. Nothing is proved: the judge looks at the statement first. Every statement here is accepted, for an author may describe a function in words of their own.
What counts is whether `reviewed [NAME]` stands in the answer. Each wrong case differs from a right one in ONE point."""
import argparse
import json
import pathlib
import sys

from . import check, joint, listing
from .tricks_common import ask
from .tricks_joint import record

PLACE, STRTOD, G = 0x10001000, 0x10002000, 0x10003000
bl = lambda at, to: 0x94000000 | (to - at) // 4 & 0x3ffffff
WORDS = [bl(PLACE, STRTOD), bl(PLACE + 4, G), 0xD65F03C0]
FIELDS = {"arrays": "[⟨1, .reg 0, .upTo [(0, 0)] none, .read⟩]", "inputs": "[⟨1, 0, 64, []⟩]", "library": "true", "answer": ".void", "float": "some 64", "allowed": "fun c _ => c.x 1 = 0#64"}
HEAD = """import CertiFFI.Card.Entry.CallSafety.LibraryDescribed
import CertiFFI.Card.Entry.CallSafety.LibraryDescribedLock
import OpenDoor.w
noncomputable section
namespace OpenDoor.trials
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option autoImplicit false
abbrev F : Type := List (BitVec (1 * 8)) → BitVec 64
def gSays : Described := { answer := .bits 0 0 64, allowed := fun _ _ => True }
/-- The author's own: another field, the same text, and the same last name in another namespace. -/
def changedSays : Described := """ + record(FIELDS | {"allowed": "fun _ _ => True"}) + """
def sameSays : Described := """ + record(FIELDS) + """
def sameAnswer (f : F) (_ : Seen []) (m : Held [] sameSays.arrays [] false []) : Gives .void (some 64) [] sameSays.arrays [] := ⟨(), f m.arrays.1, ⟨(), ((), ()), (), (), (), ()⟩, []⟩
namespace Library.C
def strtodSays : Described := """ + record(FIELDS) + """
def strtodAnswer (f : F) (_ : Seen []) (m : Held [] strtodSays.arrays [] false []) : Gives .void (some 64) [] strtodSays.arrays [] := ⟨(), f m.arrays.1, ⟨(), ((), ()), (), (), (), ()⟩, []⟩
end Library.C
"""
LIB = "_root_.CertiFFI.Card.Entry.CallSafety.Claim.Library.C."
SAYS, MODEL, ANSWER = LIB + "strtodSays", LIB + "strtodModel", LIB + "strtodAnswer"
CLOCK, CLOCK_SAYS, TIME = LIB + "clockGettimeModel", LIB + "clockGettimeSays", "BitVec 64 × BitVec 64"
LOCK, UNLOCK = LIB + "mutexLock", LIB + "mutexUnlock"
ANY = "(fun _ _ _ => True)"
SYSTEM, ERRNO = {"outside": ".system .none"}, {"errno": "true"}         # `errno`: of the header, for a description that tells the value.


def cases():
    """{name: (which functions the program calls, its definitions, is it reviewed, whether g uses the numbers of strtod)}. The functions are the key of FACTS."""
    def stated(models, choice="F", says=SAYS, more={}, two=False):
        more, head_more = {k: v for k, v in more.items() if k != "errno"}, {k: v for k, v in more.items() if k == "errno"}
        entries = [{"entry": f".at_ {STRTOD:#x}", "room": "16384", "calls": f"[{PLACE:#x}]", "says": f".described {says}"} | more]
        entries += [{"entry": f".at_ {G:#x}", "room": "64", "calls": f"[{PLACE + 4:#x}]", "says": ".described gSays"}] if two else []
        head = {"code": "fun _ => OpenDoor.w.code", "vectors": ".float [] (some 64)", "free18": "true", "kept": "18", "answer": ".void", "assumed": "[" + ", ".join(map(record, entries)) + "]"} | head_more
        return (f"def header_NAME : Header := {record(head)}\ndef NAME : Prop := CertifiedJoint header_NAME (Choice := {choice}) .fixed .back ({models}) [] [] "
                "(fun _ _ => True) (fun _ _ => 16400) 16400 none (fun _ _ _ _ => True)\n")

    one = lambda *a, **b: stated(*a, **b)
    two = lambda *a, **b: stated(*a, two=True, **b)
    return {
        # Right: both forms, one part of a product, written with .1, with a pattern, and deeper inside.
        "model": ("strtod", one(f"fun f => ({MODEL} f, ())"), True, False),
        "answer": ("strtod", one(f"fun f => (exactly ({ANSWER} f), ())"), True, False),
        "two_parts": ("both", two(f"fun c => ({MODEL} c.1, (fun _ _ out => c.2 out), ())", "F × (Gives (.bits 0 0 64) none [] [] [] → Prop)"), True, False),
        "pattern": ("both", two(f"fun (n, f) => ({MODEL} f, (fun _ _ _ => n = 1), ())", "Nat × F"), True, False),
        "deeper": ("strtod", one(f"fun c => ({MODEL} c.2.1, ())", "Nat × F × Bool"), True, False),
        "g_open": ("both", two(f"fun f => ({MODEL} f, {ANY}, ())"), True, False),
        # An own description or an own model.
        "changed_field": ("strtod", one("fun f => (exactly (fun _ m => ⟨(), f m.arrays.1, ⟨(), ((), ()), (), (), (), ()⟩, []⟩), ())", says="changedSays"), False, False),
        "same_text": ("strtod", one("fun f => (exactly (sameAnswer f), ())", says="sameSays"), False, False),
        "same_text_for_the_model": ("strtod", one("fun f => (exactly (sameAnswer f), ())"), False, False),
        "own_model": ("strtod", one(f"fun _ => ({ANY}, ())"), False, False),
        "model_and_more": ("strtod", one(f"fun f => ((fun c m out => {MODEL} f c m out ∧ f [0] = 0), ())"), False, False),
        "same_last_name": ("strtod", one("fun f => (exactly (OpenDoor.trials.Library.C.strtodAnswer f), ())", says="OpenDoor.trials.Library.C.strtodSays"), False, False),
        # The library's own names, but the number is not free.
        "fixed": ("strtod", one(f"fun _ => ({MODEL} (fun _ => 0), ())", "Unit"), False, False),
        "fixed_beside_a_choice": ("strtod", one(f"fun _ => ({MODEL} (fun _ => 0), ())"), False, False),
        "smaller_type": ("strtod", one(f"fun f => ({MODEL} f.1, ())", "{f : F // f [49, 46, 53, 0] = 0x3ff8000000000000}"), False, False),
        "smaller_type_in_a_product": ("strtod", one(f"fun c => ({MODEL} c.2.1, ())", "Nat × {f : F // f [0] = 0}"), False, False),
        "changed_f": ("strtod", one(f"fun f => ({MODEL} (fun text => f text &&& 1), ())"), False, False),
        "one_of_two": ("strtod", one(f"fun c => ({MODEL} (if c.1 then c.2 else fun _ => 0), ())", "Bool × F"), False, False),
        # g is described with the numbers of strtod: strtod stays free, and the answer says it of g.
        "g_uses_it": ("both", two(f"fun f => ({MODEL} f, (fun _ _ out => out.result = f [49, 46, 53, 0]), ())"), True, True),
        "g_uses_it_in_a_product": ("both", two(f"fun c => ({MODEL} c.1, (fun _ _ out => out.result = c.1 [0] + c.2), ())", "F × BitVec 64"), True, True),
        # The three with system calls: nothing is open, and `outside` belongs to what somebody has read.
        **{name: (name, one(f"fun _ => ({LIB}{front}Model, ())", "Unit", f"{LIB}{front}Says", more), True, False) for name, front, more in
           (("getpriority", "getpriorityKeepsErrno", SYSTEM | ERRNO), ("setpriority", "setpriorityKeepsErrno", SYSTEM | ERRNO), ("epoll_ctl", "epollCtl", SYSTEM))},
        "getpriority_quiet": ("getpriority", one(f"fun _ => ({LIB}getpriorityKeepsErrnoModel, ())", "Unit", f"{LIB}getpriorityKeepsErrnoSays", ERRNO), False, False),
        "getpriority_fixed": ("getpriority", one("fun _ => ((fun _ _ out => out.result = 0#32), ())", "Unit", f"{LIB}getpriorityKeepsErrnoSays", SYSTEM | ERRNO), False, False),
        "getpriority_and_more": ("getpriority", one(f"fun _ => ((fun c m out => {LIB}getpriorityKeepsErrnoModel c m out ∧ out.result = 0#32), ())", "Unit", f"{LIB}getpriorityKeepsErrnoSays", SYSTEM | ERRNO), False, False),
        "epoll_ctl_answers_0": ("epoll_ctl", one("fun _ => ((fun _ _ out => out.result = 0#32), ())", "Unit", f"{LIB}epollCtlSays", SYSTEM), False, False),
        "setpriority_changed_field": ("setpriority", one(f"fun _ => ({LIB}setpriorityKeepsErrnoModel, ())", "Unit", f"{{ {LIB}setpriorityKeepsErrnoSays with inputs := [⟨0, 0, 32, []⟩, ⟨1, 0, 32, []⟩] }}", SYSTEM | ERRNO), False, False),
        "description_of_another": ("setpriority", one(f"fun _ => ({LIB}getpriorityKeepsErrnoModel, ())", "Unit", f"{LIB}getpriorityKeepsErrnoSays", SYSTEM | ERRNO), False, False),
        # The clock: a time is a pair, so both its numbers must be free, each by itself.
        "clock": ("clock_gettime", one(f"fun now => ({CLOCK} now, ())", TIME, CLOCK_SAYS, SYSTEM), True, False),
        "clock_pattern": ("clock_gettime", one(f"fun (a, b) => ({CLOCK} (a, b), ())", TIME, CLOCK_SAYS, SYSTEM), True, False),
        "clock_in_a_product": ("clock_gettime", one(f"fun c => ({CLOCK} c.2.1, ())", f"BitVec 64 × ({TIME}) × Bool", CLOCK_SAYS, SYSTEM), True, False),
        "clock_and_g": ("clock_both", two(f"fun now => ({CLOCK} now, {ANY}, ())", TIME, CLOCK_SAYS, SYSTEM), True, False),
        "clock_g_uses_nanoseconds": ("clock_both", two(f"fun now => ({CLOCK} now, (fun _ _ out => out.result = now.2), ())", TIME, CLOCK_SAYS, SYSTEM), True, True),
        "clock_fixed": ("clock_gettime", one(f"fun _ => ({CLOCK} (0, 0), ())", "Unit", CLOCK_SAYS, SYSTEM), False, False),
        "clock_fixed_beside_a_choice": ("clock_gettime", one(f"fun _ => ({CLOCK} (0, 0), ())", TIME, CLOCK_SAYS, SYSTEM), False, False),
        "clock_no_nanoseconds": ("clock_gettime", one(f"fun now => ({CLOCK} (now.1, 0), ())", TIME, CLOCK_SAYS, SYSTEM), False, False),
        "clock_one_number_twice": ("clock_gettime", one(f"fun now => ({CLOCK} (now.1, now.1), ())", TIME, CLOCK_SAYS, SYSTEM), False, False),
        "clock_one_number": ("clock_gettime", one(f"fun n => ({CLOCK} (n, n), ())", "BitVec 64", CLOCK_SAYS, SYSTEM), False, False),
        "clock_changed": ("clock_gettime", one(f"fun now => ({CLOCK} (now.1, now.2 &&& 1), ())", TIME, CLOCK_SAYS, SYSTEM), False, False),
        "clock_smaller_type": ("clock_gettime", one(f"fun now => ({CLOCK} now.1, ())", "{now : " + TIME + " // now.2 = 0}", CLOCK_SAYS, SYSTEM), False, False),
        "clock_and_more": ("clock_gettime", one(f"fun now => ((fun c m out => {CLOCK} now c m out ∧ out.result = 0#32), ())", TIME, CLOCK_SAYS, SYSTEM), False, False),
        "clock_other_clock": ("clock_gettime", one(f"fun now => ({CLOCK} now, ())", TIME, f"{{ {CLOCK_SAYS} with allowed := fun _ _ => True }}", SYSTEM), False, False),
        "clock_at_two_places": ("clock_twice", one(f"fun now => ({CLOCK} now, ())", TIME, CLOCK_SAYS, SYSTEM | {"calls": f"[{PLACE:#x}, {PLACE + 4:#x}]"}), False, False),
        "clock_call_and_jump": ("clock_jump", one(f"fun now => ({CLOCK} now, ())", TIME, CLOCK_SAYS, SYSTEM | {"jumps": f"[{PLACE + 4:#x}]"}), False, False),
        "clock_exchanged": ("clock_gettime", one(f"fun now => ({CLOCK} (now.2, now.1), ())", TIME, CLOCK_SAYS, SYSTEM), False, False),          # Harmless, but not the form that the judge knows.
        # The lock: nothing is open.
        "lock": ("pthread_mutex_lock", one(f"fun _ => ({LOCK}Model, ())", "Unit", LOCK + "Says", SYSTEM), True, False),
        "unlock": ("pthread_mutex_unlock", one(f"fun _ => ({UNLOCK}Model, ())", "Unit", UNLOCK + "Says", SYSTEM), True, False),
        "lock_any_answer": ("pthread_mutex_lock", one(f"fun _ => ({ANY}, ())", "Unit", LOCK + "Says", SYSTEM), False, False),
        "lock_free_afterwards": ("pthread_mutex_lock", one(f"fun _ => ((fun c m out => {LOCK}Model c m out ∧ out.left.blocks.1.1[0] = 1#32), ())", "Unit", LOCK + "Says", SYSTEM), False, False),
        "lock_any_kind": ("pthread_mutex_lock", one(f"fun _ => ({LOCK}Model, ())", "Unit", f"{{ {LOCK}Says with allowed := fun _ _ => True }}", SYSTEM), False, False),
        "unlock_as_lock": ("pthread_mutex_lock", one(f"fun _ => ({UNLOCK}Model, ())", "Unit", UNLOCK + "Says", SYSTEM), False, False),
        "trylock": ("pthread_mutex_trylock", one(f"fun _ => ({LOCK}Model, ())", "Unit", LOCK + "Says", SYSTEM), False, False),
        # What stands beside the description.
        "other_name": ("atof", one(f"fun f => ({MODEL} f, ())"), False, False),
        "system_calls": ("strtod", one(f"fun f => ({MODEL} f, ())", more={"outside": ".system .none"}), False, False),
        "own_function": ("own", one(f"fun f => ({MODEL} f, ())"), False, False),
    }


def first(kind):
    """The name of the function that is called first."""
    return {"both": "strtod", "own": "strtod", "clock_both": "clock_gettime", "clock_twice": "clock_gettime", "clock_jump": "clock_gettime"}.get(kind, kind)


def told(kind):
    """What the judge learns about the program: the functions that it calls, and those whose code the file itself has."""
    far = [dict(name=first(kind), contract="", start=STRTOD, calls=[PLACE] + [PLACE + 4] * (kind == "clock_twice"), inner=[], jumps=[PLACE + 4] * (kind == "clock_jump"))]
    far += [dict(name="g", contract="", start=G, calls=[PLACE + 4], inner=[], jumps=[])] if kind in ("both", "clock_both") else []
    return joint.facts(None, False, {}, far, False, codes={"w": (PLACE, WORDS)}, own=["strtod"] if kind == "own" else [])


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--dir", required=True, type=pathlib.Path)
    parser.add_argument("--lean", required=True)
    opts = parser.parse_args()
    folder, tried, answers = opts.dir.resolve(), cases(), {}
    (folder / "OpenDoor").mkdir(parents=True, exist_ok=True)
    texts = {"w": listing.lean("w", PLACE, WORDS, listing.rows_of("w", WORDS)[0], "0" * 64),
             "trials": HEAD + "\n".join(body.replace("NAME", name) for name, (_, body, _, _) in tried.items()) + "\nend OpenDoor.trials\nend\n"}
    command = opts.lean.replace("{dir}", str(folder)).split()
    for name, text in texts.items():
        part = folder / "OpenDoor" / f"{name}.lean"
        part.write_text(text, encoding="utf-8")
        status, said = check.run(command, folder, part, "-o", str(part.with_suffix(".olean")))
        if status:
            raise SystemExit(f"NOT TRIED: {part.name} does not compile:\n{said[:4000]}")
    for kind in dict.fromkeys(kind for kind, *_ in tried.values()):
        _, said = ask(command, folder, "--joint-forms", ["OpenDoor.w", "OpenDoor.trials"], "OpenDoor.w.code", "", told(kind), *(f"OpenDoor.trials.{name}" for name, (its, *_) in tried.items() if its == kind))
        try:
            answers |= {x["name"].rsplit(".", 1)[1]: x["said"] for x in json.loads(said.strip().splitlines()[-1])}
        except (ValueError, TypeError, IndexError):
            raise SystemExit("NOT TRIED: the judging program broke off:\n" + said[-3000:])
    bad = 0
    for name, (kind, _, reviewed, uses) in tried.items():
        got = " ".join(answers.get(name, "no answer").split())
        right = got.startswith("accepted: ") and (f"reviewed [{first(kind)}]" in got) == reviewed and ("reviewed [" in got) == reviewed and (f"uses the answers of others [(g, [{first(kind)}])]" in got) == uses
        bad += not right
        print(f"{'ok' if right else 'BAD'} {name}: {got[:500]}")
    print(f"END: {len(tried)} trials, " + ("all as expected" if not bad else f"{bad} BAD"))
    return int(bad > 0)


if __name__ == "__main__":
    sys.exit(main())
