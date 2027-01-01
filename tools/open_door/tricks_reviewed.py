# SPDX-License-Identifier: Apache-2.0
"""Trials for the reviewed descriptions of the library (`reviewedNames` in judge.lean): when may `check` say that what a function does comes from the library's reviewed list? This needs Lean and the built library.

    python3 -B -m tools.open_door.tricks_reviewed --dir EMPTY_FOLDER --lean "COMMAND {dir}"

The function is made up: it calls strtod (or another function, see `told`), then g, and returns. Nothing is proved: the judge looks at the statement first. Nearly every statement here is accepted, for an author may describe a function in words of their own; for a refused one the text of the refusal stands in the place of yes or no.
What counts is whether `reviewed [NAME]` stands in the answer. Each wrong case differs from a right one in ONE point.
One function with several entries (`several`): each entry is told by its calls, and one can be reviewed while another is not."""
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
import CertiFFI.Card.Entry.CallSafety.LibraryDescribedPrint
import CertiFFI.Card.Entry.CallSafety.LibraryDescribedErase
import CertiFFI.Card.Entry.CallSafety.LibraryDescribedCopy
import CertiFFI.Card.Entry.CallSafety.LibraryDescribedFormat
import CertiFFI.Card.Entry.CallSafety.LibraryDescribedText
import CertiFFI.Card.Entry.CallSafety.LibraryDescribedClose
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
def lineFormat : List (BitVec 8) := [0x25#8, 0x64#8, 0x0a#8]
def printSays : Described := _root_.CertiFFI.Card.Entry.CallSafety.Claim.Library.C.fprintfChkSays lineFormat
namespace Library.C
def strtodSays : Described := """ + record(FIELDS) + """
def strtodAnswer (f : F) (_ : Seen []) (m : Held [] strtodSays.arrays [] false []) : Gives .void (some 64) [] strtodSays.arrays [] := ⟨(), f m.arrays.1, ⟨(), ((), ()), (), (), (), ()⟩, []⟩
end Library.C
"""
LIB = "_root_.CertiFFI.Card.Entry.CallSafety.Claim.Library.C."
SAYS, MODEL, ANSWER = LIB + "strtodSays", LIB + "strtodModel", LIB + "strtodAnswer"
CLOCK, CLOCK_SAYS, TIME = LIB + "clockGettimeModel", LIB + "clockGettimeSays", "BitVec 64 × BitVec 64"
LOCK, UNLOCK = LIB + "mutexLock", LIB + "mutexUnlock"
PRINT, PUT = LIB + "fprintfChk", LIB + "fputc"
ERASE = LIB + "explicitBzeroChk"
COPY = LIB + "memcpyChk"
LINE = LIB + "vsnprintfChk"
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

    def several(kind, entries, models, reviewed, choice="Unit", more={}):
        """A function with one entry for each of `entries` (what the entry says; the entry has the call with its number, if it doesn't give `calls`). `reviewed`: what must stand in the answer of an accepted statement (with ! in front: what must not), or the text of the refusal."""
        full = [{"entry": f".at_ {STRTOD:#x}", "room": "16384", "calls": f"[{PLACE + 4 * i:#x}]", "outside": ".system .none"} | ({"says": f".described {one}"} if isinstance(one, str) else one) for i, one in enumerate(entries)]
        head = {"code": "fun _ => OpenDoor.w.code", "vectors": ".float [] (some 64)", "free18": "true", "kept": "18", "answer": ".void", "assumed": "[" + ", ".join(map(record, full)) + "]"} | more
        return kind, (f"def header_NAME : Header := {record(head)}\ndef NAME : Prop := CertifiedJoint header_NAME (Choice := {choice}) .fixed .back (fun c => ({', '.join(models)}, ())) [] [] "
                      "(fun _ _ => True) (fun _ _ => 16400) 16400 none (fun _ _ _ _ => True)\n"), reviewed, False

    at = lambda who, *calls: f"{who} (where it is called at {', '.join(f'{PLACE + 4 * i:#x}' for i in calls)})"
    form = lambda text: "[" + ", ".join(f"{ord(c):#04x}#8" for c in text) + "]"
    line, byte = f"({PRINT}Says {form('%d' + chr(10))})", f"({PRINT}Says {form('%02x ')})"
    line_model, byte_model = f"{PRINT}Model {form('%d' + chr(10))}", f"{PRINT}Model {form('%02x ')}"
    put, own_put, own_answer = f"{PUT}Says", f"{{ {PUT}Says with allowed := fun _ _ => True }}", "(fun _ _ out => out.result = 10#32)"
    third, fourth = ({"calls": f"[{PLACE + 4 * i:#x}]"} for i in (2, 3))
    put_third, own_third, put_fourth, own_fourth = (place | {"says": f".described {one}"} for place in (third, fourth) for one in (put, own_put))
    pointer = {"entry": ".behind (.reg 1)", "room": "64", "calls": f"[{PLACE:#x}]", "says": ".described { gSays with library := true }"}
    strlen = {"entry": f".at_ {G:#x}", "room": "512", "calls": f"[{PLACE + 4:#x}]", "outside": ".quiet", "says": ".library .strlen"}
    tenfold = "{ inputs := [⟨0, 0, 32, []⟩], library := true, answer := .bits 0 0 32, allowed := fun _ _ => True }"
    gives = lambda k: f"(fun s _ out => out.result = (s.x 0).setWidth 32 * {k}#32)"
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
           (("getpriority", "getpriorityKeepsErrno", SYSTEM | ERRNO), ("setpriority", "setpriorityKeepsErrno", SYSTEM | ERRNO), ("epoll_ctl", "epollCtl", SYSTEM), ("write", "write", SYSTEM))},
        "getpriority_quiet": ("getpriority", one(f"fun _ => ({LIB}getpriorityKeepsErrnoModel, ())", "Unit", f"{LIB}getpriorityKeepsErrnoSays", ERRNO), False, False),
        "getpriority_fixed": ("getpriority", one("fun _ => ((fun _ _ out => out.result = 0#32), ())", "Unit", f"{LIB}getpriorityKeepsErrnoSays", SYSTEM | ERRNO), False, False),
        "getpriority_and_more": ("getpriority", one(f"fun _ => ((fun c m out => {LIB}getpriorityKeepsErrnoModel c m out ∧ out.result = 0#32), ())", "Unit", f"{LIB}getpriorityKeepsErrnoSays", SYSTEM | ERRNO), False, False),
        "epoll_ctl_answers_0": ("epoll_ctl", one("fun _ => ((fun _ _ out => out.result = 0#32), ())", "Unit", f"{LIB}epollCtlSays", SYSTEM), False, False),
        "write_takes_all": ("write", one("fun _ => ((fun _ m out => out.result = BitVec.ofNat 64 m.arrays.1.length), ())", "Unit", f"{LIB}writeSays", SYSTEM), False, False),
        "write_and_more": ("write", one(f"fun _ => ((fun c m out => {LIB}writeModel c m out ∧ out.result ≠ 0#64), ())", "Unit", f"{LIB}writeSays", SYSTEM), False, False),
        "write_quiet": ("write", one(f"fun _ => ({LIB}writeModel, ())", "Unit", f"{LIB}writeSays"), False, False),
        # The one that erases: no system call. Reviewed only with all that the caller owes and with the library's own model.
        "erase": ("__explicit_bzero_chk", one(f"fun _ => ({ERASE}Model, ())", "Unit", f"{ERASE}Says"), True, False),
        "erase_with_system_calls": ("__explicit_bzero_chk", one(f"fun _ => ({ERASE}Model, ())", "Unit", f"{ERASE}Says", SYSTEM), False, False),
        "erase_owes_nothing_about_the_room": ("__explicit_bzero_chk", one(f"fun _ => ({ERASE}Model, ())", "Unit", f"{{ {ERASE}Says with allowed := fun c _ => c.x 0 ≠ 0#64 }}"), False, False),
        "erase_other_bytes": ("__explicit_bzero_chk", one("fun _ => ((fun _ m out => out.fresh = [] ∧ out.left.arrays.1 = List.replicate m.arrays.1.length 255#8), ())", "Unit", f"{ERASE}Says"), False, False),
        "erase_by_another_name": ("explicit_bzero", one(f"fun _ => ({ERASE}Model, ())", "Unit", f"{ERASE}Says"), False, False),
        # The one that copies: no system call. Reviewed only with all that the caller owes and with the library's own model.
        "copy": ("__memcpy_chk", one(f"fun _ => ({COPY}Model, ())", "Unit", f"{COPY}Says"), True, False),
        "copy_with_system_calls": ("__memcpy_chk", one(f"fun _ => ({COPY}Model, ())", "Unit", f"{COPY}Says", SYSTEM), False, False),
        "copy_owes_nothing_about_the_room": ("__memcpy_chk", one(f"fun _ => ({COPY}Model, ())", "Unit", f"{{ {COPY}Says with allowed := fun c m => c.x 0 ≠ 0#64 ∧ c.x 1 ≠ 0#64 ∧ m.arrays.1.length = m.arrays.2.1.length }}"), False, False),
        "copy_other_answer": ("__memcpy_chk", one("fun _ => ((fun c m out => out.fresh = [] ∧ out.result = c.x 1 ∧ out.left.arrays.1 = m.arrays.2.1), ())", "Unit", f"{COPY}Says"), False, False),
        "copy_by_another_name": ("memcpy", one(f"fun _ => ({COPY}Model, ())", "Unit", f"{COPY}Says"), False, False),
        # The ten for texts and bytes: no system call. And close, which makes one.
        "strncmp": ("strncmp", one(f"fun _ => ({LIB}strncmpModel, ())", "Unit", f"{LIB}strncmpSays"), True, False),
        "strncmp_other_outside": ("strncmp", one(f"fun _ => ({LIB}strncmpModel, ())", "Unit", f"{LIB}strncmpSays", SYSTEM), False, False),
        "strncmp_and_more": ("strncmp", one(f"fun _ => ((fun c m out => {LIB}strncmpModel c m out ∧ out.result = 0#32), ())", "Unit", f"{LIB}strncmpSays"), False, False),
        "strncmp_owes_nothing": ("strncmp", one(f"fun _ => ({LIB}strncmpModel, ())", "Unit", f"{{ {LIB}strncmpSays with allowed := fun _ _ => True }}"), False, False),
        "strncpy": ("strncpy", one(f"fun _ => ({LIB}strncpyModel, ())", "Unit", f"{LIB}strncpySays"), True, False),
        "strncpy_other_outside": ("strncpy", one(f"fun _ => ({LIB}strncpyModel, ())", "Unit", f"{LIB}strncpySays", SYSTEM), False, False),
        "strncpy_and_more": ("strncpy", one(f"fun _ => ((fun c m out => {LIB}strncpyModel c m out ∧ out.result = 0#64), ())", "Unit", f"{LIB}strncpySays"), False, False),
        "strncpy_owes_nothing": ("strncpy", one(f"fun _ => ({LIB}strncpyModel, ())", "Unit", f"{{ {LIB}strncpySays with allowed := fun _ _ => True }}"), False, False),
        "strcpyChk": ("__strcpy_chk", one(f"fun _ => ({LIB}strcpyChkModel, ())", "Unit", f"{LIB}strcpyChkSays"), True, False),
        "strcpyChk_other_outside": ("__strcpy_chk", one(f"fun _ => ({LIB}strcpyChkModel, ())", "Unit", f"{LIB}strcpyChkSays", SYSTEM), False, False),
        "strcpyChk_and_more": ("__strcpy_chk", one(f"fun _ => ((fun c m out => {LIB}strcpyChkModel c m out ∧ out.result = 0#64), ())", "Unit", f"{LIB}strcpyChkSays"), False, False),
        "strcpyChk_owes_nothing": ("__strcpy_chk", one(f"fun _ => ({LIB}strcpyChkModel, ())", "Unit", f"{{ {LIB}strcpyChkSays with allowed := fun _ _ => True }}"), False, False),
        "strcatChk": ("__strcat_chk", one(f"fun _ => ({LIB}strcatChkModel, ())", "Unit", f"{LIB}strcatChkSays"), True, False),
        "strcatChk_other_outside": ("__strcat_chk", one(f"fun _ => ({LIB}strcatChkModel, ())", "Unit", f"{LIB}strcatChkSays", SYSTEM), False, False),
        "strcatChk_and_more": ("__strcat_chk", one(f"fun _ => ((fun c m out => {LIB}strcatChkModel c m out ∧ out.result = 0#64), ())", "Unit", f"{LIB}strcatChkSays"), False, False),
        "strcatChk_owes_nothing": ("__strcat_chk", one(f"fun _ => ({LIB}strcatChkModel, ())", "Unit", f"{{ {LIB}strcatChkSays with allowed := fun _ _ => True }}"), False, False),
        "strncpyChk": ("__strncpy_chk", one(f"fun _ => ({LIB}strncpyChkModel, ())", "Unit", f"{LIB}strncpyChkSays"), True, False),
        "strncpyChk_other_outside": ("__strncpy_chk", one(f"fun _ => ({LIB}strncpyChkModel, ())", "Unit", f"{LIB}strncpyChkSays", SYSTEM), False, False),
        "strncpyChk_and_more": ("__strncpy_chk", one(f"fun _ => ((fun c m out => {LIB}strncpyChkModel c m out ∧ out.result = 0#64), ())", "Unit", f"{LIB}strncpyChkSays"), False, False),
        "strncpyChk_owes_nothing": ("__strncpy_chk", one(f"fun _ => ({LIB}strncpyChkModel, ())", "Unit", f"{{ {LIB}strncpyChkSays with allowed := fun _ _ => True }}"), False, False),
        "memsetChk": ("__memset_chk", one(f"fun _ => ({LIB}memsetChkModel, ())", "Unit", f"{LIB}memsetChkSays"), True, False),
        "memsetChk_other_outside": ("__memset_chk", one(f"fun _ => ({LIB}memsetChkModel, ())", "Unit", f"{LIB}memsetChkSays", SYSTEM), False, False),
        "memsetChk_and_more": ("__memset_chk", one(f"fun _ => ((fun c m out => {LIB}memsetChkModel c m out ∧ out.result = 0#64), ())", "Unit", f"{LIB}memsetChkSays"), False, False),
        "memsetChk_owes_nothing": ("__memset_chk", one(f"fun _ => ({LIB}memsetChkModel, ())", "Unit", f"{{ {LIB}memsetChkSays with allowed := fun _ _ => True }}"), False, False),
        "memchr": ("memchr", one(f"fun _ => ({LIB}memchrModel, ())", "Unit", f"{LIB}memchrSays"), True, False),
        "memchr_other_outside": ("memchr", one(f"fun _ => ({LIB}memchrModel, ())", "Unit", f"{LIB}memchrSays", SYSTEM), False, False),
        "memchr_and_more": ("memchr", one(f"fun _ => ((fun c m out => {LIB}memchrModel c m out ∧ out.result = 0#64), ())", "Unit", f"{LIB}memchrSays"), False, False),
        "memchr_owes_nothing": ("memchr", one(f"fun _ => ({LIB}memchrModel, ())", "Unit", f"{{ {LIB}memchrSays with allowed := fun _ _ => True }}"), False, False),
        "strrchr": ("strrchr", one(f"fun _ => ({LIB}strrchrModel, ())", "Unit", f"{LIB}strrchrSays"), True, False),
        "strrchr_other_outside": ("strrchr", one(f"fun _ => ({LIB}strrchrModel, ())", "Unit", f"{LIB}strrchrSays", SYSTEM), False, False),
        "strrchr_and_more": ("strrchr", one(f"fun _ => ((fun c m out => {LIB}strrchrModel c m out ∧ out.result = 0#64), ())", "Unit", f"{LIB}strrchrSays"), False, False),
        "strrchr_owes_nothing": ("strrchr", one(f"fun _ => ({LIB}strrchrModel, ())", "Unit", f"{{ {LIB}strrchrSays with allowed := fun _ _ => True }}"), False, False),
        "strstr": ("strstr", one(f"fun _ => ({LIB}strstrModel, ())", "Unit", f"{LIB}strstrSays"), True, False),
        "strstr_other_outside": ("strstr", one(f"fun _ => ({LIB}strstrModel, ())", "Unit", f"{LIB}strstrSays", SYSTEM), False, False),
        "strstr_and_more": ("strstr", one(f"fun _ => ((fun c m out => {LIB}strstrModel c m out ∧ out.result = 0#64), ())", "Unit", f"{LIB}strstrSays"), False, False),
        "strstr_owes_nothing": ("strstr", one(f"fun _ => ({LIB}strstrModel, ())", "Unit", f"{{ {LIB}strstrSays with allowed := fun _ _ => True }}"), False, False),
        "strcspn": ("strcspn", one(f"fun _ => ({LIB}strcspnModel, ())", "Unit", f"{LIB}strcspnSays"), True, False),
        "strcspn_other_outside": ("strcspn", one(f"fun _ => ({LIB}strcspnModel, ())", "Unit", f"{LIB}strcspnSays", SYSTEM), False, False),
        "strcspn_and_more": ("strcspn", one(f"fun _ => ((fun c m out => {LIB}strcspnModel c m out ∧ out.result = 0#64), ())", "Unit", f"{LIB}strcspnSays"), False, False),
        "strcspn_owes_nothing": ("strcspn", one(f"fun _ => ({LIB}strcspnModel, ())", "Unit", f"{{ {LIB}strcspnSays with allowed := fun _ _ => True }}"), False, False),
        "close": ("close", one(f"fun _ => ({LIB}closeModel, ())", "Unit", f"{LIB}closeSays", SYSTEM | ERRNO), True, False),
        "close_other_outside": ("close", one(f"fun _ => ({LIB}closeModel, ())", "Unit", f"{LIB}closeSays", ERRNO), False, False),
        "close_and_more": ("close", one(f"fun _ => ((fun c m out => {LIB}closeModel c m out ∧ out.result = 0#32), ())", "Unit", f"{LIB}closeSays", SYSTEM | ERRNO), False, False),
        "close_owes_nothing": ("close", one(f"fun _ => ({LIB}closeModel, ())", "Unit", f"{{ {LIB}closeSays with allowed := fun _ _ => False }}", SYSTEM | ERRNO), False, False),
        "strncpy_as_checked": ("__strncpy_chk", one(f"fun _ => ({LIB}strncpyModel, ())", "Unit", f"{LIB}strncpySays"), False, False),
        "checked_as_strcpy": ("strcpy", one(f"fun _ => ({LIB}strcpyChkModel, ())", "Unit", f"{LIB}strcpyChkSays"), False, False),
        "strrchr_as_memchr": ("memchr", one(f"fun _ => ({LIB}strrchrModel, ())", "Unit", f"{LIB}strrchrSays"), False, False),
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
        # A print function: the description is for one format, the same one in the description and in the model.
        **{f"print_{name}": ("__fprintf_chk", one(f"fun _ => ({PRINT}Model {form(text)}, ())", "Unit", f"({PRINT}Says {form(text)})", SYSTEM), right, False) for name, text, right in
           (("line", "%d\n", True), ("no_argument", "100%%\n", True), ("empty", "", True), ("text_and_number", "%s=%02x\n", True), ("five", "%d%d%d%d%s", True),
            ("six", "%d%d%d%d%d%s", "asks for 6 arguments"), ("writes_memory", "%d%n", "doesn't know the format"), ("star", "%*d", "doesn't know the format"), ("long", "%ld", "doesn't know the format"),
            ("double", "%f", "doesn't know the format"), ("cut_off", "50%", "doesn't know the format"), ("zero_byte_inside", "a\0%d", "doesn't know the format"))},
        "print_named_format": ("__fprintf_chk", one(f"fun _ => ({PRINT}Model {form('%d' + chr(10))}, ())", "Unit", f"({PRINT}Says lineFormat)", SYSTEM), True, False),
        "print_two_formats": ("__fprintf_chk", one(f"fun _ => ({PRINT}Model {form('%u' + chr(10))}, ())", "Unit", f"({PRINT}Says {form('%d' + chr(10))})", SYSTEM), False, False),
        "print_beside_a_choice": ("__fprintf_chk", one(f"fun _ => ({PRINT}Model lineFormat, ())", "Nat", f"({PRINT}Says lineFormat)", SYSTEM), True, False),
        "print_own_constant": ("__fprintf_chk", one(f"fun _ => ({PRINT}Model lineFormat, ())", "Unit", "printSays", SYSTEM), False, False),
        "print_any_text": ("__fprintf_chk", one(f"fun _ => ({PRINT}Model lineFormat, ())", "Unit", f"{{ {PRINT}Says lineFormat with allowed := fun _ _ => True }}", SYSTEM), False, False),
        "print_answers_0": ("__fprintf_chk", one("fun _ => ((fun _ _ out => out.result = 0#32), ())", "Unit", f"({PRINT}Says lineFormat)", SYSTEM), False, False),
        "print_and_more": ("__fprintf_chk", one(f"fun _ => ((fun c m out => {PRINT}Model lineFormat c m out ∧ out.result = 2#32), ())", "Unit", f"({PRINT}Says lineFormat)", SYSTEM), False, False),
        "print_quiet": ("__fprintf_chk", one(f"fun _ => ({PRINT}Model lineFormat, ())", "Unit", f"({PRINT}Says lineFormat)"), False, False),
        "print_other_name": ("fprintf", one(f"fun _ => ({PRINT}Model lineFormat, ())", "Unit", f"({PRINT}Says lineFormat)", SYSTEM), False, False),
        # The one that prints into memory, with a `va_list`: a number of saved registers and one format, the same in the description and in the model. Two different numbers can't be written: Lean refuses the model by its type.
        **{f"line_{name}": ("__vsnprintf_chk", one(f"fun _ => ({LINE}Model {again} {form(other)}, ())", "Unit", f"({LINE}Says {saved} {form(text)})", SYSTEM), right, False) for name, saved, text, again, other, right in
           (("three_saved", 3, "%s: %u", 3, "%s: %u", True), ("none_saved", 0, "%s: %u", 0, "%s: %u", True), ("more_saved_than_arguments", 8, "%d", 8, "%d", True), ("many_arguments", 3, "%s%s%s%s%s%s%s%s", 3, "%s%s%s%s%s%s%s%s", True), ("no_argument", 5, "", 5, "", True),
            ("two_formats", 3, "%s: %u", 3, "%s: %d", False), ("number_as_a_sum", "(2 + 1)", "%s: %u", "(2 + 1)", "%s: %u", True),
            ("nine_saved", 9, "%s: %u", 9, "%s: %u", "More than 8 are never saved"), ("writes_memory", 3, "%s%n", 3, "%s%n", "doesn't know the format"), ("star", 3, "%*d", 3, "%*d", "doesn't know the format"), ("long", 3, "%lu", 3, "%lu", "doesn't know the format"))},
        "line_beside_a_choice": ("__vsnprintf_chk", one(f"fun _ => ({LINE}Model 3 lineFormat, ())", "Nat", f"({LINE}Says 3 lineFormat)", SYSTEM), True, False),
        "line_never_fails": ("__vsnprintf_chk", one(f"fun _ => ((fun c m out => {LINE}Model 3 lineFormat c m out ∧ ¬ (show BitVec 32 from out.result).toInt < 0), ())", "Unit", f"({LINE}Says 3 lineFormat)", SYSTEM), False, False),
        "line_owes_nothing_about_the_room": ("__vsnprintf_chk", one(f"fun _ => ({LINE}Model 3 lineFormat, ())", "Unit", f"{{ {LINE}Says 3 lineFormat with allowed := fun _ m => m.arrays.2.1 = lineFormat ++ [0#8] }}", SYSTEM), False, False),
        "line_quiet": ("__vsnprintf_chk", one(f"fun _ => ({LINE}Model 3 lineFormat, ())", "Unit", f"({LINE}Says 3 lineFormat)"), False, False),
        "line_other_name": ("vsnprintf", one(f"fun _ => ({LINE}Model 3 lineFormat, ())", "Unit", f"({LINE}Says 3 lineFormat)", SYSTEM), False, False),
        "line_as_print": ("__fprintf_chk", one(f"fun _ => ({LINE}Model 3 lineFormat, ())", "Unit", f"({LINE}Says 3 lineFormat)", SYSTEM), False, False),
        "line_two_entries": several("__vsnprintf_chk*2", [f"({LINE}Says 3 {form('%s')})", f"({LINE}Says 2 {form('%u')})"], [f"{LINE}Model 3 {form('%s')}", f"{LINE}Model 2 {form('%u')}"], (f"reviewed [{at('__vsnprintf_chk', 0)}, {at('__vsnprintf_chk', 1)}]", "format [[37, 115], [37, 117]]", "saved registers [3, 2]")),
        "fputc": ("fputc", one(f"fun _ => ({PUT}Model, ())", "Unit", f"{PUT}Says", SYSTEM), True, False),
        "fputc_quiet": ("fputc", one(f"fun _ => ({PUT}Model, ())", "Unit", f"{PUT}Says"), False, False),
        "fputc_answers_c": ("fputc", one("fun _ => ((fun c _ out => out.result = (c.x 0).setWidth 32), ())", "Unit", f"{PUT}Says", SYSTEM), False, False),
        "fputc_as_print": ("__fprintf_chk", one(f"fun _ => ({PUT}Model, ())", "Unit", f"{PUT}Says", SYSTEM), False, False),
        "print_as_fputc": ("fputc", one(f"fun _ => ({PRINT}Model lineFormat, ())", "Unit", f"({PRINT}Says lineFormat)", SYSTEM), False, False),
        # One function with several entries. Right: each entry is judged by itself.
        "clock_two_entries": several("clock_gettime*2", [CLOCK_SAYS] * 2, [f"{CLOCK} c"] * 2, ("!reviewed [",), TIME),          # The first of all: the count stays over ALL entries, for the description gives ONE time for the whole call.
        "clock_two_entries_two_times": several("clock_gettime*2", [CLOCK_SAYS] * 2, [f"{CLOCK} c.1", f"{CLOCK} c.2"], ("!reviewed [",), f"({TIME}) × ({TIME})"),
        "fputc_two_entries": several("fputc*2", [put, put], [f"{PUT}Model"] * 2, (f"reviewed [{at('fputc', 0)}, {at('fputc', 1)}]", "system calls [fputc]", "rooms [(fputc, 16384)]")),
        "fputc_second_by_author": several("fputc*2", [put, own_put], [f"{PUT}Model"] * 2, (f"reviewed [{at('fputc', 0)}]",)),
        "fputc_first_by_author": several("fputc*2", [own_put, put], [f"{PUT}Model"] * 2, (f"reviewed [{at('fputc', 1)}]",)),
        "fputc_second_model_by_author": several("fputc*2", [put, put], [f"{PUT}Model", own_answer], (f"reviewed [{at('fputc', 0)}]",)),
        "fputc_both_by_author": several("fputc*2", [own_put, own_put], [own_answer] * 2, ("!reviewed [",)),
        "fputc_three_entries": several("fputc*3", [put, own_put, put], [f"{PUT}Model"] * 3, (f"reviewed [{at('fputc', 0)}, {at('fputc', 2)}]",)),
        "fputc_two_calls_in_one": several("fputc*3", [{"says": f".described {put}", "calls": f"[{PLACE:#x}, {PLACE + 8:#x}]"}, own_put], [f"{PUT}Model"] * 2, (f"reviewed [{at('fputc', 0, 2)}]",)),
        "print_two_entries": several("__fprintf_chk*2", [line, byte], [line_model, byte_model], (f"reviewed [{at('__fprintf_chk', 0)}, {at('__fprintf_chk', 1)}]", "format [[37, 100, 10], [37, 48, 50, 120, 32]]")),
        "print_three_entries": several("__fprintf_chk*3", [line, byte, line], [line_model, byte_model, line_model], (f"reviewed [{at('__fprintf_chk', 0)}, {at('__fprintf_chk', 1)}, {at('__fprintf_chk', 2)}]",)),
        "print_models_exchanged": several("__fprintf_chk*2", [line, byte], [byte_model, line_model], ("!reviewed [", "!format [")),
        "print_one_model_wrong": several("__fprintf_chk*2", [line, byte], [line_model, line_model], (f"reviewed [{at('__fprintf_chk', 0)}]", "format [[37, 100, 10]]")),
        "print_second_format_unknown": several("__fprintf_chk*2", [line, f"({PRINT}Says {form('%ld')})"], [line_model, f"{PRINT}Model {form('%ld')}"], "doesn't know the format"),
        "strtod_two_entries": several("strtod*2", [{"outside": ".quiet", "says": f".described {SAYS}"}] * 2, [f"{MODEL} c"] * 2, (f"reviewed [{at('strtod', 0)}, {at('strtod', 1)}]", f"({at('strtod', 0)}, [{at('strtod', 1)}])", f"({at('strtod', 1)}, [{at('strtod', 0)}])"), "F"),
        "contradiction": several("tenfold*2", [tenfold] * 2, [gives(10), gives(20)], ("!reviewed [", "system calls [tenfold]")),          # Lean can't notice it. joint.py says it in the answer, see test_joint.py.
        # Other entries before the two, and between them: a function behind a pointer and a contract of the library. The position counts all of them.
        "others_before": several("among_others", [pointer, strlen, own_third, put_fourth], [ANY, "()", f"{PUT}Model", f"{PUT}Model"], (f"reviewed [{at('fputc', 3)}]", "pointers [")),
        "others_before_exchanged": several("among_others", [pointer, strlen, put_third, own_fourth], [ANY, "()", f"{PUT}Model", f"{PUT}Model"], (f"reviewed [{at('fputc', 2)}]", "pointers [")),
        "others_between": several("among_others", [own_third, pointer, strlen, put_fourth], [f"{PUT}Model", ANY, "()", f"{PUT}Model"], (f"reviewed [{at('fputc', 3)}]", "pointers [")),
        # What the author says it lends, nobody has reviewed: then the whole entry counts as the author's. Without `lends` it is reviewed.
        "listed_alone": several("fputc*1", [put], [f"{PUT}Model"], ("reviewed [fputc]", "not listed []"), more={"listed": "[0]"}),
        "lends": several("fputc*1", [{"says": f".described {put}", "lends": "[{ at_ := .result, size := 24, align := 8 }]"}], [f"{PUT}Model"], ("!reviewed [", "fputc at position 0 lends ["), more={"listed": "[0]"}),
        # Refused.
        "common_place": several("fputc*2", [put, {"says": f".described {put}", "calls": f"[{PLACE:#x}, {PLACE + 4:#x}]"}], [f"{PUT}Model"] * 2, f"has two entries for fputc, and the call at {PLACE:#x} is named twice"),
        "place_twice_in_one": several("fputc*2", [put, {"says": f".described {put}", "calls": f"[{PLACE + 4:#x}, {PLACE + 4:#x}]"}], [f"{PUT}Model"] * 2, f"the call at {PLACE + 4:#x} is named twice"),
        "place_missing": several("fputc*3", [put, put], [f"{PUT}Model"] * 2, f"has several entries for fputc, and none of them names the call at {PLACE + 8:#x}"),
        "place_foreign": several("fputc*2", [put, {"says": f".described {put}", "calls": f"[{PLACE + 4:#x}, {PLACE + 8:#x}]"}], [f"{PUT}Model"] * 2, "in one of its entries. The compared code has"),
        "no_place": several("fputc*2", [{"says": f".described {put}", "calls": f"[{PLACE:#x}, {PLACE + 4:#x}]"}, {"says": f".described {put}", "calls": "[]"}], [f"{PUT}Model"] * 2, "and one of them names no call"),
        "by_a_jump": several("fputc*jump", [put, {"says": f".described {put}", "calls": "[]", "jumps": f"[{PLACE + 4:#x}]"}], [f"{PUT}Model"] * 2, f"and the compared code jumps to it at [{PLACE + 4:#x}]"),
        "one_quiet": several("fputc*2", [put, {"says": f".described {put}", "outside": ".quiet"}], [f"{PUT}Model"] * 2, "some with system calls and some without"),
        "two_rooms": several("fputc*2", [put, {"says": f".described {put}", "room": "8192"}], [f"{PUT}Model"] * 2, "with different numbers for `room`"),
        "one_without_library": several("tenfold*2", [{"outside": ".quiet", "says": f".described {tenfold}"}, {"outside": ".quiet", "says": f".described {tenfold.replace('library := true', 'library := false')}"}], [gives(10)] * 2, "say different things about the memory of the C library"),
        "takes_back": several("fputc*2", [put, {"says": f".described {put}", "outside": ".system (.takes 0)"}], [f"{PUT}Model"] * 2, "only for a function that neither hands out nor takes back blocks"),
        "listed_one": several("fputc*2", [put, put], [f"{PUT}Model"] * 2, "names only some of the entries for fputc", more={"listed": "[0]"}),
        "listed_both": several("fputc*2", [put, put], [f"{PUT}Model"] * 2, (f"reviewed [{at('fputc', 0)}, {at('fputc', 1)}]", "not listed []"), more={"listed": "[0, 1]"}),
        # What stands beside the description.
        "other_name": ("atof", one(f"fun f => ({MODEL} f, ())"), False, False),
        "system_calls": ("strtod", one(f"fun f => ({MODEL} f, ())", more={"outside": ".system .none"}), False, False),
        "own_function": ("own", one(f"fun f => ({MODEL} f, ())"), False, False),
    }


def first(kind):
    """The name of the function that is called first."""
    return {"both": "strtod", "own": "strtod", "clock_both": "clock_gettime", "clock_twice": "clock_gettime", "clock_jump": "clock_gettime"}.get(kind, kind.split("*")[0])


def told(kind):
    """What the judge learns about the program: the functions that it calls, and those whose code the file itself has."""
    if kind == "among_others":          # A call through a register, then strlen, then fputc twice.
        far = [dict(name=name, contract=contract, start=start, calls=calls, inner=[], jumps=[]) for name, contract, start, calls in (("strlen", "strlen", G, [PLACE + 4]), ("fputc", "", STRTOD, [PLACE + 8, PLACE + 12]))]
        return joint.facts(None, False, {}, far, False, {"calls": [PLACE], "inner": [], "jumps": []}, codes={"w": (PLACE, WORDS)})
    count = int(kind.split("*")[1]) if kind[-1:].isdigit() and "*" in kind else 2 if kind == "clock_twice" else 1          # NAME*3: three calls. NAME*jump: one call and one jump.
    far = [dict(name=first(kind), contract="", start=STRTOD, calls=[PLACE + 4 * i for i in range(count)], inner=[], jumps=[PLACE + 4] * (kind == "clock_jump" or kind.endswith("*jump")))]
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
        if isinstance(reviewed, str):
            right = not got.startswith("accepted") and reviewed in got
            bad += not right
            print(f"{'ok' if right else 'BAD'} {name}: {got[:500]}")
            continue
        if isinstance(reviewed, tuple):
            right = got.startswith("accepted: ") and all((one[1:] not in got) if one.startswith("!") else one in got for one in reviewed)
            bad += not right
            print(f"{'ok' if right else 'BAD'} {name}: {got[:700]}")
            continue
        right = got.startswith("accepted: ") and (f"reviewed [{first(kind)}]" in got) == reviewed and ("reviewed [" in got) == reviewed and (f"uses the answers of others [(g, [{first(kind)}])]" in got) == uses
        bad += not right
        print(f"{'ok' if right else 'BAD'} {name}: {got[:500]}")
    print(f"END: {len(tried)} trials, " + ("all as expected" if not bad else f"{bad} BAD"))
    return int(bad > 0)


if __name__ == "__main__":
    sys.exit(main())
