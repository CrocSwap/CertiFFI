# SPDX-License-Identifier: Apache-2.0
"""Trials for `exits` in the joint claim: right statements, and many that differ from one in ONE point and must be refused, each for its own reason. None of them is proved: the judge looks at
the form first.

    python3 -B -m tools.open_door.tricks_exits --dir DIR --lean "COMMAND {dir}"

DIR is a new folder. The program is built here with gcc, static, with fixed addresses, and again as a
shared library, which Linux loads at any address: there `fail` and `late` are functions of another file, and the exits are their stubs. `checked` jumps into `fail` if its argument is larger than 100, and into `late` if it is negative.
`room` asks `malloc` and `calloc` for memory and calls `fail` if it gets none; before the second call of `fail` it gives the first block back.
`give` gives a block back that its caller hands over, and then calls `fail` if its second argument is not 0."""
import argparse
import json
import pathlib
import re
import subprocess
import sys

from . import check, joint, listing, paths, shifted
from .tricks_common import ask

SOURCE = {"checked.c": """long fail(long), late(long);
long checked(long x) { if (x > 100) return fail(x); if (x < 0) return late(x); return x + 1; }
void *room(unsigned long, unsigned long);
long give(void *, long);
int main(int n, char **v) { return checked(n) + (room(n, n) != 0) + give(0, n); }
""", "fail.c": """#include <stdlib.h>
long fail(long x) { exit(3); }
long late(long x) { exit(4); }
""", "room.c": """#include <stdlib.h>
_Noreturn long fail(long);
void *room(size_t n, size_t k) {
  void **p = malloc(n);
  if (!p) fail(1);
  void *q = calloc(k, 8);
  if (!q) { free(p); fail(2); }
  *p = q;
  return p;
}
""", "give.c": """#include <stdlib.h>
_Noreturn long fail(long);
long give(void *p, long x) { free(p); if (x) fail(x); return 1; }
"""}
# Allocators of the program's own, in a shared library of their own.
OWN = """void *take(unsigned long), *grow(void *, unsigned long);
void give_back(void *);
_Noreturn long fail(long);
void *pair(unsigned long n, unsigned long k) {
  void *p = take(n);
  if (!p) fail(1);
  void *q = grow(p, k);
  if (!q) fail(2);
  return q;
}
void *tidy(unsigned long n, unsigned long k) {
  void *p = take(n);
  if (!p) fail(1);
  void *q = grow(p, k);
  if (!q) { give_back(p); fail(2); }
  return q;
}
"""
HEAD = """import CertiFFI.Card.Entry.CallSafety.JointClaim
import OpenDoor.{function}
noncomputable section
namespace OpenDoor.trials
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std
set_option autoImplicit false
"""
EXITS = {"checked": ["fail", "late"], "room": ["fail"], "give": ["fail"], "pair": ["fail"], "tidy": ["fail"]}
LIBRARY = {"checked": [], "room": ["malloc", "calloc", "free"], "give": ["free"], "pair": ["take", "grow"], "tidy": ["take", "grow", "give_back"]}


def cases(fail, late, inside, moved=False):
    """{name: (the text of its definition, a pattern for the answer)}. `fail`, `late`: their addresses. `inside`: an instruction of `checked`.
    `moved`: the file is loaded at any address, and these are addresses in the file."""
    at, other = (".anywhere", ".fixed") if moved else (".fixed", ".anywhere")

    def stated(exits, back=".back", steps="none", value="fun _ _ _ _ => True", at=at, answer=".bits 0 0 64", more="", most="0"):
        return (f"def header_NAME : Header := {{ code := {'' if moved else 'fun _ => '}OpenDoor.checked.code, kept := 18, answer := {answer}, exits := {exits}{more} }}\n"
                f"def NAME : Prop := CertifiedJoint header_NAME (Choice := Unit) {at} {back} (fun _ => ()) [] [] (fun _ _ => True) (fun _ _ => {most}) {most} {steps} ({value})\n")
    x0, both = ".bits 0 0 64", lambda a, b, said=".bits 0 0 64", other=".bits 0 0 64": f"[⟨{a:#x}, {said}⟩, ⟨{b:#x}, {other}⟩]"
    return {
        "right": (stated(both(fail, late)), r"^accepted: .*one answer false.*, exits \[\(fail, \[\(0, 64\)\]\), \(late, \[\(0, 64\)\]\)\]$"),
        "half_a_register": (stated(both(fail, late, ".bits 0 0 32")), r"^accepted: .*exits \[\(fail, \[\(0, 32\)\]\), \(late, \[\(0, 64\)\]\)\]$"),
        "tells_nothing": (stated(both(fail, late, ".void")), r"^accepted: .*exits \[\(fail, \[\]\), \(late, \[\(0, 64\)\]\)\]$"),
        "tells_two": (stated(both(fail, late, f".both ({x0}) (.bits 1 0 8)")), r"^accepted: .*exits \[\(fail, \[\(0, 64\), \(1, 8\)\]\), "),
        "one_answer": (stated(both(fail, late), value="fun _ => exactly fun c _ => .leaves (0 : Fin 2) (c.x 0) ⟨(), (), (), (), (), ()⟩"), r"^accepted: .*one answer true"),
        "one_answer_equal": (stated(both(fail, late), value="fun _ c _ e => e = if c.x 0 = 0 then .returns ⟨c.x 0, (), ⟨(), (), (), (), (), ()⟩, []⟩ else .leaves (0 : Fin 2) (c.x 0) ⟨(), (), (), (), (), ()⟩"), r"^accepted: .*one answer true"),
        "two_answers": (stated(both(fail, late), value="fun _ c _ e => e = .returns ⟨c.x 0, (), ⟨(), (), (), (), (), ()⟩, []⟩ ∨ e = .leaves (0 : Fin 2) (c.x 0) ⟨(), (), (), (), (), ()⟩"), r"^accepted: .*one answer false"),
        "behind_a_name": (f"def list_NAME : List Exit := {both(fail, late)}\n" + stated("list_NAME"), r"^accepted: "),
        "another_address": (stated(both(fail + 4, late)), rf"has an exit at {fail + 4:#x}\. The program file has fail at {fail:#x}"),
        "exchanged": (stated(both(late, fail)), rf"has an exit at {late:#x}\. The program file has fail at {fail:#x}"),
        "inside_the_code": (stated(both(inside, late)), rf"has an exit at {inside:#x}\. The program file has fail"),
        "left_out": (stated(f"[⟨{fail:#x}, {x0}⟩]"), r"has 1 exits, and 2 are given with --exit"),
        "none_in_the_header": (stated("[]"), r"has 0 exits, and 2 are given with --exit"),
        "one_too_many": (stated(f"[⟨{fail:#x}, {x0}⟩, ⟨{late:#x}, {x0}⟩, ⟨{late + 4:#x}, {x0}⟩]"), r"has 3 exits, and 2 are given with --exit"),
        "never": (stated(both(fail, late), back=".never", answer=".void"), r"^accepted: .*, never comes back.*exits \[\(fail, \[\(0, 64\)\]\), \(late, \[\(0, 64\)\]\)\]$"),
        "back_is_not_never": (stated(both(fail, late), answer=".void"), r"^accepted: (?!.*never comes back)"),
        "never_with_a_result": (stated(both(fail, late), back=".never"), r"says `\.never`: no call comes back, so there is no result\. `answer` in the header of \S+ must be `\.void`"),
        "never_with_results": (stated(both(fail, late), back=".never", answer=".void", more=", results := [⟨0, 0, 64, [(0, 1)]⟩]"), r"says `\.never`: no call comes back, so there is no result\. `results` in the header of \S+ must be empty"),
        "only_without": (stated(both(fail, late), back=".onlyWithout"), r"says `\.onlyWithout`: that a function comes back only in calls without some of the assumed functions is not supported yet"),
        # Asked as with --form-only: then the judge computes what the certificate asks of the header alone.
        "form_right": (stated(both(fail, late)), r"^accepted: "),
        # The pointer at [x0] leads into the file, and the header describes what stands behind it, too. Where the example is moved the two can't both stay. With fixed addresses nothing asks for that.
        "form_pointer_not_free": (stated(both(fail, late), more=f", blocks := [⟨.reg 0, 8, 8, [⟨0, 8, 1, []⟩], .read, false, false⟩, ⟨.stored (.reg 0) 0, 8, 8, [⟨0, 8, 1, []⟩], .read, false, false⟩], points := [(.stored (.reg 0) 0, {inside - 4:#x})]"),
                                  r"can exist: `byArguments` of the certificate is false" if moved else r"^accepted: "),
        # The listing states 1 for some loads because of such an array, and nothing then says that the structs lie at multiples of 8.
        "form_any_address_beside_structs": (stated(both(fail, late), more=", arrays := [⟨1, .reg 0, .anywhere 8, .read⟩], structs := [⟨⟨.reg 2, 8, 8, [⟨0, 8, 1, []⟩], .read, false, false⟩, .is (.fixed 2), [], false, []⟩]"),
                                            r"can exist: `dataAligned` of the certificate is false"),
        "form_ninth_argument": (stated(both(fail, late), more=", inputs := [⟨9, 0, 64, []⟩]"), r"can exist: `Header\.sound` of the header with this `maxStack` is false"),
        "form_stack_not_sound": (stated(both(fail, late), most="8"), r"can exist: `Header\.sound` of the header with this `maxStack` is false"),
        "ninth_argument_not_asked": (stated(both(fail, late), more=", inputs := [⟨9, 0, 64, []⟩]"), r"^accepted: "),
        "steps": (stated(both(fail, late), steps="(some fun _ _ => 5)"), r"`steps` in \S+ must be `none`: with exits this claim can't say how many instructions"),
        "middle_bits": (stated(both(fail, late, ".bits 0 8 8")), r"tells bits from the middle of a register"),
        "other_addresses": (stated(both(fail, late), at=other), rf"must say `\{at}`"),
        "unknown_form": (stated(both(fail, late, ".input 0 0")), r"tells something in a form that judge\.lean does not know"),
    }


def cases_with_memory(fail, far, function):
    """The same for `room` and `give`: exits beside functions that hand out blocks or take them back. `far`: what `joint.far` has read in the file about the three functions of the library, in its order."""
    kinds = {"malloc": ".gives (.reg 0)", "calloc": ".gives (.times 0 1)", "free": ".takes 0"}
    number = {x["name"]: k for k, x in enumerate(far)}
    assumed = ", ".join(f"{{ entry := .at_ {x['start']:#x}, room := 4608, calls := [{', '.join(map(hex, x['calls']))}], outside := .system ({kinds[x['name']]}), says := .library .{x['name']} }}" for x in far)

    def stated(*listed, exits=f"[⟨{fail:#x}, .void⟩]", value="fun _ _ _ _ => True", handed=""):
        return (f"def header_NAME : Header := {{ code := fun _ => OpenDoor.{function}.code, kept := 18, answer := .bits 0 0 64, assumed := [{assumed}], "
                f"listed := [{', '.join(str(number[x]) for x in listed)}], exits := {exits} }}\n"
                f"def NAME : Prop := CertifiedJoint header_NAME (Choice := Unit) .fixed .back (fun _ => ({'(), ' * len(far)}())) [] [] (fun _ _ => True) (fun _ _ => 4656) 4656 none ({value}){handed}\n")
    if function == "give":
        own = "{ library := true, answer := .void, allowed := fun _ _ => True }"
        dealing = stated()
        for old, new in (("outside := .system (.takes 0), says := .library .free", f"outside := .system (.told [] 16), says := .dealing {own} []"), ("(fun _ => ((), ()))", "(fun _ => ((fun _ _ _ _ => True), ()))")):
            assert old in dealing, old
            dealing = dealing.replace(old, new)
    must = lambda who: rf"{who} hands out new blocks, and the header names exits\. Then `listed` in the header of \S+ must name it, too: number {number[who]}\. "
    block, together = " (fun c _ => [(c.x 0, 16)])", r", and the header names exits\. This check doesn't support both together yet$"
    if function == "give":
        return {"free_alone": (stated(handed=block), "free takes blocks back that the caller hands over" + together),
                "free_alone_listed": (stated("free", handed=block), "free takes blocks back that the caller hands over" + together),
                "free_alone_no_block": (stated(), "free takes blocks back that the caller hands over" + together),
                "described_free_deals": (dealing, r"free deals with blocks of memory, and the header names exits\. This check doesn't support both together")}
    return {
        "block_handed_over": (stated("malloc", "calloc", handed=block), r"`handed` in \S+ names blocks that the caller hands over" + together),
        "both_listed": (stated("malloc", "calloc"), r"^accepted: .*not listed \[free\].*exits \[\(fail, \[\]\)\]"),
        "free_listed_too": (stated("malloc", "calloc", "free"), r"^accepted: .*not listed \[\].*exits \[\(fail, \[\]\)\]"),
        "none_listed": (stated(), must(min(("malloc", "calloc"), key=number.get))),
        "only_malloc_listed": (stated("malloc"), must("calloc")),
        "only_calloc_listed": (stated("calloc"), must("malloc")),
        "memory_but_no_exit": (stated("malloc", "calloc", exits="[]"), r"has 0 exits, and 1 are given with --exit"),
        "memory_and_another_exit": (stated("malloc", "calloc", exits=f"[⟨{fail + 4:#x}, .void⟩]"), rf"has an exit at {fail + 4:#x}\. The program file has fail at {fail:#x}"),
    }


def cases_own(fail, far, function):
    """The same for `pair` and `tidy`, in a file for any load address: exits beside allocators of the program's own. For the names that begin with `library_` the judge is told that `take` is malloc of the C library."""
    does = {"take": "(.gives (.reg 0) (.every 16))", "grow": "(.moves 0 (.reg 1) (.every 16))", "give_back": "(.takes 0)"}
    number = {x["name"]: k for k, x in enumerate(far)}

    def stated(*listed, malloc=False):
        assumed, models = [], ""
        for x in far:
            what = does[x["name"]]
            says = f".library (.allocator {what} false)" if x["name"] != "give_back" else ".described { inputs := [⟨0, 0, 64, []⟩], answer := .void, allowed := fun _ _ => True, library := true }"
            if malloc and x["name"] == "take":
                what, says = "(.gives (.reg 0))", ".library .malloc"
            assumed.append(f"{{ entry := .at_ {x['start']:#x}, room := 4608, calls := [{', '.join(map(hex, x['calls']))}], outside := .system {what}, says := {says} }}")
            models += "(fun _ _ _ => True), " if x["name"] == "give_back" else "(), "
        return (f"def header_NAME : Header := {{ code := OpenDoor.{function}.code, kept := 18, answer := .bits 0 0 64, assumed := [{', '.join(assumed)}], "
                f"listed := [{', '.join(str(k) for k in sorted(number[x] for x in listed))}], exits := [⟨{fail:#x}, .void⟩] }}\n"
                f"def NAME : Prop := CertifiedJoint header_NAME (Choice := Unit) .anywhere .back (fun _ => ({models}())) [] [] (fun _ _ => True) (fun _ _ => 4656) 4656 none (fun _ _ _ _ => True)\n")
    accepted = r"^accepted: .*exits \[\(fail, \[\]\)\]"
    if function == "tidy":
        return {"own_with_take_back": (stated("take", "grow"), accepted), "own_all_listed": (stated("take", "grow", "give_back"), accepted)}
    return {"own_listed": (stated("take", "grow"), accepted),
            "own_only_the_first_listed": (stated("take"), rf"grow hands out new blocks, and the header names exits\. Then `listed` in the header of \S+ must name it, too: number {number['grow']}\. "),
            "library_malloc": (stated("take", "grow", malloc=True), r"hands out new blocks, take belongs to the C library, and the header names exits\. In a program that can be loaded at any address")}


def tried_on(elf, folder, function, opts, moved=False):
    """Ask the judge about each statement on `function`. `moved`: the file is loaded at any address. Returns how many trials there were, and how many went wrong."""
    leaving, outside, wanted_exits, library = {}, {}, EXITS[function], LIBRARY[function]
    paths.reached(elf, function, [], library=library, outside=outside, exits=wanted_exits, leaving=leaving)
    data = elf.read_bytes()
    codes = {function: shifted.File(data).function(function, [], library=library, exits=wanted_exits) if moved else check.function(data, function)}
    away = joint.exits_of(wanted_exits, leaving, codes)
    far = joint.far(codes, outside, library if moved else ()) if library else []
    (folder / f"OpenDoor/{function}.lean").write_text(listing.describe(elf, function, exits=wanted_exits if moved else ())[1], encoding="utf-8")
    tried = cases_own(away[0]["start"], far, function) if library and moved else cases_with_memory(away[0]["start"], far, function) if library else cases(away[0]["start"], away[1]["start"], codes[function][0] + 4, moved)
    source = folder / f"OpenDoor/trials_{function}.lean"
    source.write_text(HEAD.replace("{function}", function) + "\n".join(body.replace("NAME", name) for name, (body, _) in tried.items()) + "\nend OpenDoor.trials\nend\n", encoding="utf-8")
    command = opts.lean.replace("{dir}", str(folder)).split()
    for part in (folder / f"OpenDoor/{function}.lean", source):
        status, said = check.run(command, folder, part, "-o", str(part.with_suffix(".olean")))
        if status:
            raise SystemExit(f"NOT TRIED: {part.name} does not compile:\n{said[:4000]}")
    answers = {}
    # For the names that begin with `described_` the judge is told that the function has no contract of the library, and for `library_` that `take` has the one of malloc.
    kind = lambda name: next((x for x in ("described_", "library_", "form_") if name.startswith(x)), "")
    for own in ("", "described_", "library_", "form_"):
        names = [name for name in tried if kind(name) == own]
        told = [x | {"contract": ""} for x in far] if own == "described_" else [x | ({"contract": "malloc"} if own == "library_" and x["name"] == "take" else {}) for x in far]
        if not names:
            continue
        status, said = ask(command, folder, "--joint-forms", [f"OpenDoor.{function}", f"OpenDoor.trials_{function}"], f"OpenDoor.{function}.code", "",
                           joint.facts(None, False, {}, told, moved, joint.registers(codes) if far else None, exits=away, form_only=own == "form_", codes=codes if own == "form_" else {}), *(f"OpenDoor.trials.{name}" for name in names))
        try:
            answers |= {x["name"].rsplit(".", 1)[1]: x["said"] for x in json.loads(said.strip().splitlines()[-1])}
        except (ValueError, TypeError, IndexError):
            raise SystemExit("NOT TRIED: the judging program broke off:\n" + said[-3000:]) from None
    bad = 0
    for name, (_, wanted) in tried.items():
        got = " ".join(answers.get(name, "no answer").split())
        right = bool(re.search(wanted if wanted.startswith("^") else "^refused: .*" + wanted, got))
        bad += not right
        print(f"{'ok' if right else 'BAD'} {'any address, ' if moved else ''}{name}: {got[:300]}")
    return len(tried), bad


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--dir", required=True, type=pathlib.Path)
    parser.add_argument("--lean", required=True)
    opts = parser.parse_args()
    folder = opts.dir.resolve()
    (folder / "OpenDoor").mkdir(parents=True)
    for name, text in SOURCE.items():
        (folder / name).write_text(text)
    elf = folder / "checked"
    subprocess.run(["gcc", "-O2", "-fno-stack-protector", "-static", "-no-pie", "-o", elf, *(folder / name for name in SOURCE)], check=True)
    tried = [tried_on(elf, folder, function, opts) for function in ("checked", "room", "give")]
    away = folder / "away"
    (away / "OpenDoor").mkdir(parents=True)
    shared = away / "checked.so"
    subprocess.run(["gcc", "-O2", "-fno-stack-protector", "-fPIC", "-shared", "-Wl,-z,now", "-o", shared, folder / "checked.c"], check=True)
    tried.append(tried_on(shared, away, "checked", opts, moved=True))
    (away / "own.c").write_text(OWN)
    own = away / "own.so"
    subprocess.run(["gcc", "-O2", "-fno-stack-protector", "-fPIC", "-shared", "-Wl,-z,now", "-o", own, away / "own.c"], check=True)
    tried += [tried_on(own, away, function, opts, moved=True) for function in ("pair", "tidy")]
    bad = sum(wrong for _, wrong in tried)
    print(f"END: {sum(n for n, _ in tried)} trials, " + ("all as expected" if not bad else f"{bad} BAD"))
    return int(bad > 0)


if __name__ == "__main__":
    sys.exit(main())
