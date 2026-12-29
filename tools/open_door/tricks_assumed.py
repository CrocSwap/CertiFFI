# SPDX-License-Identifier: Apache-2.0
"""Wrong lists of assumed functions, and statements that say something else than the certificate, given to judge.lean directly. `check` never makes such calls, because it reads the list from the description. The judge must
refuse each one by the comparison that is meant for it, and not only because a file is missing or a name exists twice. Slow (about a minute, with Lean), so not part
of the unit tests.

    python3 -B -m tools.open_door.tricks_assumed --work NEW --lean COMMAND [TRICK ...]

NEW is a folder that does not exist yet. COMMAND is as for `check`, with {dir} for the folder of the proof.
"""
import argparse
import pathlib
import subprocess
import sys
from types import SimpleNamespace

from tools.open_door import check, memory, tricks_common, tricks_memory
from tools.open_door.test_check import laid
from tools.open_door.tricks_reading import COUNT

F, G = "reset_count", "zero_count"
SOURCE = f"{COUNT}\n  stack 16 assumes {G}"
MODEL = """module
public import OpenDoor.zero_count.Memory
@[expose] public noncomputable section
namespace OpenDoor.zero_count
def model : Mem → Mem := fun m => { m with c := { m.c with n := 0, last := 0 } }
end OpenDoor.zero_count
end
"""
PROOF = """module
public import OpenDoor.reset_count.Memory
@[expose] public noncomputable section
namespace OpenDoor.reset_count
open CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory
def model : Mem → Mem := fun m => { m with c := { m.c with n := 0, last := 0 } }
theorem works : WorksWith [zero_count_] 0 [] code [] blocks arrays [] [] true 18 (.void) [] allowed (fun _ _ _ => 16) none (value model) :=
  prove fun c => way0 c (call2 c (way1 c rfl))
end OpenDoor.reset_count
"""
START = """import OpenDoor.reset_count.Example
import CertiFFI.Card.Entry.CallSafety.Claim
noncomputable section
namespace OpenDoor.reset_count
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim.Memory
"""
SAYS = "CertifiedWith [zero_count_] 0 [] code [] blocks arrays [] [] true 18 (.void) [] [] [] allowed (fun _ _ _ => 16) 16 none (value model)"
# A model gets no state. So the value of the assumption itself reads x7, which the description does not name. Lean proves that no certificate exists for it.
LOOKS = START + """def looks : Assumed :=
  { zero_count_ with value := fun s x ys => OpenDoor.zero_count.value (fun m => { m with c := { m.c with n := (Claim.reg 64 s.regs.gpr 7).setWidth 32 } }) s x ys }
def other : IsaWitness.Std.State := @Platform.Linked.state ⟨Example.page, Example.start.regs.gpr.setIfInBounds 7 1#64, 0x100000020, false, 2#2⟩ Example.mapping 0#64
theorem same : looks.SameArguments Example.start other := by
  refine ⟨(fun _ h => nomatch h), fun r h => ?_⟩
  have h : r ∈ [0] := h
  simp only [List.mem_singleton] at h
  subst h
  rfl
theorem unfair : ¬ looks.Fair := fun fair => by
  have e := congrFun (congrFun (fair.named _ _ same).1 Example.structs_) Example.arrays_
  have n : (Claim.reg 64 Example.start.regs.gpr 7).setWidth 32 = (Claim.reg 64 other.regs.gpr 7).setWidth 32 := congrArg (fun r => r.2.1.1.1[0]) e
  exact absurd n (by decide +kernel)
theorem nothing : ¬ """ + SAYS.replace("zero_count_", "looks") + """ := fun h => unfair (h.assumedFair _ (.head _))
"""
# The author's Example.lean, in place of the one that `memory` writes: a true theorem with another statement.
OTHER = {"WorksWith in place of the certificate": ("WorksWith [zero_count_] 0 [] code [] blocks arrays [] [] true 18 (.void) [] allowed (fun _ _ _ => 16) none (value model)", "works", "result"),
         "Works in place of the certificate": ("Works code [] blocks arrays [] [] true 18 (.void) [] (fun _ _ _ => False) (fun _ _ _ => 16) none (value model)", "fun _ _ _ _ _ _ _ _ _ _ _ _ no => no.elim", "result"),
         "an assumption in front of the certificate": ("zero_count_.Fair → " + SAYS, "fun _ => certificate", "result Example.zero_count_fair")}
ONE = "reset_count.result assumes something about 1 called functions, and "
TRICKS = {"as check calls it": None,
          "a second function, with files of its own": ONE + "2 are given with --assumed",
          "one function twice": f"{G} is given twice as an assumed function",
          "none": "CertifiedWith, so it depends on bytes of the program file, or on an assumption about a called function",
          "none, but a constant": "assumes something about called functions. Without --assumed its first argument must be the empty list",
          **dict.fromkeys(OTHER, "must be CertiFFI.Card.Entry.CallSafety.Claim.Memory.CertifiedWith, with nothing in front of it"),
          "an assumption inside the certificate": "Assumed beside the lists of assumed functions and constants",
          "a model that looks at x7": None,
          "an own sum that the model uses": None, "an own sum that the model does not use": None}
# The model of an assumed function is only printed, so nobody else can see that a sign in it means something of the author's. `check` must say so.
SUM = "instance mine : HAdd (BitVec 32) (BitVec 32) (BitVec 32) := ⟨fun a _ => a⟩\n"
MEANINGS = {"as check calls it": [], "an own sum that the model uses": ["OpenDoor.zero_count.mine"], "an own sum that the model does not use": []}


def tool(module, elf, folder, name, *more):
    subprocess.run([sys.executable, "-B", "-m", f"tools.open_door.{module}", *(("--elf", str(elf)) if elf else ()), "--function", name, "--out", str(folder), *more],
                   cwd=check.ROOT, check=True, stdout=subprocess.DEVNULL)


def split(text):
    lines = text.splitlines(keepends=True)
    return [x for x in lines if x.startswith("public import ")], "".join(x for x in lines if x != "module\n" and not x.startswith("public import "))


def write(opts, folder, inside):
    """All files of the caller and of the assumed function. `inside`: that function's description and model stand in the caller's Memory.lean, under names of the
    caller, so that no file imports anything that the judge doesn't expect."""
    base, elf = folder / "OpenDoor", folder / "pair.elf"
    base.mkdir(parents=True)
    elf.write_bytes(laid(tricks_memory.PAIR))
    for name, source in ((G, COUNT), (F, SOURCE)):
        (folder / f"{name}.mem").write_text(source, encoding="utf-8")
    tool("listing", elf, folder, F)
    tool("paths", elf, folder, F, "--callee", G)
    tool("memory", None, folder, G, "--memory", str(folder / f"{G}.mem"), "--assumed")
    (base / G / "Model.lean").write_text(MODEL, encoding="utf-8")
    for more in ((), ("--example",)):
        tool("memory", elf, folder, F, "--memory", str(folder / f"{F}.mem"), *more)
    (base / F / "Proof.lean").write_text(PROOF, encoding="utf-8")
    files = [base / f"{F}.lean", base / F / "Paths.lean", base / G / "Memory.lean", base / G / "Model.lean", *(base / F / f"{x}.lean" for x in ("Memory", "Proof", "Example"))]
    if inside:
        parts = [split(file.read_text(encoding="utf-8")) for file in (files[2], files[3], files[4])]
        imports = dict.fromkeys(x for a, _ in parts for x in a if f"OpenDoor.{G}." not in x)
        files[4].write_text("module\n" + "".join(imports) + "\n".join(x for _, x in parts), encoding="utf-8")
        for file in files[4:]:
            file.write_text(file.read_text(encoding="utf-8").replace(f"OpenDoor.{G}", f"OpenDoor.{F}.inner"), encoding="utf-8")
        for file in files[2:4]:
            file.unlink()
        del files[2:4]
    return elf, files


def attempt(opts, trick):
    folder = opts.work / trick.replace(",", "").replace(" ", "-")
    elf, files = write(opts, folder, trick.startswith("none"))
    command = opts.lean.replace("{dir}", str(folder)).split()
    address, words = check.function(elf.read_bytes(), F)
    callee = memory.Writer(G, memory.read(COUNT), COUNT, memory.RULES, assumed=True)
    at, sites = check.function(elf.read_bytes(), G)[0], [address + 8]
    modelled = {} if trick.startswith("none") else {G: (at, sites, callee)}
    if trick.startswith("a second"):
        for part in ("Memory", "Model"):
            file = folder / "OpenDoor/other" / f"{part}.lean"
            file.parent.mkdir(exist_ok=True)
            file.write_text((folder / "OpenDoor" / G / f"{part}.lean").read_text(encoding="utf-8").replace(G, "other"), encoding="utf-8")
            files.append(file)
        modelled["other"] = (at + 64, [address + 12], callee)
    if trick.startswith("an own sum"):
        file = folder / "OpenDoor" / G / "Model.lean"
        text = file.read_text(encoding="utf-8").replace("def model", SUM + "def model")
        file.write_text(text if "not use" in trick else text.replace("n := 0,", "n := 0 + m.c.last,"), encoding="utf-8")      # With this sum it is 0, so the proof holds.
    if trick in OTHER:
        statement, proof, use = OTHER[trick]
        text = files[-1].read_text(encoding="utf-8")
        assert text.count("theorem result : ") == 1 and text.count("theorem Example.runs : ") == 1
        text = text[:text.index("/-- The certificate holds the ordinary call itself")].replace("theorem result : ", "theorem certificate : ")
        files[-1].write_text(text + f"theorem result : {statement} := {proof}\ntheorem Example.runs : ∃ n : Nat, n = 1 := (fun _ => ⟨1, rfl⟩) {'result' if use == 'result' else f'({use})'}\n"
                             "end OpenDoor.reset_count\n", encoding="utf-8")
    if trick.startswith("an assumption inside"):       # `allowed` speaks of an assumption. It is as true as before.
        file = folder / "OpenDoor" / F / "Memory.lean"
        text = file.read_text(encoding="utf-8")
        old = "(_ : Rows arrays) : Prop := True"
        assert text.count(old) == 1
        file.write_text(text.replace(old, "(_ : Rows arrays) : Prop := (fun _ : Option Assumed => True) none"), encoding="utf-8")
    if trick.startswith("a model"):
        files.append(folder / "OpenDoor" / F / "Looks.lean")
        files[-1].write_text(LOOKS, encoding="utf-8")
    given = [SimpleNamespace(at=address + 0x1000, raw=(1, 0, 0, 0))] if "constant" in trick else ()
    real = check.run

    def twice(command, folder, *args, **more):
        return real(command, folder, *(y for x in args for y in ([x, x] if str(x).startswith("described:") else [x])), **more)
    try:
        for file in files:
            check.compile_file(command, folder, file)
        if trick.startswith("a model"):
            return "ok"
        check.run = twice if trick == "one function twice" else real
        said = tricks_common.judge(command, folder, F, address, words, check.written(elf, F)[1], given=given, modelled=modelled)
    except SystemExit as why:
        wanted = TRICKS[trick]
        return "ok" if wanted and wanted in str(why) else f"BAD: {str(why)[-1500:]}"
    finally:
        check.run = real
    if trick in MEANINGS and said["meanings"] != MEANINGS[trick]:
        return f"BAD: accepted, and named as signs of the author: {said['meanings']}"
    return "ok" if TRICKS[trick] is None else "BAD: ACCEPTED"


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--work", required=True, type=pathlib.Path)
    parser.add_argument("--lean", required=True)
    parser.add_argument("trick", nargs="*", default=[*TRICKS])
    opts = parser.parse_args()
    opts.work = opts.work.resolve()
    bad = 0
    for trick in opts.trick:
        said = attempt(opts, trick)
        bad += said != "ok"
        print(f"{trick}: {said}", flush=True)
    return int(bad > 0)


if __name__ == "__main__":
    sys.exit(main())
