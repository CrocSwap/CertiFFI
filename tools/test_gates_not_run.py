# SPDX-License-Identifier: Apache-2.0
"""gates.py says OK, NOT RUN or FAILED: NOT RUN only for something that was never there, and never with exit code 0."""
from pathlib import Path
import contextlib
import io
import json
import os
import re
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import Mock, patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gates

NINE = ("C-card", "C-below", "C-generic", "C-thin", "C-claim", "C-fixture", "G-exec", "G-ledger", "C-constraint")
PIN = "0" * 64
KERNEL = ["INFO VHE: 22 plants, 1.09 s", "INFO VDSO: 0 plants, 0.10 s",
          "BAD VDSO: /x/deploy/checks/VDSO/plants.py rc 1, 0 plants: tools/kernel_text.py", "    ^^^^",
          "ValueError: kernel text drift", "", "C-constraint: BAD 18.5714 s"]


def run(found, *options, missing=()):
    """Exit code and output of gates.py, if its checks find this: {name: findings}."""
    out = io.StringIO()
    table = [(n, v if callable(v) else lambda root, mods, v=v: list(v)) for n, v in found.items()]
    with patch.object(gates, "GATES", table), patch.object(gates, "lacking", lambda root: missing or {}), patch.object(gates, "parse", lambda root: ["a module"]), \
            patch.object(sys, "argv", ["gates.py", *options]), contextlib.redirect_stdout(out):
        try:
            gates.main()
        except SystemExit as e:
            return e.code, out.getvalue()
    return None, out.getvalue()


class NotRun(unittest.TestCase):
    def test_exit_codes(self):
        ok, waits, wrong = [], [gates.NOT_RUN + "needs x"], ["wrong"]
        far = [gates.NOT_RUN + "one part of this check " + gates.ELSEWHERE]
        for found, code, last in (
                ([ok, ok], 0, "2 checks: 2 OK."),
                ([ok, [gates.PART + "x"]], 0, "2 checks: 2 OK. 1 of the OK ran only in part."),
                ([ok, waits], 3, "2 checks: 1 OK, 0 failed, 1 not run. Nothing was found wrong in what ran. "
                                 "What the other one looks for is not checked; see above what it needs."),
                ([ok, far], 3, "2 checks: 1 OK, 0 failed, 1 not run. Nothing was found wrong in what ran. "
                               "The one not run needs the kernel of our own computer: elsewhere this is the best result."),
                ([far, waits], 3, "2 checks: 0 OK, 0 failed, 2 not run. Nothing was found wrong in what ran. "
                                  "What the other 2 look for is not checked. To run 1 of them, see above."),
                ([waits, waits], 3, "2 checks: 0 OK, 0 failed, 2 not run. Nothing was found wrong in what ran. "
                                    "What the other 2 look for is not checked; see above what they need."),
                ([wrong, waits], 1, "2 checks: 0 OK, 1 failed, 1 not run. See FAILED and NOT RUN above."),
                ([ok, waits + wrong], 1, "2 checks: 1 OK, 1 failed, 0 not run. See FAILED above.")):
            got, out = run({f"C-{i}": v for i, v in enumerate(found)})
            self.assertEqual((got, out.splitlines()[-1]), (code, last))

    def test_each_of_the_nine_is_no_pass(self):
        self.assertLessEqual(set(NINE), {n for n, _ in gates.GATES})
        for name in NINE:
            code, out = run({name: ["INFO x", gates.NOT_RUN + "needs x"], "C-other": []})
            self.assertEqual(code, 3, name)
            self.assertRegex(out, rf"(?m)^{name}: NOT RUN [\d.]+ s$")

    def test_words(self):
        """One reason is said once; the findings are counted; what is not run is no finding."""
        said = run({"C-a": [gates.NOT_RUN + "x"], "C-b": [gates.NOT_RUN + "x"], "C-c": [gates.NOT_RUN + "y"], "C-d": ["w", "w"], "C-e": ["w"]})[1]
        self.assertEqual(re.sub(r"[\d.]+ s$", "T", said, flags=re.M).splitlines()[1:-2],
                         ["C-a: NOT RUN T", "  NOT RUN x", "C-b: NOT RUN T", "  NOT RUN for the same reason as C-a", "C-c: NOT RUN T",
                          "  NOT RUN y", "C-d: FAILED, 2 findings, T", "  w", "  w", "C-e: FAILED, 1 finding, T", "  w"])

    def test_a_land_takes_only_code_0(self):
        """The line of the land hook, and what landcheck reads."""
        here = Path(gates.__file__).parent
        hook = (here / "reference-transaction.sh").read_text(encoding="utf-8")
        self.assertRegex(hook, r'if ! out=\$\([^\n]*python3 -I "\$t/tools/gates\.py"[^\n]*2>&1\); then\n[^\n]*REFUSED')
        shell = 'if ! out=$(exit "$1" 2>&1); then echo refused; else echo admitted; fi'
        said = [subprocess.run(["bash", "-c", shell, "-", c], capture_output=True, text=True).stdout.strip() for c in "013"]
        self.assertEqual(said, ["admitted", "refused", "refused"])
        text = (here / "landcheck").read_text(encoding="utf-8")
        self.assertIn("if rc != 0 or missing:\n                    errors.append(", text)
        forms = set(re.findall(r're\.match\(r"(\(\[GC\][^"]+)", l\)', text))
        self.assertEqual(len(forms), 1)
        for word in ("OK", "NOT RUN", "LEFT OUT", "FAILED, 1 finding,", "FAILED, 2 findings,"):
            self.assertEqual(re.match(*forms, f"C-card: {word} 0.1 s").group(2), word)
        self.assertRegex(run({"C-x": [gates.PART + "y"]})[1], r"(?m)^C-x: OK [\d.]+ s, but it ran only in part$")
        self.assertIn('", ran only in part" * l.endswith(", but it ran only in part")', text)       # what the stamp then says

    def library(self, change=None, module="IsaWitness.A.B", error=None):
        """What is said when IsaWitness.A.B was not compiled and `change` was made to the package."""
        with tempfile.TemporaryDirectory() as tmp:
            root = os.path.realpath(tmp)
            package = Path(root, ".lake/packages/IsaWitness")
            lib = package / ".lake/build/lib/lean"
            for f in ("IsaWitness/A.lean", "IsaWitness/A/B.lean", "IsaWitness/A/C.lean"):
                (package / f).parent.mkdir(parents=True, exist_ok=True)
                (package / f).write_text("x")
            (lib / "IsaWitness/A").mkdir(parents=True)
            for f in ("IsaWitness/A", "IsaWitness/A/C"):
                for end in (".olean", ".ilean", ".olean.hash"):
                    (lib / (f + end)).write_text("x")
            if change:
                change(package, lib)
            line = (f"/tmp/phasec-sem-x/PhasecSemantic.lean:1:0: error: object file '{lib}/{module.replace('.', '/')}.olean' "
                    f"of module {module} does not exist")
            return gates.isawitness_not_compiled(root, *([line] if error is None else error(line)))

    def test_never_compiled(self):
        said = self.library()
        self.assertTrue(said.startswith(gates.NOT_RUN))
        self.assertIn("1 of the 3 files", said)
        self.assertIn("lake build @IsaWitness", said)

    def test_a_linked_folder_is_looked_into(self):
        def linked(package, lib):
            (lib / "IsaWitness/A").rename(package / "elsewhere")
            (lib / "IsaWitness/A").symlink_to(package / "elsewhere")
        self.assertTrue(self.library(linked))
        self.assertIsNone(self.library(lambda p, lib: (linked(p, lib), (p / "elsewhere/C.olean").write_text(""))))

    def test_damaged_or_half_built_is_a_failure(self):
        def empty(package, lib): (lib / "IsaWitness/A/C.olean").write_text("")
        def half(package, lib): (lib / "IsaWitness/A/B.ilean").write_text("x")
        def other_half(package, lib): (lib / "IsaWitness/A/C.olean").unlink()
        def link(package, lib): (lib / "IsaWitness/A/B.olean").symlink_to("/nowhere")
        def begun(package, lib):
            (package / ".lake/build/ir/IsaWitness/A").mkdir(parents=True)
            (package / ".lake/build/ir/IsaWitness/A/B.c").write_text("x")
        def no_source(package, lib): (package / "IsaWitness/A/B.lean").unlink()
        for change in (empty, half, other_half, link, begun, no_source):
            self.assertIsNone(self.library(change), change.__name__)

    def test_another_message_is_a_failure(self):
        self.assertIsNone(self.library(module="IsaWitness.A.C"))        # it is there, so the message is about something else
        self.assertIsNone(self.library(module="CertiFFI.A.B"))
        self.assertTrue(self.library(error=lambda l: [l + "\n", "info: IsaWitness: remote URL changed\n"]))
        for error in (lambda l: [l + "\nx.lean:2:0: error: y"], lambda l: [l, "error: y"], lambda l: [l + "\n" + l], lambda l: [""],
                      lambda l: [l.replace("does not exist", "is damaged")], lambda l: [l.replace("/A/B", "/A/X")]):
            self.assertIsNone(self.library(error=error))

    def test_nothing_built(self):
        with tempfile.TemporaryDirectory() as root:
            module = type("M", (), {"name": "CertiFFI.A"})
            def said():
                gates._SEM.clear()
                self.addCleanup(gates._SEM.clear)
                return gates.sem_bad(root, [module], "C-thin")
            self.assertEqual(said(), [gates.NOT_BUILT])
            Path(root, ".lake/build/lib/lean/CertiFFI").mkdir(parents=True)
            self.assertEqual(said(), ["no .olean for CertiFFI.A (build first)"])

    def test_kernel(self):
        yes, no = (lambda pin: True), (lambda pin: False)
        self.assertTrue(gates.only_the_kernel_differs(KERNEL, PIN, True, yes))
        self.assertFalse(gates.only_the_kernel_differs(KERNEL, PIN, False, yes))    # another kernel on our own computer
        self.assertFalse(gates.only_the_kernel_differs(KERNEL, PIN, True, no))      # it says so, but the kernel is the pinned one
        for lines in (KERNEL[:2] + ["BAD VHE: plant x does not meet its expectation"] + KERNEL[2:],
                      [l.replace("rc 1, 0 plants", "rc 1, 3 plants") for l in KERNEL],
                      [l.replace("kernel text drift", "kernel word round trip") for l in KERNEL],
                      [l.replace("BAD VDSO", "BAD VHE") for l in KERNEL], KERNEL[:-1], KERNEL[:2], []):
            self.assertFalse(gates.only_the_kernel_differs(lines, PIN, True, yes), lines)

    def test_a_part_is_never_the_best_result(self):
        far = {"C-constraint": [gates.NOT_RUN + gates.ELSEWHERE]}
        self.assertTrue(run(far)[1].endswith(" needs the kernel of our own computer: elsewhere this is the best result.\n"))
        for option in (["--no-semantic"], ["--only", "C-constraint"]):
            code, out = run(far, *option)
            self.assertEqual(code, 3)
            self.assertTrue(out.endswith(" The one not run needs the kernel of our own computer.\n"), out)
        gates.ARGS.no_semantic = False

    def test_no_semantic(self):
        """What looked at nothing is not called OK, and a failure stays one."""
        self.addCleanup(setattr, gates.ARGS, "no_semantic", False)
        said = ["INFO semantic part not run (--no-semantic: x)"]
        code, out = run({"C-thin": said, **{n: said for n in gates.ONLY_LEAN}}, "--no-semantic")
        self.assertEqual(code, 0)
        self.assertTrue(out.endswith("5 checks: 1 OK, 0 failed, 4 left out. 1 of the OK ran only in part.\n"), out)
        self.assertRegex(out, r"(?m)^G-exec: LEFT OUT [\d.]+ s\n  INFO --no-semantic leaves this check out; it needs the compiled library$")
        self.assertEqual(out.count("LEFT OUT"), 4)
        self.assertIn("2 checks: 0 OK, 0 failed, 1 not run, 1 left out.",
                      run({"G-exec": said, "C-constraint": [gates.NOT_RUN + "x"]}, "--no-semantic")[1])
        self.assertNotIn("LEFT OUT", run({n: [] for n in gates.ONLY_LEAN})[1])
        self.assertEqual(run({"G-ledger": ["cannot read owner ledgers"]}, "--no-semantic")[0], 1)
        # which checks these are: all that say nothing but this line when the Lean run is left out
        with patch.object(gates.ARGS, "no_semantic", True):
            for name in ("C-split", "C-fixture", "G-exec"):
                gates._SEM.clear()
                self.assertEqual(len(dict(gates.GATES)[name]("/nowhere", [])), 1)

    def test_missing_programs_are_named(self):
        with tempfile.TemporaryDirectory() as root, patch.dict(os.environ, {"PATH": root, "HOME": root}, clear=True):
            Path(root, "lake-manifest.json").write_text('{"packages": [{"name": "IsaWitness"}, {"name": "OSWitness"}]}')
            said = gates.lacking(root)
            code, out = run({"C-tests": [], "C-layer": []}, missing=said)
            self.assertEqual(code, 3)
            self.assertEqual(re.findall(r"^MISSING the (.+?)\. ", out, re.M),
                             ["program git", "program objdump", "program readelf", "program lake", "program clang",
                              "downloaded files", "package IsaWitness", "package OSWitness"])
            self.assertNotIn("FAILED", out)
            self.assertIn("C-tests: NOT RUN ", out)
            self.assertIn("C-layer: OK ", out)
            self.assertIn("MISSING", out.splitlines()[-1])
            for name in ("git", "aarch64-linux-gnu-objdump", "readelf", "lake"):
                Path(root, name).write_text("#!/bin/sh\n")
                Path(root, name).chmod(0o755)
            self.assertEqual(len(gates.lacking(root)), 3)
        code, out = run({"C-tests": [], "C-layer": ["wrong"]}, missing=said)
        self.assertEqual(code, 1)
        self.assertIn("1 failed, 1 not run. See FAILED and NOT RUN above.", out)
        self.assertIn("MISSING", out.splitlines()[-1])
        self.assertEqual(run({"C-x": []}, missing=said)[0], 0)
        self.assertEqual(run({"C-tests": [], "C-layer": []}, "--only", "C-layer", missing=said)[0], 0)

    def test_every_gate_has_a_row(self):
        for flag in (False, True):
            self.assertEqual(set(gates.needs(flag)), {n for n, _ in gates.GATES})

    def test_release_runs_without_a_row(self):
        check = Mock(return_value=["wrong"])
        with patch.object(gates, "RELEASE_GATES", [("C-imgbind", check)]):
            code, out = run({}, "--release", missing={"git": "the program git"})
        check.assert_called_once()
        self.assertEqual(code, 1)
        self.assertIn("C-imgbind: FAILED,", out)
        self.assertNotIn("MISSING", out.splitlines()[-1])

    def test_missing_and_damaged(self):
        lean = "C-card C-below C-generic C-thin C-split C-claim C-fixture G-exec G-ledger C-regress"
        packages = lean + " G-dep C-importall C-constraint C-evidence C-level"      # C-release says it itself, see below
        elf = "C-const C-evidence C-ctkernel"
        rows = {
            "git": (lean + " G-dep C-release G-lock C-const C-regen C-constraint C-evidence C-level C-tactic C-tests",
                    "sudo apt-get install git"),
            "objdump": (elf + " C-flow C-regen", "sudo apt-get install binutils"),
            "readelf": (elf, "sudo apt-get install binutils"),
            "lake": (lean, "Install elan as docs/BUILDING.md says"),
            "inputs": (lean + " C-constraint C-const C-regen C-evidence C-flow C-gen C-level", "python3 tools/fetch-inputs.py"),
            "IsaWitness": (packages, "lake env true"), "OSWitness": (packages, "lake env true"),
        }
        with tempfile.TemporaryDirectory() as root, patch.dict(os.environ, {"PATH": root, "HOME": root}, clear=True):
            Path(root, "lake-manifest.json").write_text('{"packages": [{"name": "IsaWitness"}, {"name": "OSWitness"}]}')
            paths = {key: Path(root, key) for key in rows}
            os.environ["CF_REGEN_INPUTS"] = str(paths["inputs"])
            for pkg in ("IsaWitness", "OSWitness"):
                paths[pkg] = Path(root, ".lake/packages", pkg)
                paths[pkg].parent.mkdir(parents=True, exist_ok=True)
            Path(root, "clang").touch()
            for path in paths.values():
                path.touch()     # present but wrong: empty, not executable, or a file in place of a folder
            self.assertFalse(gates.lacking(root))
            for key, (names, command) in rows.items():
                with self.subTest(key=key):
                    paths[key].unlink()
                    missing = gates.lacking(root)
                    paths[key].touch()
                    self.assertEqual(list(missing), [key])
                    checks = {n: Mock(return_value=[]) for n, _ in gates.GATES}
                    code, out = run(checks, missing=missing)
                    self.assertEqual(code, 3)
                    self.assertIn("  NOT RUN this check needs " + missing[key], out)
                    self.assertIn(command, missing[key])
                    self.assertEqual(set(re.findall(r"^([GC]-\w+): NOT RUN ", out, re.M)), set(names.split()))
                    for n, check in checks.items():
                        self.assertEqual(check.call_count, int(n not in names.split()), n)
                    wrong = {n: Mock(return_value=["damaged"]) for n in names.split()}
                    code, out = run(wrong, missing=gates.lacking(root))
                    self.assertEqual(code, 1)
                    for n, check in wrong.items():
                        check.assert_called_once()
                        self.assertIn(n + ": FAILED,", out)
            Path(root, "clang").unlink()        # Lean brings it: only without lake, too, it is missing
            self.assertFalse(gates.lacking(root))
            paths["lake"].unlink()
            missing = gates.lacking(root)
            self.assertEqual(list(missing), ["lake", "clang"])
            out = run({n: [] for n, _ in gates.GATES}, missing=missing)[1]
            self.assertEqual(set(re.findall(r"^([GC]-\w+): NOT RUN ", out, re.M)), set((lean + " C-const C-regen C-ctkernel").split()))
            paths["lake"].touch()
            for path in paths.values():
                path.unlink()
                path.symlink_to("broken")
            self.assertFalse(gates.lacking(root))

    def test_a_package_that_the_repository_forgets(self):
        """If lake-manifest.json does not name it, or can't be read, G-dep and the others run and fail."""
        with tempfile.TemporaryDirectory() as root:
            file = Path(root, "lake-manifest.json")
            packages = lambda: [k for k in gates.lacking(root) if k in gates.DEPS]
            self.assertEqual(packages(), [])
            for text, missing in (('{"packages": [{"name": "IsaWitness"}]}', ["IsaWitness"]), ('{"packages": []}', []), ("{}", []),
                                  ("[]", []), ('{"packages": [1]}', []), ("no JSON", []),
                                  ('{"packages": [{"name": "IsaWitness"}, {"name": "OSWitness"}]}', ["IsaWitness", "OSWitness"])):
                file.write_text(text)
                self.assertEqual(packages(), missing, text)

    def test_c_release_without_packages(self):
        """It compares the pins in any case and needs a package only for the tag. A package that lake-manifest.json takes from a folder of this
        computer is read there."""
        a, b = "a" * 40, "b" * 40
        with tempfile.TemporaryDirectory() as root:
            def write(url="https://x/", rev=a, table=True):
                Path(root, "tools").mkdir(exist_ok=True)
                Path(root, "lake-manifest.json").write_text(json.dumps({"packages": [
                    {"name": n, "type": "git", "url": url + n, "rev": a, "inputRev": a} for n in gates.DEPS]}))
                Path(root, "lakefile.toml").write_text("".join(f'[[require]]\nname = "{n}"\ngit = "{url}{n}"\nrev = "{rev}"\n\n' for n in gates.DEPS))
                Path(root, "tools/lock.tsv").write_text("file\ttools/release.tsv\t0\n")
                Path(root, "tools/claim-deploy.tsv").touch()
                Path(root, "tools/release.tsv").unlink(missing_ok=True)
                if table:
                    Path(root, "tools/release.tsv").write_text("package\ttag\trev\n" + "".join(f"{n}\tv0.1\t{a}\n" for n in gates.DEPS))

            def said():
                tagged, verify = Mock(return_value=False), Mock()
                with patch.object(gates, "deployment", return_value={"tagged": tagged, "verify": verify}):
                    code, out = run({"C-release": lambda _, mods: gates.c_release(root, mods)}, missing=gates.lacking(root))
                return code, out, [c.args[0] for c in tagged.call_args_list], verify.call_count

            packages = Path(root, ".lake/packages")
            write()
            code, out, read, verified = said()
            self.assertEqual((code, read, verified), (3, [], 0), out)
            self.assertIn("  NOT RUN this check needs the package IsaWitness. Run lake env true. It also needs the package OSWitness. Run lake env true", out)
            self.assertIn("MISSING", out.splitlines()[-1])
            write(rev=b)                                                # a wrong pin is found without any package
            self.assertEqual(said()[0], 1)
            write(table=False)
            self.assertEqual(said()[0], 1)
            write()
            for there, code, count in (("OSWitness", 3, 1), ("IsaWitness", 0, 1)):
                Path(packages, there).mkdir(parents=True)
                got = said()
                self.assertEqual((got[0], got[3]), (code, count), got[1])
            Path(packages, "IsaWitness").rmdir()
            write(url=root + "/away/")                                  # from a folder of this computer: read there, .lake/packages does not matter
            got = said()
            self.assertEqual((got[0], got[2], got[3]), (0, [f"{root}/away/{n}" for n in gates.DEPS], 1), got[1])

    def test_missing_with_no_semantic(self):
        """Then nothing needs Lake, but some checks still read the owners' records, the land base or the deployment."""
        self.addCleanup(setattr, gates.ARGS, "no_semantic", False)
        ten = "C-card C-below C-generic C-thin C-split C-claim C-fixture G-exec G-ledger C-regress".split()
        said = {n: ["INFO semantic part not run (--no-semantic: x)"] for n in ten}
        self.assertIn("10 checks: 6 OK, 0 failed, 4 left out.", run(said, "--no-semantic", missing={"lake": "lake"})[1])
        for keys, names in ((["lake"], ""), (["git"], "C-below C-claim"), (["inputs"], "C-generic C-claim G-ledger C-regress"),
                            (["IsaWitness", "OSWitness"], "C-claim")):
            code, out = run(said, "--no-semantic", missing={k: k for k in keys})
            self.assertEqual(code, 3 if names else 0, keys)
            self.assertEqual(set(re.findall(r"^([GC]-\w+): NOT RUN ", out, re.M)), set(names.split()), keys)
        code, out = run({"C-constraint": []}, missing={"OSWitness": "x"})
        self.assertEqual(code, 3)
        self.assertNotIn("best result", out)
        self.assertNotIn(gates.ELSEWHERE, out)

    def test_cross_readelf(self):
        with tempfile.TemporaryDirectory() as root, patch.dict(os.environ, {"PATH": root, "HOME": root}, clear=True):
            tool = Path(root, "aarch64-linux-gnu-readelf")
            tool.touch()
            tool.chmod(0o755)
            self.assertNotIn("readelf", gates.lacking(root))
            said = Mock(return_value=Mock(stdout="LOAD 0 4000 0 1000 2000\n"))
            with patch.object(subprocess, "run", said):         # not started: a temporary folder may forbid programs
                self.assertEqual(gates.elf_constants("x")[0x4000], "LOAD start")
                self.assertEqual(gates.elf_span("x"), (0x4000, 0x6000))
            self.assertEqual([Path(c.args[0][0]).name for c in said.call_args_list], [tool.name] * 4)
            self.assertEqual([c.args[0][1] for c in said.call_args_list], ["-sW", "-lW", "-SW", "-lW"])

    def test_wrong_digest(self):
        for error, message in (
                (ValueError("wrong digest evidence/a"), "wrong digest evidence/a: this file is not the one we recorded. This check "
                 "says nothing about the proofs. If it belongs to the repository, git status shows whether you changed it; if it "
                 "was downloaded, run python3 tools/fetch-inputs.py"),
                (ValueError("other wrong digest a"), "check crashed: ValueError: other wrong digest a"),
                (OSError("wrong digest a"), "check crashed: OSError: wrong digest a")):
            code, out = run({"C-gen": Mock(side_effect=error)})
            self.assertEqual(code, 1)
            self.assertIn("C-gen: FAILED, 1 finding,", out)
            self.assertIn("  " + message + "\n", out)

    def test_a_crash_is_a_failure(self):
        def crash(root, mods):
            raise ValueError(gates.NOT_RUN + "x")
        with patch.object(gates, "GATES", [("C-x", crash)]), patch.object(gates, "parse", lambda root: ["a module"]), \
                patch.object(sys, "argv", ["gates.py"]), contextlib.redirect_stdout(io.StringIO()) as out:
            with self.assertRaises(SystemExit) as end:
                gates.main()
        self.assertEqual(end.exception.code, 1)
        self.assertIn("C-x: FAILED, 1 finding, ", out.getvalue())

    def test_split_and_time(self):
        for err, word, part in ((gates.NOT_BUILT, "NOT RUN", False), ("semantic run timed out (600 s)", "OK", True)):
            with patch.object(gates, "semantic", lambda root, mods: ([], err)):
                found = gates.c_split("/x", [])
            info = [x for x in found if x.startswith("INFO ")]
            self.assertEqual(gates.verdict(info, [x for x in found if x not in info]), (word, part))
        self.assertEqual(gates.verdict(gates.c_time("/x", []), []), ("OK", True))


if __name__ == "__main__":
    unittest.main()
