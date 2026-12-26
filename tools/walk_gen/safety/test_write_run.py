# SPDX-License-Identifier: Apache-2.0
"""The runner's branch for functions that write a struct. No Lean: the steps are replaced, the messages are read."""
import contextlib
import io
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from types import SimpleNamespace
from pathlib import Path
from unittest import mock

from . import matrix, write_run, write_struct
from ..encodings import decode
from ..kernel_encodings import ALL_ENCODINGS

CLAMP = """layout Demo from image using AAPCS64
struct Range size 8 [lo : U32 @ 0, hi : U32 @ 4]
def clamp (r : Range) : Range := if r.hi < r.lo then r.with_hi r.lo else r
certify Demo.clamp (r : rwStruct Range @ x0) returns void frame 0 keeps abi models clamp
"""
FIELDS = [dict(name="data", type="U64", offset=0, size=8, count=1), dict(name="len", type="U32", offset=8, size=4, count=1),
          dict(name="cap", type="U64", offset=16, size=8, count=1)]


def shape(null=False, array=True, result=(("bits", 0, 32),), needs=("true",), use="update"):
    arrays = [dict(name="d", element="U8", use="update", at=["field", "b", "data"], length=["field", "b", "cap"])] if array else []
    return dict(structs=[dict(name="b", type="Buf", use=use, at=["reg", 0], size=24, align=8, null=null, fields=FIELDS)], arrays=arrays,
                numbers=[dict(name="c", reg=1, bits=8)], order=["b", "d", "c"] if array else ["b", "c"], overlap=[["disjoint", "b", "d"]] if array else [],
                requires=list(needs), result=list(result), stack=0, ends="counted")


def report(changes=None, kept=11, interrupted=True, **more):
    s = shape(**more)
    changes = changes or {n: True for n, use in write_run.areas(s) if use == "update"}
    part = dict(layout="layout Demo ...", certify="certify Demo.f ... models put", letters=[], unused=[],
                definitions=[dict(name="put", written="put", text="def put ...", printed="fun ...", type=False, helpers=[])])
    return dict(abi="structwrite", status="pass", stage="complete", asked=s, unsure=[], shown=[part],
                accepted=dict(certificates=[dict(theorem="Demo.f.certified", model="put")], claims=["f"], kept=kept, changes=changes, model="put",
                              interface=["certifyDemo.f(b:rwStructBuf@x0)(c:U8@x1)returnsU32@x0frame0keepsabimodelsput"],
                              limits=[dict(symbol="f", constant=12, each=0)]),
                interrupted=dict(symbols=["f"], missing={}) if interrupted else dict(symbols=[], missing={"f": dict(function="f", word=3, instruction="0x1, sb", reason="why")}))


class Declared(unittest.TestCase):
    def test_which_files_come_here(self):
        self.assertTrue(write_run.declared(CLAMP))
        self.assertTrue(write_run.declared(CLAMP.replace("rwStruct", "woStruct")))
        self.assertFalse(write_run.declared(CLAMP.replace("rwStruct", "roStruct")))
        self.assertFalse(write_run.declared(CLAMP.replace("certify Demo", "-- certify Demo")))
        self.assertFalse(write_run.declared("def rwStruct := 1\ncertify Demo.f (x : U64 @ x0) returns x0 frame 0 keeps abi models f\n"))

    def test_refused_before_any_step(self):
        with tempfile.TemporaryDirectory() as d:
            source, result = Path(d) / "a.lean", dict(commands={}, sources={})
            source.write_text(CLAMP)
            matrix.run_case(Path(d) / "no.elf", source, 2, Path(d), "NS", Path(d) / "g", result)
            self.assertEqual(result["status"], "invalid")
            self.assertIn("--pass 2", result["reason"])
            self.assertFalse(result["commands"])

    def test_padding_and_equal_words_in_the_model(self):
        self.assertEqual(write_struct.header(CLAMP).order, ("r",))


class ByHand(unittest.TestCase):
    def test_refused_before_the_writes_start(self):
        with tempfile.TemporaryDirectory() as folder, mock.patch.object(write_run, "run") as run:
            file, result = Path(folder) / "clamp.lean", {}
            file.write_text(CLAMP)
            matrix.run_case(None, file, 2, Path(folder), "Unit", Path(folder), result, by_hand=True)
            run.assert_not_called()
            self.assertNotEqual(result.get("status"), "pass")
            self.assertTrue(matrix.summary(result).startswith(
                "Refused: Demo.clamp\na proof by hand is possible only for a function that takes numbers, not arrays."), matrix.summary(result))


class Message(unittest.TestCase):
    def test_the_claim_stands_above_the_long_texts(self):
        text = matrix.summary(report())
        self.assertLess(text.index("YOUR CLAIM AND YOUR MODEL"), text.index("The tool did not read your source."))
        self.assertIn("and the model if it uses the exchanged names", text)
        self.assertIn("with the memory and the result of the model", text)
        self.assertIn("- All pages of the code, and of the arrays, structs, tables and stack frame that the certify line declares", text)
        self.assertIn("The call itself changes no other byte that the program can read, also not the bytes of b that are in no field.", text)
        self.assertNotIn("The tool does not check that your model", text)      # Said once, below the model.
        self.assertIn("It cannot return with another result, get stuck", text)
        self.assertIn("in between. Another thread that reads b or d during the call, for example without taking the lock, can see new and old values "
                      "mixed. If the call is interrupted between two writes, this can last long.\n", text)
        self.assertIn("When a call that meets the conditions returns without an interruption, b and d hold what the model says.", text)
        void = matrix.summary(report(result=()))
        self.assertNotIn("the result of the model", void)
        self.assertNotIn("another result", void)
        self.assertIn("It cannot leave anything else in b or d, get stuck or run forever.", void)

    def test_interrupted_calls(self):
        text = matrix.summary(report())
        self.assertIn("LIMIT ON INSTRUCTIONS: at most 12 until", text)
        self.assertIn("INTERRUPTED RUNS: a second theorem", text)
        self.assertNotIn("NO RESULT FOR INTERRUPTED RUNS", text)
        text = matrix.summary(report(interrupted=False))
        self.assertIn("NO RESULT FOR INTERRUPTED RUNS", text)
        self.assertNotIn("INTERRUPTED RUNS: a second theorem", text)
        self.assertIn("proves nothing", text)

    def test_what_acceptance_found(self):
        function = SimpleNamespace(words=(0xD65F03C0, 1), rows=(SimpleNamespace(tag="ret"), SimpleNamespace(tag="other")))
        self.assertEqual(write_run.interrupted(dict(symbol="f"), function), dict(symbols=["f"], missing={}))
        self.assertEqual(write_run.interrupted(dict(symbol="f", why="x"), function)["missing"]["f"]["word"], 1)
        function.rows = function.rows[:1]
        self.assertEqual(write_run.interrupted(dict(symbol="f", why="x"), function)["missing"]["f"]["lean"], "x")

    def test_array(self):
        text = matrix.summary(report(needs=["le", ["field", "b", "len"], ["field", "b", "cap"]]))
        for words in ("PROVISIONAL  Demo.f.certified\nTHIS IS NOT A PASS.", "examined only by their author: how it reads your author file", "b and d hold what the model says",
                      "d starts where b.data points and has b.cap elements of type U8", "For calls in which d and b overlap nothing is said, unless d has no elements", "in the same way as b, but at any address",
                      "The tool does not check that there is room", "If b, or the memory of d, was freed", "may then also write outside its memory", "is what was asked for.\n", "The check compares memory only at the return", "Lean has checked that at least one call", "`requires`", "X11 to X30 and SP",
                      "the low 32 bits of X0", "A number argument of 8 bits"):
            self.assertIn(words, text)
        self.assertNotIn("WARNING: The tool found no call", text)
        self.assertNotIn("Pointer fields are numbers", text)

    def test_null_and_no_array(self):
        text = matrix.summary(report(null=True, array=False))
        for words in ("(x0): 0, or the address of 24 bytes", "For b = 0 the model gets none", "b holds what the model says", "Pointer fields are numbers here"):
            self.assertIn(words, text)
        self.assertNotIn("0 is not allowed", text)
        self.assertNotIn("`requires`", text)
        self.assertNotIn("x0 and x1 were not checked", text)
        self.assertNotIn("NO return value", text)
        self.assertIn("If b was freed", text)

    def test_void_and_numbers(self):
        text = matrix.summary(report(array=False, result=(), kept=3))
        self.assertIn("x0 and x1 were not checked", text)
        self.assertIn("they check the layout, not the return type. The certify line says `returns void`: this check covered NO return value.\n", text)
        self.assertNotIn("apart from the result", text)
        pointer = report()
        pointer["accepted"]["interface"] = [pointer["accepted"]["interface"][0].replace("(c:U8@x1)", "(c:U64@x1)")]
        self.assertIn("If `c` is a pointer in your function, this check is about the address", matrix.summary(pointer))
        wide = report()
        wide["asked"]["arrays"][0]["element"] = "U32"
        self.assertIn("in the same way as b, but its address must be a multiple of 4", matrix.summary(wide))

    def test_no_call_changes_an_area(self):
        text = matrix.summary(report(changes=dict(b=True, d=False)))
        self.assertIn("WARNING: The tool found no call in which `put` changes d.", text)
        self.assertNotIn("changes b.", text)
        self.assertNotIn("a function that does nothing", text)
        text = matrix.summary(report(changes=dict(b=False, d=True), needs=["le", ["field", "b", "len"], ["field", "b", "cap"]]))
        self.assertIn("Then a function that does nothing would get this result, too.\n", text)

    def test_no_result_is_called_a_pass(self):
        kinds = (report(), report(result=()), report(null=True), report(array=False), report(interrupted=False), report(needs=("le", "a", "b")))
        for one in kinds:
            for status in ("pass", write_run.PROVISIONAL):
                text = matrix.summary(dict(one, status=status))
                self.assertTrue(text.startswith("PROVISIONAL  Demo.f.certified\nTHIS IS NOT A PASS."))
                self.assertFalse([line for line in text.splitlines() if line.startswith("PASS")])
                self.assertNotRegex(text, r"(?i)\b(this|the) pass\b")

    def test_the_request_stands_once(self):
        """`summary` adds the request to a failure. A provisional result is none."""
        for request in ({"status": "missing"}, {"status": "withheld"}, {"status": "recorded", "text": "Check put."}):
            with self.subTest(request=request), mock.patch.object(matrix.request_text, "block", return_value="REQUEST\n"):
                shown = [matrix.summary(dict(report(), status=s, request=request)) for s in ("pass", write_run.PROVISIONAL)]
                self.assertEqual(shown[0], shown[1])
                self.assertLessEqual(shown[1].count("REQUEST\n"), 1)

    def test_the_paths_of_the_user_stay(self):
        with mock.patch.object(matrix, "files", return_value="This pass is about the function `f` in /w/the pass /a.elf.\n"):
            self.assertIn("This check is about the function `f` in /w/the pass /a.elf.\n", matrix.summary(report()))

    def test_the_words_of_the_author_stay(self):
        one = report()
        words = "/-- The pass that this pass checks. This pass is mine. -/ def put ..."
        one["shown"][0]["definitions"][0]["text"] = words
        self.assertIn(words, matrix.summary(one))

    def test_status_and_exit_code(self):
        """Through `main`: only a write ends with 3, only after every check, and only it keeps its entry beside a pass."""
        def ended(abi, status):
            def run(elf, user, attempt, out, ns, folder, result, by_hand=False):
                (out / "acceptance.log").write_text("Demo.a.certified")
                result.update(status=status, stage="complete", accepted={"theorem": "Demo.a.certified"}, proofs=[], author=author)
                result.update(dict(abi=abi) if abi else {})
            return run
        for abi, status, changed, code, last in (("structwrite", "pass", 0, 3, "provisional"), ("structwrite", "pass", 1, 1, "error"),
                                                 ("structwrite", "gap", 0, 1, "gap"), ("structwrite", "command_failed", 0, 1, "command_failed"),
                                                 ("scalar", "pass", 0, 0, "pass"), (None, "pass", 0, 0, "pass"), ("scalar", "gap", 0, 1, "gap")):
            with self.subTest(abi=abi, status=status, changed=changed), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                (root / "in.lean").write_text("text")
                (root / "in.elf").write_bytes(b"")
                (root / "co/CertiFFI/Programs").mkdir(parents=True)
                (root / "co/lakefile.toml").write_text("")
                author = matrix.digest(root / "in.lean")
                states = [dict(head="h", tracked_status="", author="a", elf="e", n=n) for n in (0, changed)]
                argv = ["matrix", "--head", "h", "--elf", str(root / "in.elf"), "--author", str(root / "in.lean"), "--out", str(root / "out")]
                before = os.getcwd()
                os.chdir(root / "co")
                try:
                    with mock.patch.object(matrix, "inventory", side_effect=states), mock.patch.object(matrix, "run_case", ended(abi, status)), \
                            mock.patch.object(matrix, "summary", return_value=""), mock.patch.object(sys, "argv", argv), \
                            mock.patch.object(matrix.user_text, "files", return_value=author), contextlib.redirect_stdout(io.StringIO()):
                        self.assertEqual(matrix.main(), code)
                finally:
                    os.chdir(before)
                result = json.loads((root / "out/result.json").read_text())
                self.assertEqual((result["status"], "accepted" in result, "checked" in result, (root / "out/acceptance.log").exists()),
                                 (last, code == 0, code == 3, code != 1))

    def test_a_proof_that_did_not_end(self):
        """An error about a goal speaks of the model. A killed Lean, or one without steps left, does not."""
        for log, code, decided in (("", 124, False), ("error: Lean exited with code 137\n", 1, False),
                                   ("error: Gen/Proof.lean:3:1: (deterministic) timeout at `whnf`\n", 1, False),
                                   ("error: Gen/Proof.lean:3:1: unsolved goals\n⊢ a = b\n", 1, True)):
            with self.subTest(log=log), tempfile.TemporaryDirectory() as d:
                one = dict(commands={}, abi="structwrite", status="command_failed", stage="Gen.Proof")
                with self.assertRaises(Exception):
                    matrix.record_command(Path(d), "Gen.Proof", [sys.executable, "-c", f"print({log!r}, end=''); raise SystemExit({code})"], one)
                text = matrix.summary(one)
                self.assertEqual(text.startswith("Lean could not prove that the program does what the model says."), decided)
                self.assertEqual(text.startswith("Lean did not finish the proof."), not decided)
                self.assertNotIn("PASS", text)

    def test_failures(self):
        for stage, words in (("Gen.Proof", "Lean could not prove"), ("Gen.Types", "tool fault in Gen.Types"), ("Author", "Author check failed")):
            text = matrix.summary(dict(abi="structwrite", status="command_failed", stage=stage))
            self.assertIn(words, text)
            self.assertNotIn("PASS", text)
            self.assertNotIn("PROVISIONAL", text)
        # A wrong header is the user's to repair, so it is no "tool limit".
        text = matrix.summary(dict(abi="structwrite", status="gap", stage="generate", reason="why"))
        self.assertEqual(text, "The tool cannot work with this input. It stopped at generate. why\n" + matrix.NOT_THE_END)

    def test_a_right_model_can_stay_open(self):
        text = matrix.summary(dict(abi="structwrite", status="command_failed", stage="Gen.Proof"))
        self.assertIn("This alone does not show that the model is wrong.", text)
        self.assertIn("with the same widths", text)
        self.assertIn("search for `unsolved goals`", text)      # the log can be long, and warnings in it have a `⊢`, too
        self.assertNotIn("Most likely", text)

    def test_the_condition_and_the_model(self):
        words = "What your model says for such calls was not checked, right or wrong."
        self.assertIn(words, matrix.summary(report(needs=["le", ["field", "b", "len"], ["field", "b", "cap"]])))
        self.assertNotIn(words, matrix.summary(report()))

    def test_padding_has_no_assertion_line(self):
        """The guide advises to declare padding as a field `pad`. The lines must then still compile with the user's type."""
        one = report(array=False)
        one["asked"]["structs"][0]["fields"] = [*FIELDS[:2], dict(name="pad", type="U32", offset=12, size=4, count=1), FIELDS[2]]
        text = write_run.assertions(one)
        self.assertNotIn(")->pad", text)
        self.assertNotIn("Buf, pad)", text)
        self.assertIn("The lines say nothing about pad: the tool takes a field with this name for padding", text)
        self.assertNotIn("for padding", write_run.assertions(report(array=False)))
        for name, there in (("pad", False), ("pad2", False), ("_pad", False), ("padding1", False), ("padded", True), ("pads", True), ("ipad", True)):
            with self.subTest(name):
                one["asked"]["structs"][0]["fields"][2]["name"] = name
                self.assertEqual(f")->{name}" in write_run.assertions(one), there)
        if cc := shutil.which("gcc") or shutil.which("clang"):
            one["asked"]["structs"][0]["fields"][2]["name"] = "pad"
            text = write_run.assertions(one)
            lines = text[text.index("#define"):text.index("Rust, with")]
            for kind, good in (("uint64_t", True), ("uint32_t", False)):
                source = f"#include <stddef.h>\n#include <stdint.h>\ntypedef struct {{ uint64_t data; uint32_t len; {kind} cap; }} Buf;\n{lines}"
                run = subprocess.run([cc, "-x", "c", "-std=gnu11", "-fsyntax-only", "-"], input=source, text=True, capture_output=True)
                self.assertEqual(run.returncode == 0, good, run.stderr)


class Acceptance(unittest.TestCase):
    """What the runner does with the answer of `accept-write`."""
    def answer(self, **change):
        accepted = dict(certified="clamp", model="clamp", kept=3, changes=dict(r=True), axioms=[],
                        limits=[dict(symbol="clamp", constant=5, each=0)], interrupted=[dict(symbol="clamp")]) | change
        reading = dict(shown=[dict(certify="", layout="", definitions=[], letters=[], unused=[])], unsure=[], models=["clamp"], certify=["certify Demo.clamp ( r : rwStruct Range @ x0 ) returns void"],
                       parameters=[["r"]], header=dict(layout="l", certify="c models clamp"))
        files = {k + ".lean": k for k in ("Gen/Types", "Author", "Gen/Proof")} | {"request.json": json.dumps(dict(header=shape(array=False) | dict(
            structs=[dict(name="r", use="update")], order=["r"]), code=[1, [2]]))}
        sent = []

        def command(out, key, args, result):
            sent.append((key, args))
            return json.dumps({"model": reading, "acceptance": accepted}.get(key, {}))
        with tempfile.TemporaryDirectory() as d, mock.patch.object(matrix, "record_command", command), \
                mock.patch.object(matrix, "local_mirrors", lambda *a: ["lake"]), mock.patch.object(write_struct, "emit", lambda *a: files), \
                mock.patch.object(write_run.linked, "load_image", lambda *a: dict(clamp=None)), \
                mock.patch.object(write_run.elfwords, "read", lambda *a: ("elf", dict(clamp=(0x10000000, [7, 8])))):
            d = Path(d)
            source, result = d / "a.lean", dict(commands={}, sources={})
            source.write_text(CLAMP)
            (d / "input.lean").write_text(CLAMP)
            (d / "before.json").write_text(json.dumps(dict(elf="elf", author=matrix.digest(source))))
            matrix.run_case(d / "x.elf", source, 1, d, "NS", d / "g", result)
        return result, sent

    def test_a_refusal_keeps_its_reason(self):
        """Through `run_case`: a fault in its last step once hid the reason of most refusals."""
        head = "layout Demo from image using AAPCS64\nstruct T size 16 [a : U64 @ 0, b : U32 @ 8]\n"
        text = head + "def f (t : T) (n : U32) : T := t.with_b n\ncertify Demo.f (t : rwStruct T @ x0) (n : U32 @ x1) returns void frame 0 keeps abi\n  models f\n"
        ret = 0xD65F03C0
        cases = dict(null=[0xB4000040, 0xB9000801, ret], no_field=[0xB9000C01, ret], size=[0xF9000401, ret], part=[0x79001001, ret],
                     moved=[0x91002000, 0xB9000001, ret], loop=[0x71000421, 0x54FFFFE1, 0xB9000801, ret], division=[0x1AC10821, 0xB9000801, ret],
                     nothing_written=[ret], address=[0xF9000000, ret], call=[0x94000002, ret, ret], vector=[0xFD400000, ret])
        want = dict(null="does not allow NULL", no_field="Byte 12 is in no field", size="writes bytes 8 to 15", part="only a part of the field b",
                    moved="first adds 8 to the address", loop="has a loop", division="unsigned division", nothing_written="never writes t",
                    address="stores the address t", call="calls another function", vector="-mgeneral-regs-only")
        for name, words in cases.items():
            def load(*_):
                rows = tuple(decode("f", i, x, ALL_ENCODINGS) for i, x in enumerate(words))
                return dict(f=SimpleNamespace(name="f", pc=0x10000000, words=tuple(words), rows=rows))
            with self.subTest(name), tempfile.TemporaryDirectory() as d, mock.patch.object(write_run.linked, "load_image", load), \
                    mock.patch.object(write_run.elfwords, "read", lambda *a: ("elf", dict(f=(0x10000000, words)))):
                (Path(d) / "before.json").write_text(json.dumps(dict(elf="elf")))
                source, result = Path(d) / "a.lean", dict(commands={}, sources={})
                source.write_text(text)
                matrix.run_case(Path(d) / "x.elf", source, 1, Path(d), "NS", Path(d) / "g", result)
                self.assertEqual(result["status"], "gap")
                self.assertIn(want[name], result["reason"])
                self.assertFalse(result["commands"])

    def test_pass_and_the_second_reader(self):
        result, sent = self.answer()
        self.assertEqual(result["status"], "pass", result.get("reason"))
        self.assertEqual([k for k, _ in sent], ["lake", "lean", "Gen.Types", "Author", "model", "Gen.Proof", "acceptance"])
        for key in ("model", "acceptance"):  # The code comes from `elfwords`, not from the generator.
            self.assertEqual(json.loads(dict(sent)[key][-1])["code"], [0x10000000, [7, 8]])

    def test_an_unexpected_answer_is_no_pass(self):
        for change in (dict(certified="other"), dict(model="other"), dict(kept=19), dict(changes={}), dict(changes=dict(r=True, d=True)), dict(limits=[]), dict(interrupted=[])):
            result, _ = self.answer(**change)
            self.assertEqual(result["status"], "invalid", change)


class ClaimModules(unittest.TestCase):
    def sent(self, commands, args):
        with tempfile.TemporaryDirectory() as d, mock.patch.object(matrix.subprocess, "run") as run:
            run.return_value.returncode = 0
            matrix.record_command(Path(d), "acceptance", args, dict(commands=commands))
            return [call.args[0] for call in run.call_args_list]

    def test_they_are_built_before_acceptance(self):
        """This form does not import them, and `lake env` would take what is there: an outdated module, or none."""
        lake = ["lake", "--packages=mirrors.json"]
        ask = [*lake, "env", "lean", "--run", "accept"]
        build = [*lake, "build", "CertiFFI.Card"]
        for claim in (matrix.CLAIM, matrix.INTERRUPTED_CLAIM, matrix.ARRAY_CALLS):
            self.assertTrue(claim.startswith("CertiFFI.Card."))
        self.assertEqual(self.sent({}, ask), [build, ask])
        self.assertEqual(self.sent({"Claim": {}}, ask), [ask])


class OwnFile(unittest.TestCase):
    """D4365: functions that write a struct have an acceptance file of their own, so that no other form runs a line changed for them."""

    def test_only_this_form_uses_it(self):
        here = Path(write_run.__file__).parent
        users = {f.name for f in here.parent.parent.rglob("*.py") if "accept_write.lean" in f.read_text() and not f.name.startswith("test_")}
        self.assertEqual(users, {"write_run.py"})
        self.assertEqual(write_run.ACCEPT, here / "accept_write.lean")
        self.assertNotIn("m.ACCEPT", (here / "write_run.py").read_text())
        self.assertEqual(matrix.ACCEPT, here / "accept.lean")

    def test_the_other_file_does_not_know_this_form(self):
        here = Path(write_run.__file__).parent
        for command in ('"accept-write"', '"read-write"'):
            self.assertNotIn(command, (here / "accept.lean").read_text())
            self.assertIn(command, (here / "accept_write.lean").read_text())


if __name__ == "__main__":
    unittest.main()
