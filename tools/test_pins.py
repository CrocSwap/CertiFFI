# SPDX-License-Identifier: Apache-2.0
"""tools/pins.py: only sealed versions are taken, everything doubtful is refused, and `try` can't lead to a land.
tools/pins_history.py repeats a real change of versions. It needs the history of this repository, so it is run by hand."""
import contextlib
import hashlib
import importlib.machinery
import importlib.util
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
import warnings

HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE / "tools"))
import pins

A, B, C = "a" * 40, "b" * 40, "c" * 40


def git(folder, *args):
    who = ["-c", "user.name=t", "-c", "user.email=t@t", "-c", "commit.gpgsign=false", "-c", "init.defaultBranch=work"]
    return subprocess.run(["git", "-C", str(folder), *who, *args], check=True, capture_output=True, text=True).stdout.strip()


def package(name, rev):
    return {"url": f"https://example.org/{name}.git", "type": "git", "rev": rev, "name": name, "inputRev": rev, "inherited": False}


def write(root, files):
    for name, text in files.items():
        path = root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)


class Case(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.tmp = Path(folder.name).resolve()

    def repo(self, name, rev):
        """A small repository that uses IsaWitness `rev`, with a registry in which only A and B are sealed."""
        root = self.tmp / name
        write(root, {".gitignore": ".lake/\n", "lean-toolchain": "t\n", "tools/gates.py": f'ISAWITNESS_PIN = "{rev}"\n',
                     "lakefile.toml": f'name = "{name}"\n\n[[require]]\nname = "IsaWitness"\ngit = "https://example.org/IsaWitness.git"\nrev = "{rev}"\n',
                     "lake-manifest.json": json.dumps({"version": "1.3.0", "packages": [package("IsaWitness", rev)]}, indent=1) + "\n"})
        git(self.tmp, "init", "-q", name)
        git(root, "add", "-A")
        git(root, "commit", "-qm", "x")
        self.reg = self.tmp / "registry.tsv"
        self.reg.write_text("name\trev\tstore\ttraces\tall\tseal\n" + "".join(f"IsaWitness\t{r}\t{self.tmp}\tx\tx\t{t}\n" for r, t in ((B, 2.5), (A, 1.5))))
        (root / ".git/phasec-pkgreg.sha256").write_text(f"{hashlib.sha256(self.reg.read_bytes()).hexdigest()} {self.reg}\n")
        return root

    def refused(self, words, call, *args, **kw):
        with self.assertRaisesRegex(pins.Stop, words):
            call(*args, **kw)


class Take(Case):
    def test_oswitness(self):
        root = self.repo("OSWitness", A)
        before = {n: (root / n).read_text() for n in ("lakefile.toml", "lake-manifest.json", "tools/gates.py")}
        changes = pins.take(root, None)   # the one sealed last
        self.assertEqual({n: new.decode() for n, (_, new) in changes.items()}, {n: t.replace(A, B) for n, t in before.items()})
        git(root, "commit", "-qam", "y")
        self.assertEqual(pins.take(root, None), {})
        self.assertEqual(set(pins.take(root, None, isaw="aaaa")), set(before))

    def test_refused_and_nothing_changed(self):
        root = self.repo("OSWitness", A)
        self.refused("not in the registry", pins.take, root, None, isaw=C)
        self.refused("only --isaw", pins.take, root, "v0.9")
        text = (root / "lakefile.toml").read_text()
        write(root, {"tools/gates.py": f'ISAWITNESS_PIN = "{C}"\n'})
        self.refused("not committed", pins.take, root, None)
        git(root, "commit", "-qam", "y")
        self.refused("ISAWITNESS_PIN", pins.take, root, None)
        self.reg.write_text(self.reg.read_text().replace(A, C))
        self.refused("differs from its pin", pins.take, root, None)
        self.assertEqual(((root / "lakefile.toml").read_text(), git(root, "status", "--porcelain")), (text, ""))

    def test_a_number_that_fits_two(self):
        rows = [("IsaWitness", "ab" + A[2:], self.tmp), ("IsaWitness", "ac" + A[2:], self.tmp)]
        self.refused("can be 2", pins.sealed, rows, "IsaWitness", "a")


class Try(Case):
    def setUp(self):
        super().setUp()
        self.root = self.repo("CertiFFI", A)
        self.isaw = self.repo("IsaWitness", C)

    def quiet(self, call, *args):
        with contextlib.redirect_stdout(io.StringIO()) as out:
            call(*args)
        return out.getvalue()

    def test_try_and_back(self):
        self.refused("is not built", pins.trial, self.root, self.isaw)
        (self.isaw / ".lake/build/lib/lean").mkdir(parents=True)
        self.refused("no checkout of OSWitness", pins.trial, self.root, self.isaw, self.isaw)
        tree = git(self.root, "write-tree")
        self.assertIn("NOT SEALED", self.quiet(pins.trial, self.root, self.isaw))
        found = {p["name"]: (p["type"], p["dir"]) for p in json.loads((self.root / pins.OVERRIDE).read_text())["packages"]}
        self.assertEqual(found, {"IsaWitness": ("path", f"{self.isaw}"), "IsaWitnessModel": ("path", f"{self.isaw}/model"),
                                 "IsaWitnessRuntime": ("path", f"{self.isaw}/model/runtime")})
        git(self.root, "add", "-A")
        self.assertEqual((git(self.root, "status", "--porcelain"), git(self.root, "write-tree")), ("", tree))
        self.quiet(pins.back, self.root)
        self.assertFalse((self.root / pins.OVERRIDE).exists())
        self.assertIn("Nothing to do", self.quiet(pins.back, self.root))

    def test_only_in_a_work_copy(self):
        (self.isaw / ".lake/build/lib/lean").mkdir(parents=True)
        write(self.root, {".lake/phasec-prep-owned": ""})
        self.refused("no work copy", pins.trial, self.root, self.isaw)
        (self.root / ".lake/phasec-prep-owned").unlink()
        git(self.root, "checkout", "-qb", "master")
        self.refused("no work copy", pins.trial, self.root, self.isaw)

    def test_the_land_refuses_it(self):
        """Twice: the hook refuses the checkout with the other version, and landcheck a commit that names a version nobody has sealed."""
        (self.isaw / ".lake/build/lib/lean").mkdir(parents=True)
        self.quiet(pins.trial, self.root, self.isaw)
        hook = (HERE / "tools/reference-transaction.sh").read_text()
        body = hook[hook.index("\npkg_links() {"):]
        script = body[:body.index("\n}\n") + 3] + 'pkg_links "$1" "$1/.git"\n'
        said = lambda: subprocess.run(["bash", "-c", script, "hook", str(self.root)], capture_output=True, text=True).stdout
        self.assertIn("package-overrides.json exists: it replaces packages of the manifest", said())
        self.quiet(pins.back, self.root)
        self.assertNotIn("package-overrides.json", said())

        warnings.simplefilter("ignore", ResourceWarning)   # landcheck leaves closing its files to Python
        loader = importlib.machinery.SourceFileLoader("landcheck", str(HERE / "tools/landcheck"))
        landcheck = importlib.util.module_from_spec(importlib.util.spec_from_loader("landcheck", loader))
        loader.exec_module(landcheck)
        for rev, wanted in ((C, [f"package IsaWitness@{C[:12]} has no registered sealed store"]), (A, [])):
            copy = self.tmp / f"land-{rev[0]}"
            write(copy, {"lake-manifest.json": json.dumps({"packages": [package("IsaWitness", rev)]})})
            self.assertEqual(landcheck.link_packages(str(copy), str(self.root)), wanted)


if __name__ == "__main__":
    unittest.main()
