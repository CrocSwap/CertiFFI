# SPDX-License-Identifier: Apache-2.0
"""The acceptance program, compiled once for each run.

Lean needs about 20 seconds to read accept.lean, and a run asks the program up to four times. So each run compiles a copy
of it in its own output folder, while the first question still runs from the text. The later questions load the result.

What a pass needs from this file: the later questions must be answered by the text of accept.lean and by nothing else.
- No compiled form is kept for another run, and none is searched for: the module gets a new random name in each run.
- `finish` runs before any code of the author. It checks that the compiled copy has the text of accept.lean, and takes the
  hashes of all files in the folder. Each later question compares them again first.
As before, a program with the same rights that runs beside the tool can change files between the check and the use.
"""
import os
from hashlib import sha256
import secrets
import shutil
import signal
import subprocess
import time

STAGE = "the tool's own checker"
CHANGED = ("Files of the tool's own checker changed during the run, so there is no verdict. This does not say that your model or "
           "your file is wrong. Nothing else may write into the output folder while the tool runs. Run it again with a new "
           "output folder.")
BROKEN = ("The tool's own checker did not compile, so there is no verdict. This is not a fault of your file. Look in "
          "acceptance/build.log in the output folder: perhaps the computer ran out of memory or disk space. If not, report "
          "that file to the tool owner.")


class CheckerError(RuntimeError):
    """The checker itself failed. Not a ValueError: that is a refusal of the author's file."""


def require(ok, why):
    if not ok:
        raise CheckerError(why)


class Compiled:
    def __init__(self, text, folder, lake):
        """Start to compile a copy of the file `text` in the new folder `folder`."""
        self.text, self.folder, self.lake = text, folder.resolve(), lake
        self.name, self.files, self.keep = "Acceptance" + secrets.token_hex(16), None, False
        self.start = time.monotonic()
        self.folder.mkdir()
        copy, self.main = self.folder / f"{self.name}.lean", self.folder / "Run.lean"
        copy.write_bytes(text.read_bytes())
        self.main.write_text(f"import {self.name}\n")
        with (self.folder / "build.log").open("xb") as log:
            # A session of its own, so that `end` also reaches the Lean that Lake starts.
            self.process = subprocess.Popen([*lake, "env", "lean", "-j1", f"--root={self.folder}", "-o",
                                             str(copy.with_suffix(".olean")), str(copy)],
                                            stdout=log, stderr=subprocess.STDOUT, start_new_session=True)

    def hashes(self):
        found = {}
        for file in sorted(self.folder.iterdir()):
            require(file.is_file() and not file.is_symlink(), CHANGED)
            found[file.name] = sha256(file.read_bytes()).hexdigest()
        return found

    def finish(self, report):
        """Wait for the compiler. Call this before any code of the author runs. The hashes go into the report."""
        rc, self.keep = self.process.wait(), True
        if rc in (137, -9):  # Killed. `lake env` turns the signal of its child into 128 + 9.
            report["stopped_after"] = round(time.monotonic() - self.start)
        require(rc == 0, BROKEN)
        files = self.hashes()
        require(set(files) == {"Run.lean", "build.log", f"{self.name}.lean", f"{self.name}.olean"}, CHANGED)
        require(files[f"{self.name}.lean"] == sha256(self.text.read_bytes()).hexdigest() and
                self.main.read_text() == f"import {self.name}\n", CHANGED)
        self.files, self.keep = files, False
        report["acceptance_files"] = files

    def question(self, *args):
        """The command for one question. `lake env` puts its own folders in front of a given search path. So this folder goes in
        front after that: Lean takes the first file with the name of the module, and that must be the one checked here."""
        self.keep = True
        require(self.files is not None and self.hashes() == self.files, CHANGED)
        self.keep = False
        return [*self.lake, "env", "sh", "-c", 'LEAN_PATH="$0${LEAN_PATH:+:$LEAN_PATH}" exec lean -j1 --run "$@"',
                str(self.folder), str(self.main), *args]

    def end(self):
        """Stop a compiler that still runs, and remove the folder. It stays if one of the checks above failed."""
        if self.process.poll() is None:
            os.killpg(self.process.pid, signal.SIGKILL)
            self.process.wait()
        if not self.keep:
            # A process below Lake can still write for a moment. A folder that stays must not change the result of the run.
            shutil.rmtree(self.folder, ignore_errors=True)
