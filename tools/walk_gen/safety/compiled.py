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

from ..encodings import require

CHANGED = "the compiled acceptance changed during the run"


class Compiled:
    def __init__(self, text, folder, lake):
        """Start to compile a copy of the file `text` in the new folder `folder`."""
        self.text, self.folder, self.lake = text, folder.resolve(), lake
        self.name, self.files, self.keep = "Acceptance" + secrets.token_hex(16), None, False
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

    def finish(self):
        """Wait for the compiler. Call this before any code of the author runs. Returns the hashes for the report."""
        rc, self.keep = self.process.wait(), True
        require(rc == 0, "the acceptance did not compile: " + (self.folder / "build.log").read_text(errors="replace")[:600])
        files = self.hashes()
        require(set(files) == {"Run.lean", "build.log", f"{self.name}.lean", f"{self.name}.olean"}, CHANGED)
        require(files[f"{self.name}.lean"] == sha256(self.text.read_bytes()).hexdigest() and
                self.main.read_text() == f"import {self.name}\n", CHANGED)
        self.files, self.keep = files, False
        return files

    def question(self, *args):
        """The command for one question, and the environment in which Lean finds the module."""
        self.keep = True
        require(self.files is not None and self.hashes() == self.files, CHANGED)
        self.keep = False
        path = ":".join(filter(None, (str(self.folder), os.environ.get("LEAN_PATH"))))
        return [*self.lake, "env", "lean", "-j1", "--run", str(self.main), *args], dict(env=dict(os.environ, LEAN_PATH=path))

    def end(self):
        """Stop a compiler that still runs, and remove the folder. It stays if one of the checks above failed."""
        if self.process.poll() is None:
            os.killpg(self.process.pid, signal.SIGKILL)
            self.process.wait()
        if not self.keep:
            shutil.rmtree(self.folder)
