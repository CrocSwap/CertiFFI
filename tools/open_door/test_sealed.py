# SPDX-License-Identifier: Apache-2.0
"""Tests of sealed.py without Lean: Python stands in its place and tries to get out. tricks_sealed.py does the same with Lean and a proof file.
Every attempt runs twice, in the seal and without it. So a test can't pass only because the attempt never works."""
import errno
import os
from pathlib import Path
import platform
import socket
import struct
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

from tools.open_door import check, sealed

PYTHON = os.path.realpath(sys.executable)
HEAD = """import ctypes, fcntl, os, socket, sys
place, port, arm = sys.argv[1], int(sys.argv[2]), os.uname().machine == "aarch64"
lib = ctypes.CDLL(None, use_errno=True)
def call(on_arm, on_x86, *args):
    if lib.syscall(on_arm if arm else on_x86, *args) < 0:
        raise OSError(ctypes.get_errno(), os.strerror(ctypes.get_errno()))
def child():
    if os.fork() == 0:
        os._exit(0)
    os.wait()
"""
# What must fail in the seal. `place` is a folder outside with the file `note`. Harmless, also without the seal.
ATTEMPTS = {
    "read a file outside": "open(place + '/note').read()",
    "read a file by a link in the new folder": "open(place + '/link').read()",
    "write a file outside": "open(place + '/note', 'a').write('x')",
    "make a file outside": "open(place + '/new', 'x')",
    "cut a file off": "os.truncate(place + '/note', 1)",
    "list a folder outside": "os.listdir(place)",
    "delete a file outside": "os.unlink(place + '/second')",
    "rename a file outside": "os.rename(place + '/note', place + '/other')",
    "change the rights of a file": "os.chmod(place + '/note', 0o600)",
    "change the date of a file": "os.utime(place + '/note', (0, 0))",
    "change what the library folder holds": "open(place + '/lib/new', 'x')",
    "read about another program": "open(f'/proc/{os.getppid()}/environ', 'rb').read()",
    "open a connection": "socket.create_connection(('127.0.0.1', port)).close()",
    "send to the network": "socket.socket(socket.AF_INET, socket.SOCK_DGRAM).sendto(b'x', ('127.0.0.1', port))",
    "speak to a program of this computer": "socket.socket(socket.AF_UNIX)",
    "start a process": "child()",
    "become another program": "os.execv('/bin/sh', ['sh', '-c', 'exit 0'])",
    "send a signal": "os.kill(os.getppid(), 0)",
    "send a signal by a thread's number": "call(131, 234, os.getppid(), os.getppid(), 0)",
    "let the system send a signal": "fcntl.fcntl(os.pipe()[0], fcntl.F_SETOWN, os.getppid())",
    "ask for shared memory": "call(194, 29, 0, 4096, 0o1600)",
    "make a named pipe": "os.mkfifo(os.environ['TMPDIR'] + '/pipe')",
    "make a link": "os.symlink(place, os.environ['TMPDIR'] + '/new-link')",
}
NEEDED = {
    "read the library": "assert open(place + '/lib/a').read() == 'lib'",
    "write into the new folder": "open(os.environ['TMPDIR'] + '/x', 'w').write('made')",
    "rename in the new folder": "open(os.environ['TMPDIR'] + '/y', 'w').close(); os.rename(os.environ['TMPDIR'] + '/y', os.environ['TMPDIR'] + '/z')",
    "start a thread": "import threading; t = threading.Thread(target=print); t.start(); t.join()",
    "ask for random numbers": "os.urandom(8)",
}


@unittest.skipUnless(sys.platform == "linux", "the seal is made for Linux")
class JudgeTests(unittest.TestCase):
    def test_the_judge_reads_no_compiled_file_of_the_author(self):
        """Reading one can run code of its author, and what stands in it nobody has checked. The judge gets text, and Lean loads only the library."""
        text = check.JUDGE.read_text(encoding="utf-8")
        for word in ("readModuleData", "OLeanLevel", "modToFilePath", "findOLean", "unsafeCast", '"olean'):
            self.assertNotIn(word, text)
        self.assertEqual(text.count("importModules "), 1)


class SealTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.place, self.out = Path(folder.name).resolve() / "place", Path(folder.name).resolve() / "out"
        self.out.mkdir()
        (self.place / "lib").mkdir(parents=True)
        (self.place / "lib/a").write_text("lib")
        self.port = socket.create_server(("127.0.0.1", 0))
        self.addCleanup(self.port.close)

    def lay(self):
        for name in ("note", "second"):
            (self.place / name).write_text("mine")
        for path in (self.place / "new", self.place / "other", self.place / "lib/new", self.out / "pipe", self.out / "new-link", self.place / "link"):
            path.unlink(missing_ok=True)
        (self.place / "link").symlink_to(self.place / "note")

    def run_sealed(self, code, **more):
        self.lay()
        return sealed.run(PYTHON, ["-I", "-S", "-c", HEAD + code, str(self.place), str(self.port.getsockname()[1])], self.place / "lib", self.out,
                          [self.place / "lib", *{p for p in sys.path if p and Path(p).is_dir() and Path(p).is_relative_to(sys.base_prefix)}], [], **more)

    def test_what_must_fail_and_what_must_work(self):
        for name, code in ATTEMPTS.items():
            with self.subTest(attempt=name):
                self.lay()
                free = subprocess.run([PYTHON, "-I", "-S", "-c", HEAD + code, str(self.place), str(self.port.getsockname()[1])], capture_output=True, text=True,
                                      env={"TMPDIR": str(self.out)}, cwd=self.place / "lib")
                self.assertEqual(free.returncode, 0, f"without the seal it must work: {free.stderr}")
                status, said = self.run_sealed(code)
                self.assertNotEqual(status, 0, said)
                self.assertRegex(said, "PermissionError|Operation not permitted|Permission denied")
                self.assertEqual((self.place / "note").read_text(), "mine")
                self.assertTrue((self.place / "second").exists())
        for name, code in NEEDED.items():
            with self.subTest(needed=name):
                status, said = self.run_sealed(code)
                self.assertEqual(status, 0, said)
        self.assertEqual((self.out / "x").read_text(), "made")

    def test_calls_that_are_as_if_unknown(self):
        """The C library takes another way only if clone3 and io_uring_setup say that this Linux does not have them."""
        for number in sealed.SPECIAL[platform.machine()]["unknown"]:
            _, said = self.run_sealed(f"call({number}, {number}, 0, 0)")
            self.assertIn("Function not implemented", said)

    def test_nothing_of_the_user_is_handed_in(self):
        with mock.patch.dict(os.environ, {"MY_KEY": "secret"}), tempfile.TemporaryFile() as mine:
            os.set_inheritable(mine.fileno(), True)
            _, said = self.run_sealed(f"print(sorted(os.environ)); print(sys.stdin.read() == ''); os.fstat({mine.fileno()})")
        self.assertIn("['HOME', 'LANG', 'LEAN_PATH', 'LEAN_SYSROOT', 'PATH', 'TMPDIR']\nTrue\n", said)
        self.assertIn("Bad file descriptor", said)

    def test_limits(self):
        for code, words, more in (("while True: pass", "it took more than 1 seconds", {"seconds": 1}),
                                  ("import time; x = bytearray(b'x' * (400 << 20)); time.sleep(20)", "it took more than 200 MB of memory", {"memory": 200}),
                                  ("import time; f = open(os.environ['TMPDIR'] + '/big', 'wb'); [f.write(b'x' * (1 << 20)) for _ in range(300)]; time.sleep(20)", "it wrote more than 280 MB", {"memory": 280})):
            with self.subTest(words=words):
                status, said = self.run_sealed(code, **more)
                self.assertLess(status, 0)
                self.assertTrue(said.endswith(f"\nLean was stopped: {words}.\n"), said[-300:])
                (self.out / "big").unlink(missing_ok=True)
        # A file with holes takes no room, but a copy of it does. The second one is there only when the process has ended, and well.
        for wait in ("time.sleep(20)", "pass"):
            with self.subTest(wait=wait):
                status, said = self.run_sealed(f"import time; f = open(os.environ['TMPDIR'] + '/big', 'wb'); f.truncate(10 << 40); f.close(); {wait}", memory=280)
                self.assertNotEqual(status, 0)
                self.assertTrue(said.endswith("\nLean was stopped: it wrote more than 280 MB.\n"), said[-300:])
                (self.out / "big").unlink()
        with mock.patch.object(sealed, "MOST_WORDS", 1000):
            self.assertEqual(len(self.run_sealed("print('x' * 100000)")[1]), 1000)

    def test_words_of_lean_can_not_steer_the_screen(self):
        _, said = self.run_sealed(r"print('\x1b[2Ja\rb\x07\u202ec')")
        self.assertEqual(said, "\ufffd[2Ja\ufffdb\ufffd\ufffdc\n")

    def test_an_attempt_that_works_stops_it_before_lean_starts(self):
        """The folder of temporary files is given to it for reading. So the process itself can read the file outside, and says so."""
        with self.assertRaisesRegex(sealed.NotSealed, "this worked, and it must not: read a file outside; list a folder outside$"):
            sealed.run(PYTHON, ["-c", "open('started', 'w')"], self.out, self.out, [tempfile.gettempdir()], [])
        self.assertFalse((self.out / "started").exists())

    def test_without_a_seal_nothing_starts(self):
        with mock.patch.object(sys, "platform", "darwin"), mock.patch("subprocess.Popen") as started:
            with self.assertRaisesRegex(sealed.NotSealed, "no seal for darwin"):
                sealed.run(PYTHON, [], self.out, self.out, [], [])
            with self.assertRaises(SystemExit) as stop:
                check.Lean(PYTHON, []).start(self.out, [], lambda out: [])
        self.assertIn("NOT CHECKED: this computer can't seal Lean", str(stop.exception))
        self.assertIn("add --not-sealed", str(stop.exception))
        started.assert_not_called()

    def test_only_ordinary_files_are_taken(self):
        to = self.place / "to"
        to.mkdir()
        self.lay()
        (self.out / "A.olean").write_text("new")
        (to / "A.olean").symlink_to(self.place / "note")         # An old link at the goal is replaced, not followed.
        sealed.take(self.out, ["A.olean", "A.ir"], to)
        self.assertEqual([(p.name, p.is_symlink(), p.read_text()) for p in to.iterdir()], [("A.olean", False, "new")])
        self.assertEqual((self.place / "note").read_text(), "mine")
        (self.out / "L.olean").symlink_to(self.place / "note")
        os.mkfifo(self.out / "P.olean")
        (self.out / "D.olean").mkdir()
        for name in ("L.olean", "P.olean", "D.olean"):
            with self.subTest(name=name), self.assertRaisesRegex(sealed.NotSealed, f"{name} is no ordinary file"):
                sealed.take(self.out, [name], to)

    def decided(self, machine, number, args=(0, 0), arch=None):
        """What the filter for this kind of processor says about a call: the program for the kernel, run by hand. So the list for x86 is tried on Arm, too."""
        special = sealed.SPECIAL[machine]
        with mock.patch.object(platform, "machine", lambda: machine):
            program = sealed._filter()
        data = struct.pack("=IIQ6Q", number, arch or special["arch"], 0, *args, 0, 0, 0, 0)
        at, value = 0, 0
        while True:
            code, yes, no, k = struct.unpack_from("=HBBI", program, 8 * at)
            at += 1
            if code == 0x20:
                value, = struct.unpack_from("=I", data, k)
            elif code in (0x15, 0x45):
                at += yes if (value == k if code == 0x15 else value & k) else no
            else:
                self.assertEqual(code, 0x06)
                return {0x7FFF0000: "yes", 0x80000000: "end", 5 << 16 | errno.EPERM: "no", 5 << 16 | errno.ENOSYS: "unknown"}[k]

    def test_the_filter_for_both_kinds_of_processors(self):
        for machine, special in sealed.SPECIAL.items():
            allowed = {int(entry.split(":")[1]) for entry in sealed.ALLOWED[machine].split()}
            for number in range(600):
                if number not in special.values():
                    self.assertEqual(self.decided(machine, number), "yes" if number in allowed else "unknown" if number in special["unknown"] else "no", (machine, number))
            # What the C library asks for: memory, folders, files, signals, the thread itself, semaphores, its own storage, and its number written and cleared.
            thread = 1 << 8 | 1 << 9 | 1 << 10 | 1 << 11 | 1 << 16 | 1 << 18 | 1 << 19 | 1 << 20 | 1 << 21
            process, me = 0x1200011, os.getpid()
            for name, args, wanted in (("clone", (thread, 0), "yes"), ("clone", (process, 0), "no"), ("clone", (17, 0), "no"), ("tgkill", (me, 5), "yes"), ("tgkill", (me + 1, 5), "no"),
                                       ("prlimit64", (0, 3), "yes"), ("prlimit64", (me, 3), "no"), ("fcntl", (5, 3), "yes"), ("fcntl", (5, 8), "no"), ("fcntl", (5, 10), "no"), ("fcntl", (5, 1030), "yes")):
                with self.subTest(machine=machine, call=name, args=args):
                    self.assertEqual(self.decided(machine, special[name], args), wanted)
            self.assertEqual(self.decided(machine, 63, arch=0x40000028), "end")          # A call as from a 32-bit program.
        self.assertEqual(self.decided("x86_64", 0x40000000), "no")          # The same numbers with this bit are another way into the kernel.

    def test_the_two_lists_hold_the_same_calls(self):
        """Except for old forms that 64-bit Arm never had. And nothing that makes a connection, a process or a link is among them."""
        arm, x86 = ({entry.split(":")[0] for entry in sealed.ALLOWED[m].split()} for m in ("aarch64", "x86_64"))
        self.assertEqual(arm - x86, set())
        self.assertEqual(x86 - arm, set("open stat lstat access readlink pipe poll epoll_wait epoll_create rename unlink mkdir arch_prctl dup2 time".split()))
        for word in ("socket", "connect", "bind", "fork", "vfork", "clone", "clone3", "kill", "tgkill", "ptrace", "chmod", "fchmod", "fchmodat", "chown", "utimensat", "link", "linkat", "symlink",
                     "symlinkat", "mknod", "mknodat", "mount", "ioctl", "prctl", "seccomp", "bpf", "keyctl", "io_uring_setup", "setxattr", "shmget", "msgget", "pidfd_open", "execveat", "memfd_create"):
            self.assertNotIn(word, x86)
        for machine in sealed.ALLOWED:
            numbers = [int(entry.split(":")[1]) for entry in sealed.ALLOWED[machine].split()]
            self.assertEqual(len(numbers), len(set(numbers)))
            self.assertFalse(set(numbers) & {v for k, v in sealed.SPECIAL[machine].items() if k not in ("arch", "unknown")})


if __name__ == "__main__":
    unittest.main()
