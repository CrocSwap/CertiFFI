# SPDX-License-Identifier: Apache-2.0
"""Run on AArch64 Linux with gcc and binutils, from the repository root."""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


SOURCE = """
static int limit = 3;
static const unsigned char weight[8] = {1,2,4,8,3,6,12,24};
__attribute__((noinline)) static int helper(int x) { __asm__ volatile("" : "+r"(x)); return x + 1; }
int count(int i) { limit += 1; return helper(weight[i & 7]) + limit; }
int twice(int i) { return helper(i) + i; }
int bump(void) { return ++limit; }
"""


class AddressTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory(dir=Path.cwd())
        cls.addClassCleanup(tmp.cleanup)
        cls.folder = p = Path(tmp.name)
        cls.plain = p / "plain.so"
        cls.stripped = p / "stripped.so"
        (p / "t.c").write_text(SOURCE)
        subprocess.run(["gcc", "-O2", "-fPIC", "-shared", "-Wl,-z,relro,-z,now", "-o", cls.plain, p / "t.c"], check=True)
        subprocess.run(["strip", "-o", cls.stripped, cls.plain], check=True)
        symbols = subprocess.check_output(["nm", "-P", cls.plain], text=True)
        addresses = {row[0]: int(row[2], 16) for line in symbols.splitlines() if len(row := line.split()) >= 3}
        cls.target, cls.limit, cls.weight = (addresses[n] for n in ("helper", "limit", "weight"))
        cls.entry = f"mine at {cls.target:#x}"
        cls.place = f"mine={cls.limit:#x}:4"

    def commands(self, name, *args, elf=None, refusal=None):
        for command in ("listing", "paths"):
            with self.subTest(command=command, args=args):
                proc = subprocess.run([sys.executable, "-B", "-m", "tools.open_door." + command,
                                       "--elf", elf or self.stripped, "--function", name, "--out", self.folder, *args],
                                      text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                self.assertNotIn("Traceback", proc.stdout)
                if refusal:
                    self.assertNotEqual(proc.returncode, 0, proc.stdout)
                    self.assertIn(refusal, proc.stdout)
                else:
                    self.assertEqual(proc.returncode, 0, proc.stdout)
                    if command == "paths" and "--assumed" in args:
                        self.assertIn(args[args.index("--assumed") + 1], proc.stdout)

    def test_stripped(self):
        self.commands("twice", "--assumed", self.entry)
        self.commands("bump", "--variable", self.place)
        self.commands("count", "--assumed", self.entry, "--variable", f"limit={self.limit:#x}:4",
                      "--constant", f"weight={self.weight:#x}:8")
        self.commands("twice", refusal=f"--assumed 'NAME at {self.target:#x}'")
        self.commands("bump", refusal=f"--variable NAME={self.limit:#x}:BYTES")

    def test_call(self):
        self.commands("twice", "--assumed", f"mine at {self.target+4:#x}", refusal=hex(self.target))
        self.commands("twice", "--assumed", f"mine at {self.target+2:#x}", refusal="multiple of 4")
        self.commands("twice", "--assumed", f"mine at {self.weight:#x}", refusal="code section")
        self.commands("twice", "--assumed", self.entry, "--assumed", f"other at {self.target:#x}", refusal="only once")
        self.commands("bump", "--variable", self.place, "--assumed", self.entry, refusal="no call")
        self.commands("twice", "--assumed", self.entry, elf=self.plain, refusal="helper")
        dis = subprocess.check_output(["objdump", "-d", self.stripped], text=True)
        stub = next(int(line.split()[0], 16) for line in dis.splitlines() if "@plt>:" in line)
        self.commands("twice", "--assumed", f"mine at {stub:#x}", refusal="stub")

    def test_alias(self):
        for symbol, why in [("free", "takes back a block"), ("strdup", "hands out or takes back blocks")]:
            renamed = self.folder / f"{symbol}.so"
            subprocess.run(["objcopy", "--redefine-sym", f"helper={symbol}", self.plain, renamed], check=True)
            self.commands("twice", "--assumed", self.entry, elf=renamed, refusal=why)

    def test_dotted(self):
        one = self.folder / "one.so"
        two = self.folder / "two.so"
        clash = self.folder / "clash.so"
        subprocess.run(["objcopy", "--redefine-sym", "helper=part.0", self.plain, one], check=True)
        subprocess.run(["objcopy", "--redefine-sym", "bump=part.0", one, two], check=True)
        subprocess.run(["objcopy", "--redefine-sym", "bump=part_0", one, clash], check=True)
        spec = 'part_0 from "part.0"'
        self.commands("twice", "--assumed", spec, elf=one)
        for label in ("strtod", "__vsnprintf_chk"):
            self.commands("twice", "--assumed", f'{label} from "part.0"', elf=one, refusal="reviewed")
            self.commands("twice", "--assumed", f"{label} at {self.target:#x}", refusal="reviewed")
        self.commands("twice", "--assumed", spec, elf=two, refusal='2 functions "part.0"')
        self.commands("twice", "--assumed", f'{spec} at {self.target:#x}', elf=two)
        self.commands("twice", "--assumed", 'p from "absent.0"', elf=one, refusal='no function "absent.0"')
        self.commands("twice", "--assumed", spec, "--assumed", 'part_0 from "part_0"', elf=clash, refusal="something else named part_0")

    def test_place(self):
        self.commands("bump", "--variable", self.place, elf=self.plain, refusal="symbol limit")
        self.commands("bump", "--variable", f"mine={self.limit+1:#x}:1", elf=self.plain, refusal="symbol limit")
        self.commands("bump", "--variable", f"mine={self.limit:#x}:0", refusal="positive")
        self.commands("bump", "--variable", f"mine={self.limit:#x}:65536", refusal="one .data")
        self.commands("bump", "--variable", self.place, "--variable", f"also={self.limit+2:#x}:2", refusal="overlap")
        self.commands("bump", "--variable", self.place, "--constant", f"also={self.limit:#x}:4", refusal="writ")
        self.commands("bump", "--variable", f"mine={self.weight:#x}:4", refusal="one .data")
        self.commands("bump", "--variable", f"mine={self.limit-4:#x}:4", refusal="loader")
        segments = subprocess.check_output(["readelf", "-lW", self.plain], text=True)
        relro = next(int(line.split()[2],16) for line in segments.splitlines() if line.strip().startswith("GNU_RELRO"))
        self.commands("bump", "--variable", f"mine={relro:#x}:4", refusal="one .data")


if __name__ == "__main__":
    unittest.main()
