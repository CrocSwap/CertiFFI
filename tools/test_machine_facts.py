#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
import sys
import tempfile
import unittest
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import machine_facts as m


class MachineFacts(unittest.TestCase):
    def cpus(self, midrs):
        d = Path(self.enterContext(tempfile.TemporaryDirectory()))
        for i, x in enumerate(midrs):
            p = d / f"cpu{i}/regs/identification"; p.mkdir(parents=True); (p / "midr_el1").write_text(f"0x{x:016x}\n")
        return d

    def reads_the_machine(self, midrs, machine="aarch64"):
        return not m.other_computer(self.cpus(midrs), machine)

    def test_our_machine_is_read_whatever_is_wrong_with_it(self):
        pinned = m.PROFILE["midrs"]; other = 0x410fd4f1
        self.assertTrue(self.reads_the_machine(pinned))
        self.assertTrue(self.reads_the_machine(pinned[1:]), "one core less")
        self.assertTrue(self.reads_the_machine([other] + pinned[1:]), "one core changed")
        self.assertTrue(self.reads_the_machine(pinned + [other]), "one core more")
        self.assertTrue(self.reads_the_machine([other] * 19 + pinned[:1]), "one core of ours left")
        self.assertTrue(self.reads_the_machine([]), "no core can be read")

    def test_one_file_missing_or_unreadable(self):
        d = self.cpus(m.PROFILE["midrs"]); name = "regs/identification/midr_el1"
        (d / "cpu7" / name).unlink(); self.assertFalse(m.other_computer(d, "aarch64"))
        d = self.cpus([0x410fd4f1] * 4)
        (d / "cpu0" / name).write_text("?"); self.assertFalse(m.other_computer(d, "aarch64"))
        (d / "cpu0" / name).unlink(); (d / "cpu0" / name).mkdir(); self.assertFalse(m.other_computer(d, "aarch64"))

    def test_other_computers(self):
        self.assertFalse(self.reads_the_machine([0x410fd4f1] * 4))
        self.assertFalse(self.reads_the_machine([], "x86_64"))

    def test_no_land_check_takes_the_records(self):
        for name in ("reference-transaction.sh", "landcheck"):
            text = (Path(__file__).resolve().parent / name).read_text()
            self.assertIn("prebuild.py", text)
            for word in ("recorded-machine-facts", "machine_facts", "--kernel-text", "--recorded"):
                self.assertNotIn(word, text, name)

    def test_a_changed_byte_is_refused(self):
        with self.assertRaises(SystemExit):
            m.checked(bytes(8192))

    def test_a_missing_file_names_the_command(self):
        with self.assertRaisesRegex(SystemExit, "fetch-inputs.py"):
            m.main("/nonexistent", "/nonexistent/vdso.bin")


if __name__ == "__main__":
    unittest.main()
