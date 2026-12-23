# SPDX-License-Identifier: Apache-2.0
"""Exercise the same frontend used by certification on the linked fixture."""
from pathlib import Path
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3] / "tools"))
sys.path.insert(0, str(HERE))
from build_linked import build, elf
from walk_gen.safety import certification, linked, typed_spec


class LinkedPaths(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.elf = Path(temp.name) / "fixture.elf"
        build(self.elf)
        self.source = (HERE.parent / "Function" / "Demo.lean").read_text(encoding="utf-8")

    def render(self, source):
        return certification.generate(self.elf, source, "CertiFFI.Programs.DemoProbe.Function")

    def test_paths(self):
        layout, abi = typed_spec.interfaces(self.source)
        functions = linked.load_image(self.elf, abi)
        self.assertEqual(tuple(functions), ("bump", "total"))
        modules = self.render(self.source)
        original = modules['Paths']
        self.assertEqual(modules['Image'].count('theorem prove '), 2)
        for symbol, fn in functions.items():
            program = certification.plan(fn, abi[symbol])
            self.assertIn("namespace " + layout + "." + symbol, original)
            self.assertEqual(original.count(certification.path_source(fn, program)), 1)
        self.assertEqual(original.count("theorem body "), 5)
        self.assertNotIn("namespace Demo.bump2", original)

    def test_second_instances(self):
        source = self.source.replace("bump", "bump2").replace("x + 1", "x + 9")
        modules = self.render(source.replace("total", "total2"))
        self.assertIn("namespace Demo.bump2", modules["Paths"])
        self.assertIn("namespace CertiFFI.Programs.DemoProbe.Function.Demo.total2", modules["Image"])
        self.assertEqual(modules["Paths"].count("theorem body "), 5)

    def test_linked_witness_addresses(self):
        ns = "CertiFFI.Programs.DemoProbe.Function"
        for entry in (0x80000000, 0x80000ffc, 0x80001fec):
            with self.subTest(entry=entry):
                self.elf.write_bytes(elf(entry))
                sources = certification.generate(self.elf, self.source, ns,
                                                 author_module=ns + ".Demo", author_namespace=ns)
                for name, count in (("bump", 1), ("total", 2)):
                    cert = f"concrete_run _root_.{ns}.Demo.{name}.certified"
                    self.assertEqual(sources["Witnesses"].count(cert), count)
                self.assertIn(f"⟨{entry:#x}, {entry+16:#x}⟩", sources["Paths"])
                self.assertIn(f"mapping {entry}#64", sources["Witnesses"])
                self.assertIn(f"mapping {entry+16}#64", sources["Witnesses"])
                self.assertIn("Platform.Linked.mapping sites 256", sources["Witnesses"])
        self.elf.write_bytes(elf(2**48 - 24))
        with self.assertRaisesRegex(ValueError, "total.*48-bit"):
            certification.generate(self.elf, self.source, ns, author_module=ns + ".Demo", author_namespace=ns)

    def test_value_independence(self):
        self.assertEqual(self.render(self.source), self.render(self.source.replace("x + 1", "x + 2")))

    def test_mismatches(self):
        with self.assertRaisesRegex(ValueError, "unresolved symbols"):
            self.render(self.source.replace("Demo.bump", "Demo.unknown"))
        for old, new in (("x : U @ x0", "x : U @ x2"), ("length x1", "length x6")):
            with self.subTest(header=new), self.assertRaisesRegex(ValueError, "unbound|count"):
                self.render(self.source.replace(old, new))


if __name__ == "__main__":
    unittest.main()
