# SPDX-License-Identifier: Apache-2.0
"""Struct witnesses use the places of the header, every byte of each struct, and one state for each choice of 0."""
from dataclasses import dataclass
import re
import unittest

from . import certification, struct_witnesses
from .test_witnesses import symbol


# The forms of struct_spec.py, as far as they are used here.
@dataclass(frozen=True)
class Field:
    name: str
    path: str
    type: str
    offset: int
    size: int
    count: int


@dataclass(frozen=True)
class Struct:
    name: str
    size: int
    align: int
    fields: tuple


@dataclass(frozen=True)
class Pointer:
    name: str
    struct: Struct
    reg: int
    null: bool


@dataclass(frozen=True)
class Number:
    name: str
    reg: int
    bits: int


@dataclass(frozen=True)
class Interface:
    structs: tuple
    numbers: tuple = ()
    model_type: str = "MODEL"


TOKEN = Struct("Token", 24, 8, (Field("kind", "kind", "U8", 0, 1, 1), Field("len", "len", "U32", 4, 4, 1),
                                Field("pos", "pos", "U64", 8, 8, 1), Field("line", "line", "U16", 16, 2, 1)))
BINS = Struct("Bins", 36, 4, (Field("n", "n", "U32", 0, 4, 1), Field("bin", "bin", "U32", 4, 4, 8)))


def block(size, align=8):
    return Struct("Big", size, align, (Field("first", "first", "U8", 0, 1, 1), Field("last", "last", "U8", size - 1, 1, 1)))


def render(structs, numbers=(), pc=4096):
    return struct_witnesses.emit(symbol("f", pc), Interface(tuple(structs), tuple(numbers)), "Example", "Unit",
                                 author_namespace="Author")


def ranges(text):
    """Address and size of each struct as the range proofs have them, and the interval of the struct pages."""
    sizes = [int(n) for n in re.findall(r"abbrev struct\d+ : Claim\.Block := ⟨\d+, (\d+),", text)]
    bases = [int(n) for n in re.findall(r"mapping\.rangeOK (\d+) struct\d+\.size = true", text)]
    (low, high), = re.findall(r"if (\d+) ≤ i ∧ i < (\d+) then BitVec\.ofNat", text)
    return list(zip(bases, sizes, strict=True)), int(low), int(high)


def state(text, name):
    return text[text.index(f"\nnamespace {name}\n"):text.index(f"\nend {name}\n")]


class StructWitnessTests(unittest.TestCase):
    def test_one_struct(self):
        text = render([Pointer("t", TOKEN, 3, False)])
        self.assertIn("namespace Example.Concrete.f\n", text)
        self.assertIn("abbrev struct0 : Claim.Block := ⟨3, 24, 8, [⟨0, 1, 1⟩, ⟨4, 4, 1⟩, ⟨8, 8, 1⟩, ⟨16, 2, 1⟩], false⟩",
                      text)
        self.assertIn("abbrev contents0 := Platform.Linked.structContents page 8192 struct0.parts", text)
        self.assertIn("(List.range 1).map (fun j => 8192 + 4096 * j)) 8192", text)
        self.assertIn("setIfInBounds 3 8192", text)
        self.assertIn("abbrev xs : Claim.Ins blocks := (contents0, ())", text)
        self.assertIn("theorem given : Claim.All start blocks xs := ⟨given0, trivial⟩", text)
        self.assertIn("theorem satisfiable : Claim.ReadsBlocks.Satisfiable code blocks", text)
        self.assertIn("abbrev code : Claim.Code := ⟨4096#64, listing, width⟩", text)
        self.assertIn("start xs loadedHere", text)
        self.assertIn("Done start (model xs.1) dst", text)
        self.assertIn("Result _root_.Author.Unit.f.certified := concrete_run _root_.Author.Unit.f.certified", text)
        self.assertNotIn("nullCase", text)

    def test_two_structs_one_or_null(self):
        text = render([Pointer("t", TOKEN, 1, True), Pointer("b", BINS, 0, False)],
                      [Number("n", 2, 32), Number("m", 5, 64)])
        full, null = state(text, "structCase"), state(text, "nullCase1")
        self.assertNotIn("nullCase2", text)
        self.assertIn("⟨0, 36, 4, [⟨0, 4, 1⟩, ⟨4, 4, 8⟩], false⟩", text)
        self.assertIn("(some contents0, contents1, ())", full)
        self.assertIn("(none, contents1, ())", null)
        self.assertIn("setIfInBounds 1 8192", full)
        self.assertIn("setIfInBounds 1 0", null)
        self.assertIn("theorem given0 : Claim.arg 64 start 1 = 0", null)
        self.assertEqual(text.count("theorem satisfiable"), 1)
        self.assertIn("theorem satisfiable", full)
        for part in (full, null):
            self.assertIn("setIfInBounds 0 8224", part)
            self.assertIn(f"setIfInBounds 2 {2**64 - 2**32 + 128}", part)
            self.assertIn("setIfInBounds 5 129", part)
            self.assertIn("⟨given0, given1, trivial⟩", part)
            self.assertIn("Done start (model xs.1 xs.2.1 128 129) dst", part)

    def test_every_choice_of_null(self):
        structs = [Pointer("a", TOKEN, 0, True), Pointer("b", TOKEN, 1, False),
                   Pointer("c", TOKEN, 2, True), Pointer("d", TOKEN, 3, True)]
        text = render(structs)
        names = struct_witnesses.cases(Interface(tuple(structs)))
        self.assertEqual(names, ("structCase", *(f"nullCase{k}" for k in range(1, 8))))
        zeros = [re.findall(r"theorem given(\d) : Claim\.arg", state(text, name)) for name in names]
        self.assertEqual(zeros, [[], ["0"], ["2"], ["0", "2"], ["3"], ["0", "3"], ["2", "3"], ["0", "2", "3"]])

    def test_alignment(self):
        text = render([Pointer("a", block(3, 1), 0, False), Pointer("b", block(64, 64), 1, False),
                       Pointer("c", TOKEN, 2, False)])
        places, low, _ = ranges(text)
        self.assertEqual([base - low for base, _ in places], [0, 64, 128])
        for base, align in zip((base for base, _ in places), (16, 64, 16), strict=True):
            self.assertEqual(base % align, 0)

    def test_pages_and_range(self):
        for structs, pages in ([TOKEN], 1), ([block(4096)], 1), ([block(4096), TOKEN], 2), ([block(9000), TOKEN], 3):
            text = render([Pointer(f"p{i}", s, i, False) for i, s in enumerate(structs)])
            places, low, high = ranges(text)
            self.assertIn(f"(List.range {pages}).map", text)
            self.assertIn(f"theorem pagesHere : mapping.pagesOK {low} {pages} = true", text)
            self.assertEqual([int(n) for n in re.findall(r"rangeOfPages pagesHere (\d+) struct", text)],
                             [base - low for base, _ in places])
            self.assertEqual(high - low, 4096 * pages)
            end = low
            for base, size in places:
                self.assertGreaterEqual(base, end)
                end = base + size
            self.assertLessEqual(end, high)
            stop = int(re.search(r"stopPC := (0x[0-9a-f]+)#64", text)[1], 16)
            for used in (4096, stop):
                self.assertFalse(low <= used < high)

    def test_bytes_differ(self):
        self.assertIn("BitVec.ofNat 8 (128 + (i + i / 128 * (2 * (i % 8) + 3)) % 128) else",
                      render([Pointer("t", TOKEN, 0, False)]))
        byte = struct_witnesses.byte_at
        for low in range(8192, 8192 + 65536, 128):
            self.assertEqual({byte(i) for i in range(low, low + 128)}, set(range(128, 256)))
        for low in range(8192, 8192 + 65536, 8192):
            for size in 2, 4, 8:
                values = {tuple(byte(at + j) for j in range(size)) for at in range(low, low + 8192, size)}
                self.assertEqual(len(values), 8192 // size)

    def test_fields_differ(self):
        """As numbers, all fields of an example differ, also between two structs, and each has its top bit set."""
        structs = [Pointer("t", TOKEN, 0, False), Pointer("b", BINS, 1, False), Pointer("u", TOKEN, 2, False)]
        places, _, _ = ranges(render(structs))
        values = []
        for (base, _), p in zip(places, structs, strict=True):
            for f in p.struct.fields:
                for i in range(f.count):
                    at = base + f.offset + f.size * i
                    values.append(sum(struct_witnesses.byte_at(at + j) << 8 * j for j in range(f.size)))
                    self.assertGreaterEqual(values[-1], 1 << 8 * f.size - 1)
        self.assertEqual(len(set(values)), len(values))

    def test_limit(self):
        limit = struct_witnesses.LIMIT
        render([Pointer("a", block(limit), 0, False)])
        with self.assertRaisesRegex(ValueError, f"f: the example .* needs {limit + 24} bytes. This version checks at "
                                                f"most {limit} bytes in one example"):
            render([Pointer("a", block(limit), 0, False), Pointer("b", TOKEN, 1, False)])

    def test_split_from_the_certificate(self):
        """The last theorems go behind the author's file, everything else before it."""
        text = render([Pointer("t", TOKEN, 0, True)])
        modules = certification._witness_modules("Example", "Author.File", text, platform="PlatformStruct")
        self.assertIn("import CertiFFI.Card.Entry.CallSafety.PlatformStruct", modules["Cases"])
        self.assertIn("theorem satisfiable", modules["Cases"])
        self.assertNotIn(".certified", modules["Cases"])
        for name in "structCase", "nullCase1":
            self.assertIn(f"theorem _root_.Example.Concrete.f.{name}.witnessed", modules["Witnesses"])


if __name__ == "__main__":
    unittest.main()
