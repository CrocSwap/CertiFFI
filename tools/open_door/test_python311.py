# SPDX-License-Identifier: Apache-2.0
"""The README promises Python 3.11. Python 3.12 reads f-strings that 3.11 refuses; so look for them here, whatever Python runs the tests."""
import ast
import io
import pathlib
import sys
import token
import tokenize
import unittest

HERE = pathlib.Path(__file__).parent


def quote(string):
    """The quotes around a string: one character or three."""
    string = string.lstrip("rRfFbBuU")
    return string[:3] if string[:3] in ('"' * 3, "'" * 3) else string[0]


def newer(text):
    """[(line, what)]: what stands in the braces of an f-string and needs Python 3.12."""
    if sys.version_info < (3, 12):
        try:
            ast.parse(text)
        except SyntaxError as e:
            return [(e.lineno, e.msg)]
        return []
    out, around = [], []                    # `around`: the quotes of the f-strings that are open here
    for t in tokenize.generate_tokens(io.StringIO(text).readline):
        kind = token.tok_name[t.type]
        if kind == "FSTRING_END":
            around.pop()
            continue
        if around:
            if kind in ("FSTRING_START", "STRING") and any(quote(t.string) == q or len(q) == 1 and quote(t.string)[0] == q for q in around):
                out.append((t.start[0], "the same quotes"))
            if "\\" in t.string and (kind == "STRING" or kind == "FSTRING_MIDDLE" and len(around) > 1):
                out.append((t.start[0], "a backslash"))
            if kind == "COMMENT":
                out.append((t.start[0], "a comment"))
            if kind == "NL" and any(len(q) == 1 for q in around):
                out.append((t.start[0], "a line break"))
        if kind == "FSTRING_START":
            around.append(quote(t.string))
    return out


class Python311(unittest.TestCase):
    def test_the_tools(self):
        files = [f for f in sorted(HERE.glob("*.py")) if not f.name.startswith("test_")]
        self.assertGreater(len(files), 20)
        for f in files:
            with self.subTest(f.name):
                self.assertEqual(newer(f.read_text(encoding="utf-8")), [])

    def test_what_is_found(self):
        for text in ('f"{f"{a}"}"', 'f"{b["c"]}"', "f'{f\"{a}\\n\"}'", 'f"{d(\'\\n\')}"', 'f"""{a  # why\n}"""', 'f"{a\n}"'):
            with self.subTest(text):
                self.assertTrue(newer("x = " + text + "\n"))

    def test_what_is_allowed(self):
        for text in ('f"{f\'{a}\'}\\n"', 'f"{b[\'c\']}"', 'f"""{f"{a}"}\n{b["c"]}"""', 'f"{{\\n}}"', '"\\n" + f"{a}"', 'f"{a:>{b}}"'):
            with self.subTest(text):
                self.assertEqual(newer("x = " + text + "\n"), [])


if __name__ == "__main__":
    unittest.main()
