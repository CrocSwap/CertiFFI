# SPDX-License-Identifier: Apache-2.0
"""How many ways `paths` writes: at most 64 from one cut and 400 in the whole function."""
from types import SimpleNamespace
import unittest

from .paths import segments


def row(*targets):
    return SimpleNamespace(tag='cbz' if targets else 'ret',flow='branch',targets=targets)


def fan(n,start=0):
    # A chain of binary branches with a common return, n ways exactly.
    return [row()]*start+[row(i+1,start+n) for i in range(start,start+n-1)]+[row(),row()]


class Limits(unittest.TestCase):
    def test_one_cut(self):
        self.assertEqual(len(segments(fan(64),[0])),64)
        with self.assertRaisesRegex(SystemExit,'64 ways from cut 3'):
            segments(fan(65,3),[3])

    def test_many_cuts(self):
        for size in (200,400):
            rows = [row(i+1) for i in range(size-1)]+[row()]
            self.assertEqual(len(segments(rows,range(size))),size)
        with self.assertRaisesRegex(SystemExit,'400 ways in the function'):
            segments([row()]*401,range(401))

    def test_calls_and_omitted_ways(self):
        self.assertEqual(len(segments([row(1),row()],(0,1),calls={1})),1)
        left=[]
        self.assertEqual(len(segments(fan(64),[0],never={64},left=left)),1)
        self.assertEqual(len(left),63)
        with self.assertRaisesRegex(SystemExit,'64 ways from cut 0'):
            segments(fan(65),[0],never={65})
        with self.assertRaisesRegex(SystemExit,'400 ways in the function'):
            segments([row()]*401,range(401),never=set(range(401)))

    def test_early(self):
        # 2^100 possible paths. DFS must stop with 65 pending, before a return.
        class Guarded(list):
            def __getitem__(self,i):
                if i>=128: raise AssertionError('expanded past the 64th fork')
                return super().__getitem__(i)
        rows=Guarded()
        for i in range(0,200,2):
            rows.extend([row(i+1,i+2),row(i+2)])
        rows.append(row())
        with self.assertRaisesRegex(SystemExit,'64 ways from cut 0'):
            segments(rows,[0])


if __name__ == "__main__":
    unittest.main()
