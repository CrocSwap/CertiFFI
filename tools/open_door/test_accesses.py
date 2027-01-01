# SPDX-License-Identifier: Apache-2.0
"""Generation only. Run from the project root with python3 -m unittest."""
from pathlib import Path
import tempfile
import unittest
from tools.open_door import memory, memory_ways
from tools.open_door.test_open_door import program

def emit(source, *words, cuts=()):
    with tempfile.TemporaryDirectory() as folder:
        elf = Path(folder) / 'app'
        elf.write_bytes(program({'f': [*words, 0xd65f03c0]}))
        return memory.Writer('f', memory.read(source), source, 'R').text(
            memory_ways.maker(elf, 'f', list(cuts)))

def pair(size, pre, n):
    return (0xa8c00c02 if size == 8 else 0x28c00c02) | (pre << 24) | ((n & 127) << 15)

def fields(size, count):
    line = ', '.join(f'k{i} : U{size*8} @ {size*i}' for i in range(count))
    return f'struct Row size {count*size} align {size} [{line}]\nmemory (a : roStruct Row @ x0) returns U64 @ x0'

class PairMove(unittest.TestCase):
    def test_orders(self):
        for size in [4,8]:
            for pre in [False,True]:
                for delta in [-1,0,3]:
                    for kind in ['roArray','rwArray','struct']:
                        with self.subTest(size=size,pre=pre,delta=delta,kind=kind):
                            desc = fields(size,8) if kind == 'struct' else f'memory (a : {kind} U{size*8} @ x0 length 8) returns U64 @ x0'
                            text = emit(desc,0x91000000 | ((2*size)<<10),pair(size,pre,delta),0xf9400000 if size==8 else 0xb9400000)
                            self.assertIn('have write1',text)
                            self.assertIn('have base2',text)
                            self.assertIn('span1 perm1',text)
                            self.assertIn('have perm1 : ReadOK',text)
                            self.assertIn(f'BitVec.ofInt 64 ({size*delta})',text)

    def test_cut_and_branch(self):
        desc='memory (a : roArray U64 @ x0 length 4) (n : U64 @ x1) returns U64 @ x0'
        text=emit(desc,0xb4000061,pair(8,False,1),0xf9400000,0xd2800000)
        self.assertIn('have write1',text)
        self.assertIn('theorem way1',text)
        text=emit(desc,0xd2800041,pair(8,False,2),0xd1000421,0xb5ffffc1,0xaa0303e0,cuts=[1])
        self.assertIn('From1 plan E s m0 r m (x0 + 2)',text)

    def test_after_store(self):
        text=emit('memory (a : rwArray U32 @ x0 length 4) (v : U32 @ x1) returns U32 @ x0',
                  0xb9000001,pair(4,False,-2),0xb9400c00)
        self.assertIn('load_a_two c.call now0',text)
        self.assertIn('m.a.set 0',text)
        self.assertIn('itemAt_back_add_pos',text)

    def test_limits(self):
        with self.assertRaisesRegex(memory_ways.Gap,'bytes -8'):
            emit(fields(8,4),pair(8,False,-1),0xf9400000)
        with self.assertRaisesRegex(memory_ways.Gap,'bytes 24 to 39'):
            emit(fields(8,4),pair(8,True,3),0xaa0203e0)
        with self.assertRaisesRegex(memory_ways.Gap,'alignment'):
            emit(fields(4,8),pair(8,False,1),0xaa0203e0)

    def test_pointer_before_struct(self):
        # The moved pointer lies before the struct: it can be used again, but it is no result.
        with self.assertRaisesRegex(memory_ways.Gap,'before a struct'):
            emit(fields(8,4),pair(8,False,-2))
        self.assertIn('BitVec.ofInt 64 (-16)',emit(fields(8,4),pair(8,False,-2),0xf9400800))

class IndexedFields(unittest.TestCase):
    def test_index_forms(self):
        for size in (1,2,4,8):
            for opt in (2,3,6):
                for scale in (0,1):
                    with self.subTest(size=size,opt=opt,scale=scale):
                        op = 0x38610800 | ((size.bit_length()-1)<<30) | (opt<<13) | (scale<<12)
                        desc = fields(size, 16).replace('returns','(idx : U64 @ x1) returns')
                        text = emit(desc,op)
                        self.assertIn('theorem fields_get',text)
                        self.assertIn('have perm0 : ReadOK',text)
                        self.assertIn('< 16)',text)
                        self.assertIn('m.a.k15].getD',text)
                        self.assertEqual(' ∣ ' in text.split('theorem way0')[1], not scale and size>1)

    def test_refusals(self):
        for n in [1,17]:
            with self.assertRaisesRegex(memory_ways.Gap,'2 to 16'):
                emit(fields(8,n).replace('returns','(idx : U64 @ x1) returns'),0xf8617800)
        desc = fields(8,3).replace('returns','(idx : U64 @ x1) returns')
        for src in [desc.replace('k1 : U64 @ 8, ',''),desc.replace('k1 : U64','k1 : U32')]:
            with self.assertRaisesRegex(memory_ways.Gap,'consecutive'):
                emit(src,0xf8617800)
        with self.assertRaisesRegex(memory_ways.Gap,'store'):
            emit(desc.replace('roStruct','rwStruct'),0xf8217801)
        with self.assertRaisesRegex(memory_ways.Gap,'unsigned load'):
            emit(desc,0xb8a17800)
        with self.assertRaisesRegex(memory_ways.Gap,'ordinary'):
            emit(desc.replace('roStruct','outStruct'),0xf8617800)
        with self.assertRaisesRegex(memory_ways.Gap,'numeric index'):
            emit(desc,0xf8607800)

    def test_count_stays_separate(self):
        text = emit('struct Row size 24 align 8 [v : U64 @ 0 count 3]\nmemory (a : roStruct Row @ x0) (idx : U64 @ x1) returns U64 @ x0',0xf8617800)
        self.assertNotIn('theorem fields_get',text)
        self.assertIn('m.a.v',text)
