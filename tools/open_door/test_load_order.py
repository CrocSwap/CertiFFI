# SPDX-License-Identifier: Apache-2.0
"""load_order.py on small files that gcc and ld make, and on damaged ones. `python3 -m tools.open_door.test_load_order` also compares it with the loader's own report (LD_DEBUG) for 47 installed programs."""
import collections
import contextlib
import errno
import functools
import hashlib
import os
import platform
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from tools.open_door import load_order as p

LIBC = '/lib/aarch64-linux-gnu/libc.so.6'
ENV = dict(PATH='/usr/bin:/bin', LC_ALL='C')
MAIN = 'int main(void){return 0;}'
BODY = '''
int pick(void){return 17;}
int item = 17;
int *pointer = &item;
int call(void){return pick()+item;}
'''
ORIGIN = '-Wl,-rpath,$ORIGIN'
INSTALLED = """
arch b2sum base32 base64 basename basenc cat cksum comm cp cut date df dir dirname du echo env expand
expr factor fmt fold head id join ls md5sum nl od paste pwd seq sort stat sum tail tr uname wc
grep sed find diff gcc readelf objdump
""".split()


def run(*cmd, env=ENV):
    result = subprocess.run(cmd, text=True, capture_output=True, env=env, timeout=30)
    if result.returncode:
        raise AssertionError(f'{cmd} failed ({result.returncode}) {result.stderr[-600:]}')
    return result


def library(name, text=BODY, *opts, soname=None):
    path = Path(name)
    path.parent.mkdir(exist_ok=True, parents=True)
    path.with_suffix('.c').write_text(text)
    run('gcc', '-fPIC', '-shared', '-nostdlib', '-Wl,--no-as-needed', '-Wl,-soname,' + (soname or path.name),
        '-o', path, path.with_suffix('.c'), *opts)
    return path


def program(name, text, *opts):
    path = Path(name)
    source = path.with_suffix('.c')
    source.write_text(text)
    run('gcc', '-Wl,--no-as-needed', source, '-o', path, *opts)
    return path


class Edit:
    """Byte edits for fixtures built by GNU ld."""
    def __init__(self, path):
        self.data = bytearray(Path(path).read_bytes())
        self.ph = self.get('Q', 32)
        self.segments = [self.ph + i * 56 for i in range(self.get('H', 56))]
        self.dynamic = self.get('Q', self.segment(2) + 8)
        self.tags = {}
        pos = self.dynamic
        while True:
            tag = self.get('Q', pos)
            self.tags[tag] = pos
            if tag == 0:
                break
            pos += 16

    def get(self, fmt, pos):
        return struct.unpack_from('<' + fmt, self.data, pos)[0]

    def put(self, fmt, pos, *values):
        struct.pack_into('<' + fmt, self.data, pos, *values)
        return self

    def segment(self, kind):
        return next(s for s in self.segments if self.get('I', s) == kind)

    def tag(self, tag):
        va = self.get('Q', self.tags[tag] + 8)
        for pos in self.segments:
            delta = va - self.get('Q', pos + 16)
            if self.get('I', pos) == 1 and 0 <= delta < self.get('Q', pos + 32):
                return self.get('Q', pos + 8) + delta
        raise AssertionError(tag)

    def symbol(self, name):
        for pos in range(self.tag(6), self.tag(5), 24):
            if self.data.startswith(name.encode() + b'\0', self.get('I', pos) + self.tag(5)):
                return pos
        raise AssertionError(name)

    def save(self, path):
        Path(path).write_bytes(self.data)
        return path


def fixtures():
    library('target.so')
    library('early.so', 'int pick(void){return 1;}')
    library('weak.so', '__attribute__((weak)) int pick(void){return 2;}')
    library('both.so', BODY, '-Wl,--hash-style=both')
    library('sysv.so', BODY, '-Wl,--hash-style=sysv')
    library('other/target.so', BODY.replace('17', '9'))
    built = []

    def add(name, *libs, text=MAIN, flags=()):
        built.append(program(name, text, ORIGIN, *flags, *libs))

    add('alone', 'target.so')
    add('before', 'early.so', 'target.so')
    add('behind', 'target.so', 'early.so')
    add('weak', 'weak.so', 'target.so')
    add('inmain', 'target.so', text=MAIN + 'int pick(void){return 1;}', flags=('-rdynamic',))
    add('copy', 'target.so', text='extern int item; int main(void){return item!=17;}', flags=('-fno-pic', '-no-pie'))
    add('stub', 'target.so', text='extern int pick(void); int (*keep)(void)=pick; ' + MAIN, flags=('-fno-pic', '-no-pie'))
    add('both', 'both.so')
    add('sysv', 'sysv.so')
    run('gcc', '-c', '-fPIC', 'target.c', '-o', 'target.o')
    run('ld', '-shared', '--hash-style=gnu', '-soname', 'direct.so', '-o', 'direct.so', 'target.o')
    add('direct', 'direct.so')
    add('explicit', 'target.so', flags=('-Wl,--hash-style=both', '-rdynamic'))
    add('address', 'target.so', text=MAIN + 'int item=17;', flags=('-rdynamic',))
    add('data_stub', 'target.so', text=MAIN + 'extern int item; int *keep=&item;', flags=('-fPIC',))
    for version in ['OLD', 'NEW']:
        Path(version + '.map').write_text(version + ' { global: pick; };')
        library(version + '.so', BODY if version == 'NEW' else 'int pick(void){return 1;}', '-Wl,--version-script=' + version + '.map')
    add('versions', 'OLD.so', 'NEW.so')
    add('versions_then_plain', 'OLD.so', 'early.so', 'weak.so', 'NEW.so')
    library('split.so', '''
        extern int old_pick(void);
        __asm__(".symver old_pick,pick@OLD");
        int pick(void){return 17;}
        int call(void){return old_pick();}
    ''', '-Wl,--version-script=NEW.map', ORIGIN, 'OLD.so')
    add('split', 'split.so')
    library('child.so', 'int child(void){return 0;}', ORIGIN, 'early.so')
    add('breadth', 'child.so', 'target.so')
    library('a.so', '', ORIGIN)
    library('b.so', '', ORIGIN, 'a.so', 'target.so')
    library('a.so', '', ORIGIN, 'b.so')
    add('cycle', 'a.so')
    for name, tag, value in [('symbolic', 16, 0), ('flags', 30, 2), ('protected', None, None)]:
        lib = name + '.so'
        library(lib)
        e = Edit(lib)
        if tag:
            e.put('QQ', e.tags[0], tag, value)
        else:
            e.put('B', e.symbol('pick') + 5, 3)
        e.save(lib)
        add(name, 'early.so', lib)
    program('rpath', MAIN, '-Wl,--disable-new-dtags,-rpath,${ORIGIN}', 'target.so')
    program('no_path', MAIN, 'target.so')
    program('interp_only', MAIN, ORIGIN, '-nostdlib', '-Wl,-e,main', 'target.so')
    library('absolute.so', BODY, soname=str(Path('absolute.so').absolute()))
    program('absolute', MAIN, 'absolute.so')
    library('nested/leaf.so')
    library('nested/parent.so', '', 'nested/leaf.so')
    for name, path in [('empty_part', ':$ORIGIN'), ('relative_part', '$ORIGIN:other'), ('fixed_parts', '$ORIGIN/other/..:$ORIGIN')]:
        program(name, MAIN, '-Wl,-rpath,' + path, 'target.so')
    run('gcc', '-fPIC', '-shared', '-nostdlib', '-o', 'other/plain.so', 'target.c')
    program('slash', MAIN, ORIGIN, 'other/plain.so', 'target.so')
    program('slash_fixed', MAIN, ORIGIN, str(Path('other/plain.so').absolute()), 'target.so')
    library('undefined/calls.so', 'extern int pick(void); int go(void){return pick();}', '-Wl,--hash-style=sysv')
    add('undefined/calls', 'undefined/calls.so', 'target.so', flags=('-Wl,-rpath,$ORIGIN/..',))
    library('first.so', 'int pick(void){return 1;}', '-Wl,-z,interpose')
    program('interpose', MAIN, ORIGIN, 'target.so', 'first.so')
    for mode in ['enable', 'disable']:
        program(mode, MAIN, f'-Wl,--{mode}-new-dtags,-rpath,$ORIGIN/nested', '-Wl,-rpath-link,nested', 'nested/parent.so')
    return built


class Cases(unittest.TestCase):
    def test_order_and_files(self):
        o = p.order('breadth', 'target.so')
        self.assertIsInstance(o.files, tuple)
        self.assertEqual(o.files[0].why, 'the program')
        self.assertEqual(o.files[1].why, 'NEEDED by ' + str(Path('breadth').absolute()))
        self.assertEqual(o.files[2].soname, 'target.so')
        self.assertEqual(o.files[2].sha256, hashlib.sha256(Path('target.so').read_bytes()).hexdigest())
        self.assertIn('the loader (PT_INTERP)', [x.why for x in o.files])
        self.assertEqual(p.taken(o, ['pick']), {})
        cycle = p.order('cycle', 'target.so')
        for lib in ['a.so', 'b.so', 'target.so']:
            self.assertEqual(sum(f.soname == lib for f in cycle.files), 1)

    def test_names(self):
        for program, first in [('before', 'early.so'), ('weak', 'weak.so'), ('inmain', 'inmain')]:
            result = p.taken(p.order(program, 'target.so'), ['pick', 'item'])
            self.assertEqual(result, {'pick': str(Path(first).absolute())})
        self.assertEqual(p.taken(p.order('behind', 'target.so'), ['pick']), {})
        self.assertIn('pick', p.taken(p.order('versions', 'NEW.so'), ['pick']))
        with self.assertRaisesRegex(p.Unsure, 'undefined symbol'):
            p.taken(p.order('split', 'split.so'), ['pick'])
        with self.assertRaises(p.Unsure):
            p.taken(p.order('alone', 'target.so'), ['missing'])

    def test_every_file_that_may_supply_a_name(self):
        """The loader passes over OLD.so here, because NEW.so wants pick in version NEW. Versions are not compared, so both files must be named, and never only the wrong one."""
        at = lambda *names: [str(Path(name).absolute()) for name in names]
        self.assertEqual(p.possible(p.order('before', 'target.so'), 'pick'), (at('early.so'), False))
        self.assertEqual(p.possible(p.order('inmain', 'target.so'), 'pick'), (at('inmain'), False))          # This program has a version table, but its pick has no version.
        self.assertEqual(p.possible(p.order('behind', 'target.so'), 'pick'), ([], True))
        self.assertEqual(p.possible(p.order('versions', 'NEW.so'), 'pick'), (at('OLD.so'), True))
        self.assertEqual(p.possible(p.order('versions_then_plain', 'NEW.so'), 'pick'), (at('OLD.so', 'early.so'), False))          # Never passed over: the list ends there.

    def test_rare_version_records(self):
        """The loader passes over pick in this old.so, although pick has no version there: version 1 isn't the one of the file itself. Seen with LD_DEBUG."""
        Path('other.map').write_text('OLD { global: other; };')
        library('mixed.so', 'int pick(void){return 1;} int other(void){return 2;}', '-Wl,--version-script=other.map')
        program('mixed', MAIN, ORIGIN, 'mixed.so', 'NEW.so')
        self.assertEqual(p.possible(p.order('mixed', 'NEW.so'), 'pick'), ([str(Path('mixed.so').absolute())], False))
        record = Edit('mixed.so')
        first = record.get('Q', record.tags[0x6ffffffc] + 8)
        for offset, value in ((2, 0), (4, 0x8001)):          # Not BASE; or the hidden bit.
            e = Edit('mixed.so')
            e.put('H', first + offset, value)
            Path('rare').mkdir(exist_ok=True)
            e.save('rare/mixed.so')
            with self.assertRaisesRegex(p.Unsure, 'Unsupported version record'):
                p.order('mixed', 'NEW.so', ['rare'])

    def test_unique_names(self):
        """Of a unique name the process keeps the one that is looked up first, and that can be the one of a LATER file which searches itself first. Seen with LD_DEBUG."""
        text = '__asm__(".globl u\\n.type u, %gnu_unique_object\\n.data\\n.balign 4\\nu: .word 1\\n.size u, 4\\n.text\\n"); extern int u; int get(void){return u;}'
        for name in ('u1.so', 'u2.so', 'u3.so'):
            library(name, text)
        e = Edit('u3.so')
        e.put('QQ', e.tags[0], 16, 0)          # DT_SYMBOLIC
        e.save('u3.so')
        for name, libraries in (('usual', ('u1.so', 'u2.so')), ('later', ('u1.so', 'u3.so'))):
            program(name, MAIN, ORIGIN, *libraries)
        self.assertEqual(p.taken(p.order('usual', 'u1.so'), ['u']), {})
        self.assertEqual(p.taken(p.order('usual', 'u2.so'), ['u']), {'u': str(Path('u1.so').absolute())})
        for lib in ('u1.so', 'u3.so'):
            for ask in (p.taken, p.possible):
                with self.assertRaisesRegex(p.Unsure, r'^u is a unique name, of which the process keeps only one, and \S*/u[13]\.so may look for its own first\.$'):
                    ask(p.order('later', lib), 'u')
        library('common.so', text.replace('gnu_unique_object', 'object'))          # Here u is an ordinary name, but the loader comes to the one of u1.so, and from there to the table of the unique names.
        program('mixed_kinds', MAIN, ORIGIN, 'u1.so', 'common.so', 'u3.so')
        with self.assertRaisesRegex(p.Unsure, r'^u is a unique name, .*/u3\.so may look for its own first\.$'):
            p.possible(p.order('mixed_kinds', 'common.so'), 'u')

    def test_copy_and_undefined_value(self):
        self.assertIn('R_AARCH64_COPY', run('readelf', '-Wr', 'copy').stdout)
        e = Edit('stub')
        pos = e.symbol('pick')
        self.assertEqual(e.get('H', pos + 6), 0)
        self.assertNotEqual(e.get('Q', pos + 8), 0)
        for app, sym in [('copy', 'item'), ('stub', 'pick')]:
            self.assertEqual(p.taken(p.order(app, 'target.so'), [sym]), {sym: str(Path(app).absolute())})
        e.put('Q', pos + 8, 0).save('zero')
        self.assertEqual(p.taken(p.order('zero', 'target.so'), ['pick']), {})

    def test_undefined_value_in_a_library(self):
        app = 'undefined/calls'
        self.assertEqual(p.taken(p.order(app, 'target.so'), ['pick']), {})
        e = Edit('undefined/calls.so')
        pos = e.symbol('pick')
        self.assertEqual(e.get('H', pos + 6), 0)
        e.put('Q', pos + 8, 0x100).save('undefined/calls.so')
        self.assertEqual(p.taken(p.order(app, 'target.so'), ['pick']), {'pick': str(Path('undefined/calls.so').absolute())})

    def test_the_folder_in_which_the_program_starts(self):
        for app in ['empty_part', 'relative_part', 'slash']:
            with self.subTest(app), self.assertRaisesRegex(p.Unsure, 'folder in which the program is started'):
                p.order(app, 'target.so')
        self.assertIn('[other/plain.so]', run('readelf', '-Wd', 'slash').stdout)
        p.order('fixed_parts', 'target.so')
        plain = str(Path('other/plain.so').absolute())
        self.assertEqual(p.taken(p.order('slash_fixed', 'target.so'), ['pick']), {'pick': plain})

    def test_file_capabilities(self):
        for answer, fits in [(b'x', False), (b'', True), (OSError(errno.ENODATA, ''), True), (OSError(errno.ENOTSUP, ''), True), (OSError(errno.EIO, ''), False)]:
            with self.subTest(answer), patch.object(p.os, 'getxattr', side_effect=[answer]):
                if fits:
                    p.order('alone', 'target.so')
                else:
                    with self.assertRaises(p.Unsure):
                        p.order('alone', 'target.so')

    def test_interpose(self):
        self.assertIn('INTERPOSE', run('readelf', '-Wd', 'first.so').stdout)
        with self.assertRaisesRegex(p.Unsure, 'search flags'):
            p.order('interpose', 'target.so')

    def test_visibility_and_binding(self):
        for name in ('symbolic', 'flags', 'protected'):
            o = p.order(name, name + '.so')
            self.assertEqual(p.taken(o, ['pick']), {})
            self.assertIn('protected' if name == 'protected' else 'symbolic', p.lines(o, ['pick'])[0])
        for visibility in [1, 2]:
            e = Edit('early.so')
            e.put('B', e.symbol('pick') + 5, visibility).save('edit/early.so')
            self.assertEqual(p.taken(p.order('before', 'target.so', ['edit']), ['pick']), {})
            with self.assertRaises(p.Unsure):
                p.taken(p.order('before', 'edit/early.so', ['edit']), ['pick'])
        e = Edit('early.so')
        e.put('B', e.symbol('pick') + 4, 0xa1).save('edit/early.so')
        self.assertIn('pick', p.taken(p.order('before', 'target.so', ['edit']), ['pick']))

    def test_search(self):
        p.order('rpath', 'target.so', ['other'])
        p.order('alone', 'other/target.so', ['other'])
        p.order('no_path', 'target.so', ['$ORIGIN'])
        p.order('no_path', 'target.so', ['', 'other'])
        p.order('absolute', 'absolute.so', ['other'])
        app = p.order('interp_only', 'target.so')
        self.assertEqual([f.soname for f in app.files], [None, 'target.so', 'ld-linux-aarch64.so.1'])
        self.assertEqual(app.files[-1].why, 'the loader (PT_INTERP)')
        p.order('disable', 'nested/leaf.so')
        with self.assertRaises(p.Unsure):
            p.order('enable', 'nested/leaf.so')
        with self.assertRaises(p.Unsure):
            p.order('no_path', 'target.so')
        for token in ['$LIB', '${PLATFORM}']:
            with self.assertRaises(p.Unsure):
                p.order('no_path', 'target.so', [token])
        for app, lib, dirs in [('alone', 'other/target.so', []), ('alone', 'target.so', ['other'])]:
            with self.assertRaises(p.Unsure) as result:
                p.order(app, lib, dirs)
            for path in ['target.so', 'other/target.so']:
                self.assertIn(str(Path(path).absolute()), str(result.exception))
        with self.assertRaises(p.Unsure):
            p.order('alone', 'early.so')
        with self.assertRaises(p.Unsure):
            p.order('alone', 'missing.so')
        with self.assertRaises(p.Unsure):
            p.order('missing', 'target.so')
        shutil.copyfile('target.so', 'edit/target.so')
        p.order('alone', 'edit/target.so')
        Path('edit/target.so').unlink()

    def test_preload_and_caps(self):
        Path('preload').write_text(' ')
        with patch.object(p, '_PRELOAD', 'preload'):
            with self.assertRaises(p.Unsure):
                p.order('alone', 'target.so')
            Path('preload').write_bytes(b'')
            p.order('alone', 'target.so')
        root = Path('caps/glibc-hwcaps/feature')
        root.mkdir(parents=True)
        shutil.copyfile('target.so', root / 'target.so')
        with self.assertRaisesRegex(p.Unsure, 'Hardware'):
            p.order('alone', 'target.so', ['caps'])

    def test_cache(self):
        o = p.order('alone', LIBC)
        self.assertIn(LIBC, [f.path for f in o.files])
        data = bytearray(Path('/etc/ld.so.cache').read_bytes())
        with patch.object(p, '_CACHE', 'cache'):
            for off, val in [(0, 0), (20, 0xffffffff), (24, 0xffffffff), (32, 1), (52, 1), (56, len(data))]:
                bad = bytearray(data)
                struct.pack_into('<I', bad, off, val)
                Path('cache').write_bytes(bad)
                with self.assertRaises(p.Unsure):
                    p.order('alone', 'target.so')
            Path('cache').unlink()
            p.order('alone', LIBC)

    def test_cache_choice(self):
        name = b'target.so'
        path = os.fsencode(Path('other/target.so').absolute())
        strings = name + b'\0' + path + b'\0'
        header = struct.pack('<20sIII16x', b'glibc-ld.so.cache1.1', 1, len(strings), 2)
        with patch.object(p, '_CACHE', 'cache2'), patch.object(p, '_DEFAULT', (str(Path.cwd()), '/lib/aarch64-linux-gnu')):
            for caps in [0, 1 << 62]:
                entry = struct.pack('<IIIIQ', 0xa03, 72, 73 + len(name), 0, caps)
                Path('cache2').write_bytes(header + entry + strings)
                if caps:
                    with self.assertRaises(p.Unsure):
                        p.order('no_path', 'other/target.so')
                else:
                    p.order('no_path', 'other/target.so')
                    p.order('alone', 'target.so')
                    p.order('no_path', 'target.so', ['.'])

    def test_limits(self):
        for key, value in [('_MAX_BYTES', 50), ('_MAX_FILES', 2), ('_MAX_ITEMS', 1)]:
            with patch.object(p, key, value), self.assertRaises(p.Unsure):
                p.order('alone', 'target.so')

    def test_headers(self):
        e = Edit('alone')
        for fmt, off, val in [('B', 4, 1), ('H', 18, 62), ('Q', 32, 2**64 - 1), ('I', e.segment(3), 0),
                              ('Q', e.segment(1) + 32, 2**63), ('Q', e.segment(2) + 16, 0)]:
            Edit('alone').put(fmt, off, val).save('bad')
            with self.assertRaises(p.Unsure):
                p.order('bad', 'target.so')
        for length in (0, 12, 64, e.dynamic + 1):
            Path('bad').write_bytes(e.data[:length])
            with self.assertRaises(p.Unsure):
                p.order('bad', 'target.so')
        e.put('Q', 40, 2**64 - 1).put('H', 60, 65535).save('badsections')
        p.order('badsections', 'target.so')

    def test_dynamic(self):
        for tag in (0x6ffffefc, 0x6ffffefb, 0x7fffffff, 0x7ffffffd):
            e = Edit('alone')
            e.put('QQ', e.tags[0], tag, 1).save('bad')
            with self.assertRaises(p.Unsure):
                p.order('bad', 'target.so')
        for tag in (1, 5, 6, 7, 8, 9, 10, 11, 0x6ffffff0, 0x6ffffffe):
            e = Edit('alone')
            e.put('Q', e.tags[tag] + 8, 2**64 - 1).save('bad')
            with self.assertRaises(p.Unsure):
                p.order('bad', 'target.so')
        e = Edit('alone')
        e.put('I', e.tag(7) + 12, 0xffffffff).save('bad')
        with self.assertRaises(p.Unsure):
            p.order('bad', 'target.so')

    def test_relocation_and_version_bounds(self):
        # The box linker ignores -z pack-relative-relocs. Use spare DT_NULL slots.
        e = Edit('alone')
        pos = e.tags[0]
        self.assertLessEqual(pos + 64, e.dynamic + e.get('Q', e.segment(2) + 32))
        va = e.get('Q', e.tags[7] + 8)
        e.put('QQQQQQQQ', pos, 35, 8, 36, va, 37, 8, 0, 0).save('synthetic')
        p.order('synthetic', 'target.so')
        e.put('Q', pos + 24, va + 8).save('bad')
        with self.assertRaisesRegex(p.Unsure, 'RELR'):
            p.order('bad', 'target.so')
        e = Edit('alone')
        e.put('Q', e.tags[0x6ffffff9] + 8, 2**63).save('bad')
        with self.assertRaisesRegex(p.Unsure, 'relative relocation'):
            p.order('bad', 'target.so')
        e = Edit('alone')
        ver = e.tag(0x6ffffffe)
        e.put('I', ver + e.get('I', ver + 8), 0).save('bad')
        with self.assertRaisesRegex(p.Unsure, 'version hash'):
            p.order('bad', 'target.so')

    def test_hashes(self):
        for name in ['sysv', 'both']:
            self.assertFalse(p.taken(p.order(name, name + '.so'), ['pick']))
        e = Edit('both.so')
        g = e.tag(0x6ffffef5)
        h = e.tag(4)
        chain = h + 8 + 4 * e.get('I', h)
        first = e.get('I', h + 8)
        buckets = g + 16 + 8 * e.get('I', g + 8)
        entries = buckets + 4 * e.get('I', g)
        edits = [(h + 4, e.get('I', h + 4) - 1), (h + 8, 0xffffffff), (g, 0),
                 (g + 4, 0xffffffff), (g + 8, 0xffffffff), (buckets, 0xffffffff),
                 (entries, 0), (e.symbol('pick'), 0xffffffff)]
        if first:
            edits.append((chain + first * 4, first))
        for off, val in edits:
            Edit('both.so').put('I', off, val).save('edit/both.so')
            with self.assertRaises(p.Unsure, msg=(off, val)):
                p.order('both', 'edit/both.so', ['edit'])
        e = Edit('target.so')
        e.put('Q', e.tags[0x6ffffef5], 0x70000000).save('edit/target.so')
        with self.assertRaises(p.Unsure):
            p.order('alone', 'edit/target.so', ['edit'])
        Path('edit/target.so').unlink()
        e = Edit('direct.so')
        e.put('Q', e.tag(0x6ffffef5) + 16, 0).save('edit/direct.so')
        with self.assertRaisesRegex(p.Unsure, 'bloom'):
            p.order('direct', 'edit/direct.so', ['edit'])

    def test_cli_and_limits_text(self):
        for app, name, code in [('alone', 'pick', 0), ('before', 'pick', 1), ('alone', 'absent', 2)]:
            r = subprocess.run([sys.executable, '-I', p.__file__, app, 'target.so', name],
                               env=ENV, text=True, capture_output=True, timeout=30)
            self.assertEqual(r.returncode, code, r.stderr)
            for word in ['LD_PRELOAD', 'LD_LIBRARY_PATH', 'dlopen', 'changes']:
                self.assertIn(word, r.stdout)
        self.assertTrue(p.lines(p.order('alone', 'target.so'), []))


@functools.cache
def self_lookups(path):
    # Use binutils independently of the code under test, only on intact witness objects.
    exports = set()
    for line in run('readelf', '-W', '--dyn-syms', path).stdout.splitlines():
        fields = line.split()
        if len(fields) >= 8 and fields[4] in {'GLOBAL', 'WEAK', 'UNIQUE'} and fields[5] in {'DEFAULT', 'PROTECTED'} and fields[6] != 'UND':
            exports.add(fields[7].split('@')[0])
    names = set()
    for line in run('readelf', '-Wr', path).stdout.splitlines():
        fields = line.split()
        if len(fields) >= 5 and fields[2] in {'R_AARCH64_GLOB_DAT', 'R_AARCH64_JUMP_SLOT', 'R_AARCH64_ABS64'}:
            if int(fields[1], 16) >> 32:
                names.add(fields[4].split('@')[0])
    return exports & names


BIND = re.compile(r"binding file (.+?) \[0\] to (.+?) \[0\]: .*?symbol `([^']+)'")
COUNTS = ('own', 'other', 'extra', 'fault', 'wrong_first', 'missing', 'unsure_other', 'unsure_own')


def compare(app):
    exe = os.path.abspath(app)
    debug = run(exe, '--version', env=dict(ENV, LD_DEBUG='bindings', LD_BIND_NOW='1')).stderr
    reports = collections.defaultdict(set)
    paths = set()
    for src, dest, name in BIND.findall(debug):
        for path in (src, dest):
            if path.startswith('/'):
                paths.add(os.path.realpath(path))
        if src.startswith('/') and dest.startswith('/'):
            reports[os.path.realpath(src), name].add(os.path.realpath(dest))
    assert reports
    initial = p.order(exe, LIBC)
    paths.update(os.path.realpath(f.path) for f in initial.files)
    paths.remove(os.path.realpath(exe))
    counts = collections.Counter()
    for path in sorted(paths):
        names = self_lookups(path)
        if not names:
            continue
        scope = p.order(exe, path)
        for name in sorted(names):
            actual = reports[path, name]
            try:
                predicted = p.taken(scope, [name]).get(name)
            except p.Unsure as exc:
                if 'undefined symbol' not in str(exc) or not actual:
                    raise
                counts['unsure_other' if path not in actual else 'unsure_own'] += 1
                continue
            if not actual:
                outcome = 'missing'
            elif not predicted:
                outcome = 'own' if actual == {path} else 'fault'
            elif actual == {path}:
                outcome = 'extra'
            elif actual != {os.path.realpath(predicted)}:
                outcome = 'wrong_first'
            else:
                outcome = 'other'
            counts[outcome] += 1
            if outcome not in ('own', 'other'):
                print('Difference', Path(app).name, Path(path).name, name, outcome)
    assert counts.total()
    return counts


def witness(built):
    print('Entries in /usr/bin', len(list(Path('/usr/bin').iterdir())))
    print('Programs and counts', *COUNTS)
    total = collections.Counter()
    for kind, apps in [('installed', [Path('/usr/bin') / x for x in INSTALLED]), ('built', built)]:
        subtotal = collections.Counter()
        for app in apps:
            counts = compare(app)
            print(app.name, *(counts[k] for k in COUNTS))
            subtotal.update(counts)
        print(kind, len(apps), 'programs', subtotal.total(), 'names', *[subtotal[k] for k in COUNTS])
        total.update(subtotal)
    print('All comparisons', total.total(), *(total[k] for k in COUNTS))
    assert len(INSTALLED) >= 30 and len(built) >= 10 and total['other']
    assert not any(total[k] for k in ('fault', 'wrong_first', 'missing', 'unsure_own'))



def setUpModule():
    if platform.machine() != 'aarch64' or platform.system() != 'Linux' or not shutil.which('gcc'):
        raise unittest.SkipTest('needs gcc for AArch64')
    folder = tempfile.TemporaryDirectory()
    unittest.addModuleCleanup(folder.cleanup)
    unittest.addModuleCleanup(os.chdir, os.getcwd())
    os.chdir(folder.name)
    Path('edit').mkdir()
    fixtures()


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp, contextlib.chdir(tmp):
        Path('edit').mkdir()
        built = fixtures()
        result = unittest.TextTestRunner(verbosity=2, stream=sys.stdout).run(unittest.defaultTestLoader.loadTestsFromTestCase(Cases))
        witness(built)
        sys.exit(int(not result.wasSuccessful()))
