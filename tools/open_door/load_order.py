# SPDX-License-Identifier: Apache-2.0
"""Which file does glibc's loader take for a name, when one given program starts? Only reads files: it starts neither the program nor the loader. In doubt `Unsure`.

It reads the tables that the loader reads, no section headers. It can't see LD_PRELOAD, LD_LIBRARY_PATH, a later dlopen or a later change of a file. `own_names.compare` uses it for check --program."""
import errno
import hashlib
import os
import re
import stat
import struct
import sys
from dataclasses import dataclass


class Unsure(ValueError):
    """Files alone did not give a supported answer."""


@dataclass(frozen=True)
class File:
    path: str
    soname: str | None
    sha256: str
    why: str


@dataclass(frozen=True)
class Order:
    files: tuple[File, ...]
    _images: tuple
    _index: int


_CACHE = '/etc/ld.so.cache'
_PRELOAD = '/etc/ld.so.preload'
_LOADER = '/lib/ld-linux-aarch64.so.1'
_DEFAULT = ('/lib/aarch64-linux-gnu', '/usr/lib/aarch64-linux-gnu', '/lib', '/usr/lib')
_MAX_BYTES = 1 << 30
_MAX_FILES = 4096
_MAX_ITEMS = 2_000_000
_GNU = 0x6ffffef5
_FLAGS1 = 0x6ffffffb
_FORBIDDEN = {0x6ffffefc: 'DT_AUDIT', 0x6ffffefb: 'DT_DEPAUDIT',
              0x7fffffff: 'DT_FILTER', 0x7ffffffd: 'DT_AUXILIARY'}


def _require(ok, what):
    if not ok:
        raise Unsure(what)


def _span(start, size, end):
    _require(0 <= start <= end and 0 <= size <= end - start, 'Table outside its bounds.')
    return start


def _string(data, start, end):
    _span(start, 1, end)
    stop = data.find(b'\0', start, min(end, start + 65536))
    _require(stop >= 0, 'Missing or distant string terminator.')
    return os.fsdecode(data[start:stop])


def _gnu_hash(name):
    h = 5381
    for c in os.fsencode(name):
        h = (h * 33 + c) & 0xffffffff
    return h


def _elf_hash(name):
    h = 0
    for c in os.fsencode(name):
        h = (h << 4) + c
        h = (h ^ ((h & 0xf0000000) >> 24)) & 0xfffffff
    return h


class _Budget:
    def __init__(self):
        self.files = _MAX_FILES
        self.bytes = _MAX_BYTES
        self.items = _MAX_ITEMS
        self.strings = 64 << 20
        self.probes = 200000

    def count(self, n):
        self.items -= n
        _require(self.items >= 0, 'Too many table entries.')

    def probe(self):
        self.probes -= 1
        _require(self.probes >= 0, 'Too many path searches.')

    def read(self, path, expected):
        self.files -= 1
        _require(self.files >= 0, 'Too many files.')
        _require(stat.S_ISREG(expected.st_mode), f'Not a regular file at {path}.')
        self.bytes -= expected.st_size
        _require(self.bytes >= 0, 'Read limit exceeded.')
        with open(path, 'rb', buffering=0) as stream:
            def check():
                now = os.fstat(stream.fileno())
                _require(os.path.samestat(now, expected) and now.st_size == expected.st_size
                         and now.st_ctime_ns == expected.st_ctime_ns, f'File changed at {path}.')
            check()
            data = stream.read(expected.st_size)
            check()
        _require(len(data) == expected.st_size, f'Short read at {path}.')
        return data


class _Image:
    def __init__(self, data, budget, main):
        self.data = data
        self.budget = budget
        self.main = main
        self.interp = None
        self.loads = []
        self.tags = {}
        self.exports = {}
        self.candidates = set()
        self.certain = set()
        self.unique = set()
        self.imports = set()
        self._headers()
        self._symbols()
        self._versions()
        self._relocations()
        self.data = None

    def _get(self, fmt, offset):
        fmt = '<' + fmt
        return struct.unpack_from(fmt, self.data, _span(offset, struct.calcsize(fmt), len(self.data)))

    def _v(self, address, size):
        for base, offset, length, mem in self.loads:
            if base <= address < base + length:
                return offset + _span(address - base, size, length)
        raise Unsure('Unmapped table address.')

    def _mapped(self, address, size):
        return any(base <= address < base + mem and address + size <= base + mem
                   for base, off, length, mem in self.loads)

    def _name(self, index):
        s = _string(self.data, self.strings + index, self.strend)
        self.budget.strings -= len(s) + 1
        _require(self.budget.strings >= 0, 'Too much string data.')
        return s

    def _headers(self):
        ident, kind, arch, ver, entry, ph, _, flags, eh, pe, pn, *_ = self._get('16sHHIQQQIHHHHHH', 0)
        _require(ident[:7] == b'\x7fELF\x02\x01\x01' and ident[7] in (0, 3)
                 and arch == 183 and ver == 1 and flags == 0, 'Expected little-endian AArch64 ELF64.')
        _require(kind == 3 or (self.main and kind == 2), 'Wrong ELF type.')
        _require(eh == 64 and pe == 56 and ph >= eh and 0 < pn <= 1024, 'Bad program header table.')
        _span(ph, pe * pn, len(self.data))
        dynamic = None
        for i in range(pn):
            typ, mode, off, va, _, size, mem, align = self._get('IIQQQQQQ', ph + i * pe)
            if size:
                _span(off, size, len(self.data))
            if typ == 1:
                _require(size <= mem and va + mem <= 1 << 64 and not align & (align - 1)
                         and (va - off) % max(4096, align) == 0, 'Bad load segment.')
                if self.loads:
                    prev, _, _, n = self.loads[-1]
                    _require(va >= prev + n, 'Overlapping load segments.')
                self.loads.append((va, off, size, mem))
                _require(len(self.loads) <= 64, 'Too many load segments.')
            elif typ == 2:
                _require(dynamic is None and size and size % 16 == 0 and size <= mem, 'Bad dynamic segment.')
                dynamic = va, off, size
            elif typ == 3:
                _require(self.interp is None and 1 < size <= 4096 and self.data[off + size - 1] == 0,
                         'Bad PT_INTERP.')
                self.interp = _string(self.data, off, off + size)
                _require(len(os.fsencode(self.interp)) + 1 == size, 'Bad PT_INTERP length.')
        _require(not self.main or self.interp, 'No PT_INTERP.')
        _require(dynamic is not None, 'No dynamic segment.')
        va, off, size = dynamic
        _require(self._v(va, size) == off, 'Bad dynamic mapping.')
        t = self.tags
        needed = []
        self.budget.count(size // 16)
        for pos in range(off, off + size, 16):
            k, value = self._get('QQ', pos)
            if k == 0:
                break
            if k in _FORBIDDEN:
                raise Unsure(f'Unsupported {_FORBIDDEN[k]}.')
            if k == 1:
                needed.append(value)
                continue
            _require(k not in t, 'Repeated dynamic tag.')
            t[k] = value
        else:
            raise Unsure('Unterminated dynamic table.')
        _require({5, 6, 10, 11} <= t.keys() and t[11] == 24 and t[10], 'Missing or bad symbol tables.')
        _require(not t.get(_FLAGS1, 0) & (0x4 | 0x400 | 0x800 | 0x1000000) and 0x6ffffdfd not in t,
                 'Unsupported loader search flags.')
        _require(self.main or not t.get(_FLAGS1, 0) & 0x08000000, 'PIE as a dependency.')
        self.strings = self._v(t[5], t[10])
        self.strend = self.strings + t[10]
        _require(self.data[self.strings] == self.data[self.strend - 1] == 0, 'Bad string table.')
        self.needed = [self._name(n) for n in needed]
        self.soname = self._name(t[14]) if 14 in t else None
        _require(all(self.needed) and self.soname != '', 'Empty library name.')
        self.rpath = self._name(t[15]) if 15 in t else None
        self.runpath = self._name(t[29]) if 29 in t else None
        self.symbolic = 16 in t or bool(t.get(30, 0) & 2)

    def _word(self, offset):
        return self._get('I', offset)[0]

    def _gnu(self):
        # Nonempty chains partition the suffix of dynsym. The final bit ends a bucket.
        va = self.tags[_GNU]
        nb, first, words, shift = self._get('IIII', self._v(va, 16))
        _require(nb and first and words and not words & (words - 1) and shift < 32, 'Bad GNU hash header.')
        self.budget.count(nb + words)
        size = 16 + 8 * words + 4 * nb
        start = self._v(va, size)
        buckets = start + 16 + 8 * words
        groups = []
        for b in range(nb):
            index = self._word(buckets + b * 4)
            if index:
                groups.append((index, b))
        index = first
        for begin, bucket in sorted(groups):
            _require(begin == index, 'Broken GNU hash buckets.')
            while True:
                self.budget.count(1)
                value = self._word(self._v(va + size + 4 * (index - first), 4))
                index += 1
                if value & 1:
                    break
        self._v(va, size + 4 * (index - first))
        self.gnu = (nb, first, words, shift, start, buckets)
        return index if groups else None

    def _check_gnu(self, i, name):
        nb, first, words, shift, start, buckets = self.gnu
        h = _gnu_hash(name)
        b = h % nb
        chain = buckets + 4 * nb
        value = self._word(chain + (i - first) * 4)
        head = self._word(buckets + 4 * b)
        if i == first or self._word(chain + (i - first - 1) * 4) & 1:
            self.head = i
        _require(head == self.head and (value | 1) == (h | 1), 'Bad GNU hash chain.')
        bits = self._get('Q', start + 16 + 8 * ((h >> 6) % words))[0]
        mask = 1 << (h % 64) | 1 << ((h >> shift) % 64)
        _require(bits & mask == mask, 'Bad GNU bloom filter.')

    def _sysv(self):
        va = self.tags[4]
        nb, n = self._get('II', self._v(va, 8))
        _require(nb and n, 'Bad ELF hash header.')
        self.budget.count(nb + n)
        buckets = self._v(va, 8 + 4 * (nb + n)) + 8
        chains = buckets + nb * 4
        self.sysv = [-1] * n
        for b in range(nb):
            i = self._word(buckets + 4 * b)
            while i:
                _require(i < n and self.sysv[i] == -1, 'Bad ELF hash chain.')
                self.sysv[i] = b
                i = self._word(chains + 4 * i)
        for i in range(n):
            if self.sysv[i] < 0:
                _require(not self._word(chains + 4 * i), 'Stray ELF hash chain.')
        self.nb = nb
        return n

    def _symbols(self):
        t = self.tags
        _require(4 in t or _GNU in t, 'No symbol hash table.')
        sysv = self._sysv() if 4 in t else None
        gnu = self._gnu() if _GNU in t else None
        if sysv and gnu:
            _require(sysv == gnu, 'Hash tables disagree.')
        n = sysv or gnu
        # GNU ld places dynstr after dynsym. Other linkers may place hashes or
        # version indices there. Reject a count that leaves whole records unseen.
        following = [t[k] - t[6] for k in (4, 5, _GNU, 0x6ffffff0) if k in t and t[k] > t[6]]
        delta = min(following, default=0)
        if n is None:
            # An empty GNU hash may have an arbitrary unindexed prefix.
            _require(delta > 0 and delta % 24 == 0, 'Cannot bound unindexed symbols.')
            n = delta // 24
        elif delta:
            _require(n * 24 <= delta < (n + 1) * 24, 'Symbol table length disagrees with hash.')
        if _GNU in t:
            _require(self.gnu[1] <= n, 'Bad GNU symbol offset.')
        self.budget.count(n)
        base = self._v(t[6], n * 24)
        _require(base + n * 24 <= self.strings or base >= self.strend, 'Overlapping symbol and string tables.')
        _require(self.data[base:base + 24] == bytes(24), 'Bad null symbol.')
        self.n = n
        self.base = base
        for i in range(1, n):
            off, info, other, section, value, size = self._get('IBBHQQ', base + i * 24)
            name = self._name(off)
            if sysv and self.sysv[i] >= 0:
                _require(_elf_hash(name) % self.nb == self.sysv[i], 'Bad ELF hash bucket.')
            if gnu and i >= self.gnu[1]:
                self._check_gnu(i, name)
            _require(section != 0xffff and info >> 4 in (0, 1, 2, 10), 'Unsupported symbol.')
            if not name or info >> 4 == 0 or other & 3 in (1, 2):
                continue
            if section:
                _require((not sysv or self.sysv[i] >= 0) and
                         (_GNU not in t or (gnu and i >= self.gnu[1])), 'Definition missing from hash table.')
                self.exports[name] = self.exports.get(name, True) and (other & 3 == 3)
                self.candidates.add(name)
                if info >> 4 == 10:
                    self.unique.add(name)
                if value and info & 15 in (0, 1, 2, 5, 6, 10):         # The loader passes over an address of 0 and over other types.
                    self.certain.add((name, i))
            elif value:          # An undefined name with an address: the loader can take it, not only from the program.
                self.candidates.add(name)
        self.sysv = None

    def _versions(self):
        # Check linked lists and their string references, but never filter candidates by version.
        t = self.tags
        indices = {0, 1}
        for tag, fmt, auxfmt in ((0x6ffffffc, 'HHHHIII', 'II'), (0x6ffffffe, 'HHIII', 'IHHII')):
            _require((tag in t) == (tag + 1 in t), 'Incomplete version table.')
            if tag not in t:
                continue
            va, count = t[tag], t[tag + 1]
            _require(0 < count < 65536, 'Bad version count.')
            for j in range(count):
                self.budget.count(1)
                row = self._get(fmt, self._v(va, struct.calcsize('<' + fmt)))
                if len(row) == 7:
                    # Else index 1 can be a real version, and a name without a version may not fit. No linker that we know writes this.
                    _require(not row[2] & 32768 and (row[2] == 1) == (row[1] & 1), 'Unsupported version record.')
                    indices.add(row[2])
                    number = row[3]
                else:
                    self._name(row[2])
                    number = row[1]
                _require(row[0] == 1 and number and row[-2] >= struct.calcsize('<' + fmt), 'Bad version record.')
                aux = va + row[-2]
                self.budget.count(number)
                for k in range(number):
                    sub = self._get(auxfmt, self._v(aux, struct.calcsize('<' + auxfmt)))
                    if len(sub) == 5:
                        _require(not sub[2] & 32768, 'Unsupported version record.')
                        indices.add(sub[2])
                    name = self._name(sub[-2])
                    if len(sub) == 5 or k == 0:
                        expected = sub[0] if len(sub) == 5 else row[4]
                        _require(_elf_hash(name) == expected, 'Bad version hash.')
                    _require(bool(sub[-1]) == (k + 1 < number), 'Bad version link.')
                    if sub[-1]:
                        _require(sub[-1] >= struct.calcsize('<' + auxfmt), 'Overlapping version entries.')
                    aux += sub[-1]
                _require(bool(row[-1]) == (j + 1 < count), 'Bad version list.')
                va += row[-1]
        if 0x6ffffff0 in t:
            pos = self._v(t[0x6ffffff0], self.n * 2)
            for i in range(self.n):
                _require(self._get('H', pos + i * 2)[0] & 32767 in indices, 'Unknown version index.')
            # Index 1 is a name without a version. A name with one is passed over if another version is wanted.
            self.certain = {(name, i) for name, i in self.certain if self._get('H', pos + i * 2)[0] == 1}
        self.certain = {name for name, _ in self.certain}

    def _relocations(self):
        t = self.tags
        _require(not ({17, 18, 19} & t.keys()), 'Unsupported REL table.')
        relative = t.get(0x6ffffff9, 0)
        _require(relative <= t.get(8, 0) // 24, 'Bad relative relocation count.')
        _require((20 in t) == (23 in t), 'Incomplete PLT relocation table.')
        if 9 in t:
            _require(t[9] == 24, 'Bad RELA entry size.')
        for addr, size in ((7, 8), (23, 2)):
            _require((addr in t) == (size in t), 'Incomplete relocation table.')
            if addr not in t:
                continue
            _require((t.get(9) == 24 if addr == 7 else t.get(20) == 7)
                     and t[size] % 24 == 0, 'Bad RELA table.')
            if not t[size]:
                continue
            self.budget.count(t[size] // 24)
            pos = self._v(t[addr], t[size])
            for p in range(pos, pos + t[size], 24):
                target, info, addend = self._get('QQq', p)
                i, kind = info >> 32, info & 0xffffffff
                _require(i < self.n, 'Bad relocation symbol.')
                if addr == 7 and p - pos < relative * 24:
                    _require(kind == 1027 and not i, 'Bad relative relocation.')
                if kind:
                    _require(kind in (257, 258, 259) or 1024 <= kind <= 1032, 'Unknown relocation type.')
                    width = {258: 4, 259: 2, 1024: 1, 1031: 16}.get(kind, 8)
                    _require(self._mapped(target, width), 'Bad relocation target.')
                if kind in (257, 1025, 1026) and i:
                    off, info, other, section = self._get('IBBH', self.base + i * 24)
                    if section == 0:
                        self.imports.add(self._name(off))
                if kind == 1024:
                    off, _, _, _, _, length = self._get('IBBHQQ', self.base + i * 24)
                    name = self._name(off)
                    _require(self.main and name and self._mapped(target, length), 'Bad copy relocation.')
                    self.candidates.add(name)
        if {35, 36, 37} & t.keys():
            _require({35, 36, 37} <= t.keys() and t[37] == 8 and t[35] % 8 == 0, 'Bad RELR table.')
            self.budget.count(t[35] // 8)
            pos = self._v(t[36], t[35])
            base = None
            for p in range(pos, pos + t[35], 8):
                value = self._get('Q', p)[0]
                if not value & 1:
                    _require(self._mapped(value, 8), 'Bad RELR target.')
                    base = value + 8
                else:
                    _require(base is not None, 'RELR bitmap has no base.')
                    bits = value >> 1
                    self.budget.count(bits.bit_count())
                    while bits:
                        _require(self._mapped(base + (bits.bit_length() - 1) * 8, 8), 'Bad RELR bitmap.')
                        bits ^= 1 << (bits.bit_length() - 1)
                    base += 63 * 8


def _cache_key(name):
    # glibc compares runs of digits numerically and after non-digits.
    parts = re.findall(rb'[0-9]+|[^0-9]', os.fsencode(name))
    _require(all(len(x) < 10 for x in parts), 'Ambiguous numeric cache key.')
    return tuple((1, len(x.lstrip(b'0')), x.lstrip(b'0')) if x.isdigit() else (0, x) for x in parts)


def _cache_entries(data, budget):
    _require(len(data) >= 48 and data[:20] == b'glibc-ld.so.cache1.1', 'Unknown loader cache format.')
    n, length, flags, ext = struct.unpack_from('<IIII', data, 20)
    _require(flags in (0, 2), 'Unsupported loader cache byte order.')
    budget.count(n)
    start = 48 + 24 * n
    end = _span(start, length, len(data)) + length
    if ext:
        _require(ext >= end and ext % 4 == 0, 'Bad cache extension offset.')
        magic, count = struct.unpack_from('<II', data, _span(ext, 8, len(data)))
        _require(magic == 0xeaa42174, 'Bad cache extension.')
        budget.count(count)
        _span(ext + 8, count * 16, len(data))
        for i in range(count):
            tag, _, offset, size = struct.unpack_from('<IIII', data, ext + 8 + 16 * i)
            _span(offset, size, len(data))
    previous = None
    entries = {}
    for i in range(n):
        flag, k, v, osver, caps = struct.unpack_from('<IIIIQ', data, 48 + 24 * i)
        _require(min(k, v) >= start, 'Bad loader cache string offset.')
        name, path = _string(data, k, end), _string(data, v, end)
        budget.strings -= len(name) + len(path) + 2
        _require(budget.strings >= 0 and name and '/' not in name and path.startswith('/'), 'Bad cache entry.')
        budget.count(len(name))
        key = _cache_key(name)
        _require(previous is None or previous >= key, 'Unsorted loader cache.')
        previous = key
        entries.setdefault(key, []).append((name, path, flag, caps))
    return entries


def _stat(path):
    try:
        return os.stat(path)
    except (FileNotFoundError, NotADirectoryError):
        return None


def _capable(path):
    # With file capabilities the loader starts in its safe mode, as for a setuid program.
    try:
        return bool(os.getxattr(path, 'security.capability'))
    except OSError as exc:
        if exc.errno in (errno.ENODATA, errno.ENOTSUP):
            return False
        raise


def _absolute(path):
    # Preserve .. after symlinks.
    path = os.fsdecode(path)
    _require(path and '\0' not in path, 'Bad file name.')
    return path if path.startswith('/') else os.path.join(os.getcwd(), path)


def _expand(value, origin):
    def token(match):
        _require(match[0] in ('$ORIGIN', '${ORIGIN}'), 'Unsupported path token.')
        return origin
    _require(len(value) <= 4096, 'Path list too long.')
    result = re.sub(r'\$(?:\{[^}]*\}|[a-zA-Z_0-9]*|$)', token, value)
    _require(len(result) <= 65536, 'Expanded path too long.')
    return result


def _fixed(path, what):
    # The loader completes other paths with the folder in which the program is started, and nobody knows that one here.
    _require(path.startswith('/'), f'{what} depends on the folder in which the program is started.')
    return path


def _paths(value, origin, env=False):
    if value is None or value == '':
        return ()
    parts = re.split('[:;]' if env else ':', value)
    _require(len(parts) <= 1024, 'Too many search directories.')
    if env:
        return tuple(_absolute(_expand(x, origin) or '.') for x in parts)
    return tuple(_fixed(_expand(x, origin), f'The library path {value!r}') for x in parts)


class _Search:
    def __init__(self):
        self.budget = _Budget()
        self.cache = None
        self.by_inode = {}
        self.alias = {}
        self.images = []
        self.files = []
        self.parents = []
        self.origins = []
        self.queue = []
        self.queued = set()

    def _read(self, path, st, main=False):
        key = st.st_dev, st.st_ino
        if key not in self.by_inode:
            data = self.budget.read(path, st)
            try:
                image = _Image(data, self.budget, main)
            except Unsure as exc:
                raise Unsure(f'{path}. {exc}') from exc
            self.by_inode[key] = image, hashlib.sha256(data).hexdigest()
        return self.by_inode[key]

    def _caps(self, directory, name):
        root = os.path.join(directory, 'glibc-hwcaps')
        if _stat(root) is None:
            return
        with os.scandir(root) as entries:
            for child in entries:
                self.budget.probe()
                path = os.path.join(child.path, name)
                _require(_stat(path) is None, f'Hardware-specific candidate at {path}.')

    def _directories(self, parent):
        requester = self.images[parent]
        if requester.runpath is None:
            i = parent
            while i is not None:
                image = self.images[i]
                if image.runpath is None:
                    yield from _paths(image.rpath, self.origins[i])
                i = self.parents[i]
        yield from self.folders
        yield from _paths(requester.runpath, self.origins[parent])
        yield None
        yield from _DEFAULT

    def _cached(self, name):
        if self.cache is None:
            st = _stat(_CACHE)
            self.cache = {} if st is None else _cache_entries(self.budget.read(_CACHE, st), self.budget)
        matches = self.cache.get(_cache_key(name), ())
        if matches:
            _require(len(matches) == 1, f'Multiple cache choices for {name}.')
            key, path, flags, caps = matches[0]
            _require(key == name and flags == 0xa03 and not caps and '/glibc-hwcaps/' not in path,
                     f'Unsupported cache choice for {name}.')
            self._caps(os.path.dirname(path), name)
            _require(_stat(path) is not None, f'Missing cached file {path}.')
            return path

    def _find(self, name, parent):
        if '/' in name:
            return name
        for directory in self._directories(parent):
            self.budget.probe()
            if directory is None:
                path = self._cached(name)
                if path:
                    return path
            else:
                self._caps(directory, name)
                path = os.path.join(directory, name)
                if _stat(path) is not None:
                    return path
        raise Unsure(f'Missing {name} needed by {self.files[parent].path}.')

    def _add(self, path, parent, why, requested=None, main=False):
        st = os.stat(path)
        if main:
            _require(not st.st_mode & (stat.S_ISUID | stat.S_ISGID) and not _capable(path), 'Unsupported privileged program.')
        image, digest = self._read(path, st, main)
        key = st.st_dev, st.st_ino
        if key in self.loaded:
            i = self.loaded[key]
        else:
            i = len(self.files)
            self.loaded[key] = i
            self.files.append(File(path, image.soname, digest, why))
            self.parents.append(parent)
            self.images.append(image)
            self.origins.append(os.path.dirname(os.path.realpath(path, strict=True) if main else path))
        for alias in (path, requested, image.soname):
            if alias:
                _require(self.alias.setdefault(alias, i) == i, f'Ambiguous library name {alias}.')
        return i

    def _enqueue(self, i):
        if i not in self.queued:
            self.queue.append(i)
            self.queued.add(i)

    def build(self, program, library, folders):
        st = _stat(_PRELOAD)
        _require(st is None or (stat.S_ISREG(st.st_mode) and st.st_size == 0), f'Cannot rule out preloads in {_PRELOAD}.')
        self.loaded = {}
        self._enqueue(self._add(program, None, 'the program', main=True))
        interp = self.images[0].interp
        _require(interp.startswith('/') and os.path.samefile(interp, _LOADER), f'Unsupported interpreter {interp}.')
        loader = self._add(interp, None, 'the loader (PT_INTERP)')
        _require(loader != 0, 'Program is its own interpreter.')
        if isinstance(folders, (str, bytes, os.PathLike)):
            folders = (folders,)
        self.folders = _paths(':'.join(os.fsdecode(x) for x in folders), self.origins[0], True)
        # The interpreter is already mapped. Its first NEEDED reference gives its scope position.
        for parent in self.queue:
            for raw in self.images[parent].needed:
                self.budget.probe()
                name = _expand(raw, self.origins[parent])
                if '/' in name:
                    _fixed(name, f'The library name {raw!r} in {self.files[parent].path}')
                if name in self.alias:
                    i = self.alias[name]
                else:
                    path = self._find(name, parent)
                    i = self._add(path, parent, 'NEEDED by ' + self.files[parent].path, name)
                self._enqueue(i)
        self._enqueue(loader)
        _require(not self.images[loader].needed, 'Interpreter has dependencies.')
        checked, digest = self._read(library, os.stat(library))
        files = tuple(self.files[i] for i in self.queue)
        images = tuple(self.images[i] for i in self.queue)
        expected = checked.soname or os.path.basename(library)
        matches = [i for i, img in enumerate(images) if img is checked]
        if not matches:
            matches = [i for i, f in enumerate(files) if (f.soname or os.path.basename(f.path)) == expected]
        if not matches and expected in self.alias:
            matches = [self.queue.index(self.alias[expected])]
        if len(matches) != 1 or not matches[0]:
            raise Unsure(f'{program} does not select a unique library for {library}.')
        index = matches[0]
        _require(files[index].sha256 == digest, f'Found {files[index].path} with different bytes from {library}.')
        return Order(files, images, index)


def order(program, library, folders=()):
    """Resolve the initial file scope for a normal glibc invocation."""
    try:
        return _Search().build(_absolute(program), _absolute(library), folders)
    except Unsure:
        raise
    except (OSError, ValueError, OverflowError, struct.error) as exc:
        raise Unsure(f'Cannot read {program} or its libraries for {library}. {exc}') from exc


def _decisions(order, names):
    index = order._index
    library = order._images[index]
    path = order.files[index].path
    if isinstance(names, str):
        names = (names,)
    for name in dict.fromkeys(names):
        _require(name in library.exports, f'{path} has no exported definition of {name}.')
        _require(name not in library.imports, f'{path} also looks up an undefined symbol named {name}.')
        if any(name in image.unique for image in order._images):
            # The process keeps one of them, by its name alone: the one that is looked up first. Files are not looked at in their order then: a later file can come first and find its own.
            fits = name in library.certain and not library.symbolic and not library.exports[name]
            for i, other in enumerate(order._images):
                _require(i == index or name not in other.candidates or fits and not other.symbolic,
                         f'{name} is a unique name, of which the process keeps only one, and {order.files[i].path} may look for its own first.')
        if library.symbolic:
            yield name, None, 'symbolic binding'
        elif library.exports[name]:
            yield name, None, 'protected visibility'
        else:
            first = next((i for i in range(index) if name in order._images[i].candidates), None)
            yield name, first, None


def taken(order, names):
    """Return only names that could be supplied by an earlier file."""
    return {name: order.files[i].path for name, i, why in _decisions(order, names) if i is not None}


def possible(order, name):
    """([the earlier files from one of which the loader takes `name`, in its order], may it also take the library's own one?). Versions are not compared: a file whose names have versions may be passed over, so the list goes on to the first file that is never passed over."""
    [(_, first, _)] = _decisions(order, [name])
    found = []
    for i in range(first, order._index) if first is not None else ():
        if name in order._images[i].candidates:
            found.append(order.files[i].path)
            if name in order._images[i].certain:
                return found, False
    return found, True


_LIMITS = ('This check cannot see LD_PRELOAD or the LD_LIBRARY_PATH used at run time.',
           'It cannot see later dlopen calls or later changes to these files.')


def lines(order, names):
    result = []
    path = order.files[order._index].path
    for name, i, reason in _decisions(order, names):
        if i is not None:
            result.append(f'{order.files[i].path} could supply {name} before {path}.')
        elif reason:
            result.append(f'{path} uses its own {name} because of {reason}.')
        else:
            result.append(f'{path} is first for {name}.')
    return result + list(_LIMITS)


def _cli(argv):
    if len(argv) < 3:
        print('Usage: python3 -I program.py PROGRAM LIBRARY NAME...', file=sys.stderr)
        return 2
    try:
        result = order(*argv[:2])
        report = lines(result, argv[2:])
        status = int(bool(taken(result, argv[2:])))
    except Unsure as exc:
        report = [f'Unsure. {exc}', *_LIMITS]
        status = 2
    for line in report:
        line = ''.join(c if c.isprintable() else ascii(c)[1:-1] for c in line)
        for i in range(0, len(line), 240):
            print(line[i:i + 240])
    return status


if __name__ == '__main__':
    sys.exit(_cli(sys.argv[1:]))
