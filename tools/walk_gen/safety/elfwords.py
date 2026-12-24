# SPDX-License-Identifier: Apache-2.0
"""A second reader of the code bytes, for the acceptance step only.

`linked` reads the program file for the generator. If it read the wrong bytes, the certificate would be
true and speak of other code. This reader shares no code with it, and must not import it. It finds a
function by its symbol and takes the file bytes of the one loaded segment that holds all of it, where
`linked` starts from the sections. `accept.lean` compares both readings in the kernel.

Linux maps whole pages, so another segment on a page of the function can replace its code. `loader` works
out what each page holds in the end. This reader asks for more and needs no such model: each page of the
function belongs to one loaded segment only, and that segment is readable, executable and not writable.

A dynamic loader, or startup code that applies relocations, can change the code after it is mapped. Such files
are refused, too.

Both readers trust the symbol table for the address and the size.
"""
from hashlib import sha256
from pathlib import Path


def _number(data, at, size):
    if at < 0 or at + size > len(data):
        raise ValueError("second ELF reader: truncated file")
    return int.from_bytes(data[at:at + size], "little")


def _loads(data):
    """The loaded parts of the file, as (address, file offset, size in the file, size in memory, flags)."""
    at, size, count = _number(data, 32, 8), _number(data, 54, 2), _number(data, 56, 2)
    for entry in range(at, at + size * count, size):
        if _number(data, entry, 4) == 1:
            yield (_number(data, entry + 16, 8), _number(data, entry + 8, 8), _number(data, entry + 32, 8),
                   _number(data, entry + 40, 8), _number(data, entry + 4, 4))


def _alone(loads, name, address, size):
    """Refuse a function that shares a page with another loaded segment, or whose own cannot be read or run, or can be written."""
    for page in (4096, 16384, 65536):
        # Larger pages cannot map a segment whose address and file offset differ within a page.
        if page > 4096 and any(length and (start - offset) % page for start, offset, length, _, _ in loads):
            continue
        first, last = address // page, (address + size - 1) // page
        # A segment takes every page it touches. One without any bytes still takes the page it starts inside.
        owners = [flags for start, _, length, memory, flags in loads
                  if start // page <= last and -(-(start + max(length, memory)) // page) > first]
        if len(owners) != 1:
            raise ValueError(f"second ELF reader: {name} shares a {page}-byte page with another load segment" +
                             (". Link with -z max-page-size=65536" if page > 4096 else ""))
        if owners[0] & 7 != 5:
            raise ValueError(f"second ELF reader: the load segment of {name} must be readable and executable, and not writable")


def _finished(data):
    """Refuse a file whose code may still be changed after it is mapped."""
    at, size, count = _number(data, 32, 8), _number(data, 54, 2), _number(data, 56, 2)
    if any(_number(data, entry, 4) in (2, 3) for entry in range(at, at + size * count, size)):  # DYNAMIC, INTERP
        raise ValueError("second ELF reader: this program is linked dynamically or as PIE, so its code or its "
                         "address can still change when it is loaded. Link it with -static and -no-pie")
    at, size, count = _number(data, 40, 8), _number(data, 58, 2), _number(data, 60, 2)
    for section in range(at, at + size * count, size):
        # RELA, REL and RELR. Entries are harmless only if they name a section without code.
        if _number(data, section + 4, 4) in (4, 9, 19) and _number(data, section + 32, 8):
            target = _number(data, section + 44, 4)
            if not 0 < target < count or _number(data, at + size * target + 8, 8) & 4:
                raise ValueError("second ELF reader: this program file still has relocations for its code, so the code "
                                 "may not be final. Link the program completely, and without --emit-relocs")


def _functions(data, wanted):
    """(name, address, size) for every defined function symbol with a wanted name."""
    at, size, count = _number(data, 40, 8), _number(data, 58, 2), _number(data, 60, 2)
    for section in range(at, at + size * count, size):
        if _number(data, section + 4, 4) != 2:
            continue
        start, length = _number(data, section + 24, 8), _number(data, section + 32, 8)
        strings = _number(data, at + size * _number(data, section + 40, 4) + 24, 8)
        for symbol in range(start, start + length, 24):
            if _number(data, symbol + 4, 1) % 16 != 2 or _number(data, symbol + 6, 2) == 0:
                continue
            name = strings + _number(data, symbol, 4)
            text = data[name:data.index(b"\0", name)]
            if text in wanted:
                yield text.decode(), _number(data, symbol + 8, 8), _number(data, symbol + 16, 8)


def read(path, names):
    """The digest of the file and {name: (address, words)} from one reading of it."""
    data = Path(path).read_bytes()
    if data[:6] != b"\x7fELF\x02\x01":
        raise ValueError("second ELF reader: expected little-endian ELF64")
    _finished(data)
    found, loads = {}, list(_loads(data))
    for name, address, size in _functions(data, {name.encode() for name in names}):
        if name in found:
            raise ValueError(f"second ELF reader: two functions named {name}")
        parts = [offset + address - start for start, offset, length, _, _ in loads
                 if start <= address and address + size <= start + length]
        if len(parts) != 1 or size == 0 or size % 4:
            raise ValueError(f"second ELF reader: no single loaded extent for {name}")
        _alone(loads, name, address, size)
        found[name] = address, [_number(data, parts[0] + i, 4) for i in range(0, size, 4)]
    if found.keys() != set(names):
        raise ValueError(f"second ELF reader: missing {sorted(set(names) - found.keys())}")
    return sha256(data).hexdigest(), found
