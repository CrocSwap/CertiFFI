# SPDX-License-Identifier: Apache-2.0
"""A second reader of the code bytes, for the acceptance step only.

`linked` reads the program file for the generator. If it read the wrong bytes, the certificate would be
true and speak of other code. This reader shares no code with it, and must not import it. It finds a
function by its symbol and takes the file bytes of the one loaded segment that holds all of it, where
`linked` starts from the sections. `accept.lean` compares both readings in the kernel.

Both readers trust the symbol table for the address and the size. Segments that overlap in part, page
rounding and permissions are checked only by `linked` and `loader`.
"""
from hashlib import sha256
from pathlib import Path


def _number(data, at, size):
    if at < 0 or at + size > len(data):
        raise ValueError("second ELF reader: truncated file")
    return int.from_bytes(data[at:at + size], "little")


def _loads(data):
    """The loaded parts of the file, as (address, file offset, size)."""
    at, size, count = _number(data, 32, 8), _number(data, 54, 2), _number(data, 56, 2)
    for entry in range(at, at + size * count, size):
        if _number(data, entry, 4) == 1:
            yield _number(data, entry + 16, 8), _number(data, entry + 8, 8), _number(data, entry + 32, 8)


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
    found = {}
    for name, address, size in _functions(data, {name.encode() for name in names}):
        if name in found:
            raise ValueError(f"second ELF reader: two functions named {name}")
        parts = [offset + address - start for start, offset, length in _loads(data)
                 if start <= address and address + size <= start + length]
        if len(parts) != 1 or size == 0 or size % 4:
            raise ValueError(f"second ELF reader: no single loaded extent for {name}")
        found[name] = address, [_number(data, parts[0] + i, 4) for i in range(0, size, 4)]
    if found.keys() != set(names):
        raise ValueError(f"second ELF reader: missing {sorted(set(names) - found.keys())}")
    return sha256(data).hexdigest(), found
