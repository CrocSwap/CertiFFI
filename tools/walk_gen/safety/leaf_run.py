# SPDX-License-Identifier: Apache-2.0
"""A small interpreter for leaf functions, only to SEARCH for an example call. Nothing is trusted: Lean proves the call that it finds.
It reads the instruction words itself. It was compared with the processor on 209 real functions."""


class Unknown(Exception):
    pass


def _bits(w, low, n):
    return (w >> low) & ((1 << n) - 1)


def _signed(x, n):
    return x - (1 << n) if x >> (n - 1) else x


def _mask(n, imms, immr, size):
    length = ((n << 6) | (~imms & 63)).bit_length() - 1
    e = 1 << length
    s, r = imms & (e - 1), immr & (e - 1)
    one = (1 << (s + 1)) - 1
    one = ((one >> r) | (one << (e - r))) & ((1 << e) - 1)
    return sum(one << i for i in range(0, size, e)) & ((1 << size) - 1)


def _shift(x, kind, n, size):
    if kind == 0:
        return (x << n) % (1 << size)
    if kind == 1:
        return x >> n
    if kind == 2:
        return (_signed(x, size) >> n) % (1 << size)
    return ((x >> n) | (x << (size - n))) % (1 << size) if n else x


def _add(a, b, carry, size):
    total, top = a + b + carry, 1 << (size - 1)
    r = total % (1 << size)
    return r, (r >= top, r == 0, total >> size == 1, _signed(a, size) + _signed(b, size) + carry != _signed(r, size))


def _holds(cond, flags):
    n, z, c, v = flags
    yes = (z, c, n, v, c and not z, n == v, n == v and not z, True)[cond >> 1]
    return yes != bool(cond & 1 and cond != 15)


def run(words, regs, start, data, trace=None):
    """(bytes from `start` afterwards, the number of stores, x0). `regs`: {number: value}. `trace` collects the places of the accesses."""
    x, data, flags, i, stores = [0] * 32, bytearray(data), (False,) * 4, 0, 0
    for r, v in regs.items():
        x[r] = v % (1 << 64)

    def get(r, size=64):
        return 0 if r == 31 else x[r] % (1 << size)

    def put(r, v, size):
        if r != 31:
            x[r] = v % (1 << size)

    def access(load, r, at, size, signed_to=0):
        nonlocal stores
        at = at % (1 << 64) - start
        if not 0 <= at <= len(data) - size:
            raise Unknown("outside")
        if trace is not None:
            trace.append((load, at, size))
        if load:
            v = int.from_bytes(data[at:at + size], "little")
            put(r, _signed(v, 8 * size) if signed_to else v, signed_to or 64)
        else:
            data[at:at + size] = get(r, 8 * size).to_bytes(size, "little")
            stores += 1

    for _ in range(10000):
        if not 0 <= i < len(words):
            raise Unknown("the code leaves the function")
        w, at, i = words[i], i, i + 1
        size, d, n, m = 64 if w >> 31 else 32, _bits(w, 0, 5), _bits(w, 5, 5), _bits(w, 16, 5)
        op, op6 = _bits(w, 24, 5), _bits(w, 23, 6)
        if w == 0xD65F03C0:
            return bytes(data), stores, x[0]
        if w >> 26 == 5:
            i = at + _signed(_bits(w, 0, 26), 26)
        elif w >> 24 == 0x54:
            if _holds(_bits(w, 0, 4), flags):
                i = at + _signed(_bits(w, 5, 19), 19)
        elif _bits(w, 25, 6) == 0x1A:
            if (get(d, size) == 0) != bool(_bits(w, 24, 1)):
                i = at + _signed(_bits(w, 5, 19), 19)
        elif _bits(w, 25, 6) == 0x1B:
            if (get(d) >> (_bits(w, 31, 1) << 5 | _bits(w, 19, 5)) & 1) == _bits(w, 24, 1):
                i = at + _signed(_bits(w, 5, 14), 14)
        elif op == 0x11 or op == 0x0B and not _bits(w, 21, 1):
            if op == 0x11:
                if n == 31 or d == 31 and not _bits(w, 29, 1):
                    raise Unknown("the stack pointer")
                b = _bits(w, 10, 12) << 12 * _bits(w, 22, 1)
            else:
                b = _shift(get(m, size), _bits(w, 22, 2), _bits(w, 10, 6), size)
            sub = _bits(w, 30, 1)
            r, new = _add(get(n, size), b ^ ((1 << size) - 1) if sub else b, sub, size)
            put(d, r, size)
            flags = new if _bits(w, 29, 1) else flags
        elif op == 0x0B and _bits(w, 22, 2) == 0 and _bits(w, 10, 3) <= 4:       # add, sub with a part of a register, extended and shifted
            if n == 31 or d == 31 and not _bits(w, 29, 1):
                raise Unknown("the stack pointer")
            part, k, sub = 8 << _bits(w, 13, 2), _bits(w, 10, 3), _bits(w, 30, 1)
            b = get(m) % (1 << part)
            b = ((_signed(b, part) if _bits(w, 15, 1) else b) << k) % (1 << size)
            r, new = _add(get(n, size), b ^ ((1 << size) - 1) if sub else b, sub, size)
            put(d, r, size)
            flags = new if _bits(w, 29, 1) else flags
        elif _bits(w, 21, 8) == 0xD0 and not _bits(w, 10, 6):       # adc, sbc
            b = get(m, size)
            r, new = _add(get(n, size), b ^ ((1 << size) - 1) if _bits(w, 30, 1) else b, int(flags[2]), size)
            put(d, r, size)
            flags = new if _bits(w, 29, 1) else flags
        elif _bits(w, 21, 11) in (0x4DA, 0x4DE) and _bits(w, 10, 6) == 31:       # smulh, umulh
            a, b = get(n), get(m)
            put(d, (a * b if _bits(w, 23, 1) else _signed(a, 64) * _signed(b, 64)) >> 64, 64)
        elif op6 == 0x24 or op == 0x0A:
            kind = _bits(w, 29, 2)
            if op == 0x0A:
                b = _shift(get(m, size), _bits(w, 22, 2), _bits(w, 10, 6), size) ^ ((1 << size) - 1 if _bits(w, 21, 1) else 0)
            else:
                b = _mask(_bits(w, 22, 1), _bits(w, 10, 6), _bits(w, 16, 6), size)
                if d == 31 and kind != 3:
                    raise Unknown("the stack pointer")
            a = get(n, size)
            r = (a & b, a | b, a ^ b, a & b)[kind]
            put(d, r, size)
            if kind == 3:
                flags = r >> (size - 1) == 1, r == 0, False, False
        elif op6 == 0x25:
            kind, move, v = _bits(w, 29, 2), 16 * _bits(w, 21, 2), _bits(w, 5, 16)
            put(d, {0: ~(v << move), 2: v << move, 3: get(d, size) & ~(0xFFFF << move) | v << move}[kind], size)
        elif op6 == 0x26:
            kind, r, s, a = _bits(w, 29, 2), _bits(w, 16, 6), _bits(w, 10, 6), get(n, size)
            count, low = (s - r + 1, 0) if s >= r else (s + 1, size - r)
            v = (a >> r if s >= r else a) & ((1 << count) - 1)
            if kind == 1:
                put(d, get(d, size) & ~(((1 << count) - 1) << low) | v << low, size)
            else:
                put(d, (_signed(v, count) if kind == 0 else v) << low, size)
        elif op6 == 0x27:
            put(d, (get(n, size) << size | get(m, size)) >> _bits(w, 10, 6), size)
        elif _bits(w, 21, 10) == 0x3D2 or _bits(w, 21, 10) == 0x1D2:
            sub = _bits(w, 30, 1)
            b = m if _bits(w, 11, 1) else get(m, size)
            flags = _add(get(n, size), b ^ ((1 << size) - 1) if sub else b, sub, size)[1] if _holds(_bits(w, 12, 4), flags) else tuple(
                bool(_bits(w, k, 1)) for k in (3, 2, 1, 0))
        elif _bits(w, 21, 8) == 0xD4 and not _bits(w, 29, 1):
            v, other = get(m, size), (_bits(w, 30, 1), _bits(w, 10, 2))
            v = {(0, 0): v, (0, 1): v + 1, (1, 0): ~v, (1, 1): -v}[other]
            put(d, get(n, size) if _holds(_bits(w, 12, 4), flags) else v, size)
        elif _bits(w, 21, 10) == 0xD6 and 8 <= _bits(w, 10, 6) < 12:
            put(d, _shift(get(n, size), _bits(w, 10, 2), get(m, size) % size, size), size)
        elif _bits(w, 21, 10) == 0xD6 and _bits(w, 10, 6) in (2, 3):
            a, b, kind = get(n, size), get(m, size), _bits(w, 10, 1)
            if kind:
                a, b = _signed(a, size), _signed(b, size)
            put(d, 0 if b == 0 else abs(a) // abs(b) * (1 if (a < 0) == (b < 0) else -1), size)
        elif _bits(w, 16, 15) == 0x5AC0 and 1 <= _bits(w, 10, 6) < 4:
            k = 1 << _bits(w, 10, 6)
            raw = get(n, size).to_bytes(size // 8, "little")
            put(d, int.from_bytes(b"".join(raw[j:j + k][::-1] for j in range(0, len(raw), k)), "little"), size)
        elif op == 0x1B and _bits(w, 29, 2) == 0 and _bits(w, 21, 3) in (0, 1, 5):
            kind, a, b = _bits(w, 21, 3), get(n, size), get(m, size)
            if kind:
                a, b = get(n, 32), get(m, 32)
                a, b = (_signed(a, 32), _signed(b, 32)) if kind == 1 else (a, b)
            c = get(_bits(w, 10, 5), size)
            put(d, c - a * b if _bits(w, 15, 1) else c + a * b, size)
        elif _bits(w, 25, 5) == 0x14 and _bits(w, 23, 2) == 2 and _bits(w, 30, 2) in (0, 2) and n != 31:
            k = 8 if w >> 31 else 4
            place = get(n) + k * _signed(_bits(w, 15, 7), 7)
            for j, r in enumerate((d, _bits(w, 10, 5))):
                access(_bits(w, 22, 1), r, place + k * j, k)
        elif _bits(w, 27, 3) == 7 and not _bits(w, 25, 2) and n != 31:
            k, kind = 1 << _bits(w, 30, 2), _bits(w, 22, 2)
            if k == 8 and kind > 1 or k == 4 and kind == 3:
                raise Unknown(f"{w:#010x}")
            signed_to = {2: 64, 3: 32}.get(kind, 0)
            if _bits(w, 24, 1):
                place = get(n) + k * _bits(w, 10, 12)
            elif not _bits(w, 21, 1) and _bits(w, 10, 2) == 0:
                place = get(n) + _signed(_bits(w, 12, 9), 9)
            elif _bits(w, 21, 1) and _bits(w, 10, 2) == 2:
                o = _bits(w, 13, 3)
                b = get(m, 64 if o & 1 else 32)
                b = _signed(b, 32) if o == 6 else b
                place = get(n) + b * (k if _bits(w, 12, 1) else 1)
            else:
                raise Unknown(f"{w:#010x}")
            access(kind != 0, d, place, k, signed_to)
        elif w != 0xD503201F:
            raise Unknown(f"{w:#010x}")
    raise Unknown("too long")
