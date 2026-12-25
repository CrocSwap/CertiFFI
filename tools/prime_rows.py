#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Make the prime certificates of CTKernel/ECDSA/Facts/Primes.lean from p and n of secp256k1 alone.

usage: prime_rows.py            print the list of small primes, `tableP` and `tableN` as Lean text
       prime_rows.py --check    compare them with Primes.lean; exit 1 if they differ

Input: only the two numbers below, which SEC 2 defines. No table of factors is read. For each prime q above 1000
the program factors q-1 (trial division, then the elliptic curve method with fixed seeds) and searches the
smallest primitive root. Nothing here has to be trusted: Lean's kernel checks every row again.
"""
import functools, math, pathlib, random, sys

P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SMALL = 1000                      # primes below are checked by trial in Lean


def primes_to(m):
    s = bytearray([1]) * (m + 1); s[:2] = b"\0\0"
    for i in range(2, math.isqrt(m) + 1):
        if s[i]: s[i*i::i] = bytes(len(range(i*i, m + 1, i)))
    return [i for i in range(m + 1) if s[i]]


TRIAL = primes_to(20000)


def probable_prime(n):
    """Miller-Rabin with 24 fixed bases. A wrong answer would only make Lean refuse the row."""
    if n < 2: return False
    for q in TRIAL[:24]:
        if n % q == 0: return n == q
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in TRIAL[:24]:
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True


D = 210


@functools.cache
def pairs(b1, b2):
    """For stage 2: k -> the j with k*D+j or k*D-j prime, for the primes in (b1, b2]."""
    out = {}
    for r in primes_to(b2):
        if r > b1: k = (r + D // 2) // D; out.setdefault(k, set()).add(abs(r - k * D))
    return out


def ecm_curve(n, sigma, b1, b2, ps):
    """One Montgomery curve (Suyama's choice of point), two stages. Returns gcd > 1 or 1."""
    u = (sigma * sigma - 5) % n; v = 4 * sigma % n
    x, z = pow(u, 3, n), pow(v, 3, n)
    bottom = 4 * x * v % n
    g = math.gcd(bottom * 4, n)
    if g > 1: return g
    a24 = pow(v - u, 3, n) * (3 * u + v) % n * pow(bottom * 4, -1, n) % n   # (A+2)/4

    def dbl(x, z):
        s = (x + z) * (x + z) % n; d = (x - z) * (x - z) % n; t = s - d
        return s * d % n, t * (d + a24 * t) % n

    def add(p, q, r):             # p + q when p - q = r
        a = (p[0] - p[1]) * (q[0] + q[1]) % n; b = (p[0] + p[1]) * (q[0] - q[1]) % n
        return r[1] * (a + b) * (a + b) % n, r[0] * (a - b) * (a - b) % n

    def mul(k, p):
        if k == 1: return p
        a, b = p, dbl(*p)
        for c in bin(k)[3:]:
            if c == "1": a, b = add(a, b, p), dbl(*b)
            else: a, b = dbl(*a), add(a, b, p)
        return a

    q = (x, z)
    for r in ps:
        if r > b1: break
        q = mul(r ** int(math.log(b1, r)), q)
    g = math.gcd(q[1], n)
    if g > 1: return g
    # stage 2: a prime r in (b1, b2] is k*D ± j, and r*Q = O makes x(k*D*Q) = x(j*Q)
    base = {j: mul(j, q) for j in range(1, D // 2) if math.gcd(j, D) == 1}
    k = b1 // D; step = mul(D, q)
    cur, nxt = mul(k, step), mul(k + 1, step)
    acc = 1; ks = pairs(b1, b2); top = max(ks)
    while k <= top:
        X, Z = cur
        for j in ks.get(k, ()):
            bx, bz = base[j]
            acc = acc * (X * bz - bx * Z) % n
        cur, nxt = nxt, add(nxt, step, cur); k += 1
    return math.gcd(acc, n)


def split(n):
    """A proper factor of the composite n (no factor below 20000)."""
    r = math.isqrt(n)
    if r * r == n: return r
    rng = random.Random(1)
    for b1, curves in ((500, 20), (2000, 40), (11000, 400), (50000, 1500)):
        ps = [q for q in TRIAL if q <= b1] if b1 <= 20000 else primes_to(b1)
        for _ in range(curves):
            g = ecm_curve(n, rng.randrange(6, 2**31), b1, 80 * b1, ps)
            if 1 < g < n: return g
    raise SystemExit(f"no factor found: {n}")


def factor(n):
    out = []
    for q in TRIAL:
        while n % q == 0: out.append(q); n //= q
    todo = [n] if n > 1 else []
    while todo:
        m = todo.pop()
        if probable_prime(m): out.append(m)
        else: g = split(m); todo += [g, m // g]
    return sorted(out)


def rows(q, known, small):
    """Rows for q, factors first."""
    if q in known: return []
    if q < SMALL: small.add(q); return []
    fs = factor(q - 1); out = []
    for f in dict.fromkeys(fs): out += rows(f, known, small)
    g = next(g for g in range(2, q) if all(pow(g, (q - 1) // f, q) != 1 for f in set(fs)))
    known.add(q)
    return out + [(q, g, fs)]


def lean(name, rs, top):
    show = lambda r: f"  ({top if r is rs[-1] else r[0]}, {r[1]}, [{','.join(map(str, r[2]))}])"
    return f"def {name} : List (Nat × Nat × List Nat) := [\n" + ",\n".join(map(show, rs)) + "]\n"


def text():
    small = set(); a = rows(P, set(), small); b = rows(N, set(), small)
    return "[" + ",".join(map(str, sorted(small))) + "]", lean("tableP", a, "P") + "\n" + lean("tableN", b, "N")


def main():
    small, tables = text()
    if sys.argv[1:] == ["--check"]:
        f = pathlib.Path(__file__).parent.parent / "CertiFFI/Programs/Signer/Function/CTKernel/ECDSA/Facts/Primes.lean"
        same = tables in f.read_text() and small in f.read_text()
        print("same as Primes.lean" if same else "DIFFERENT from Primes.lean"); return 0 if same else 1
    print("-- small:", small + "\n\n" + tables, end=""); return 0


if __name__ == "__main__":
    sys.exit(main())
