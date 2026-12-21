/* SPDX-License-Identifier: Apache-2.0 */
/* D2902/D2915: Constant-time secp256k1 scalar arithmetic (mod n).
 * All 9 straight-line functions have 0 conditional branches and 0 NZCV spills.
 * ct_sc_inv uses a compact straight-line sliding-window addition chain (<=384B stack,
 * 0 conditional branches; calls ct_sc_sqr_n and ct_sc_mul).
 * ct_sc_from_bytes reduces any 32-byte BE input modulo n into [0, n-1] and returns
 * overflow in {0, 1}.
 */
#include "ct_kernel.h"

/* n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141 */
#define SC_N0 0xBFD25E8CD0364141ULL
#define SC_N1 0xBAAEDCE6AF48A03BULL
#define SC_N2 0xFFFFFFFFFFFFFFFEULL
#define SC_N3 0xFFFFFFFFFFFFFFFFULL

/* C = 2^256 - n = 0x14551231950B75FC4402DA1732FC9BEBF (3 limbs, c2 = 1) */
#define SC_C0 0x402DA1732FC9BEBFULL
#define SC_C1 0x4551231950B75FC4ULL
#define SC_C2 0x0000000000000001ULL

/* floor(n / 2) = 0x7FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF5D576E7357A4501DDFE92F46681B20A0 */
#define SC_H0 0xDFE92F46681B20A0ULL
#define SC_H1 0x5D576E7357A4501DULL
#define SC_H2 0xFFFFFFFFFFFFFFFFULL
#define SC_H3 0x7FFFFFFFFFFFFFFFULL

typedef unsigned __int128 u128;

static inline uint64_t ct_u64_is_zero(uint64_t x) {
    return (uint64_t)((~(x | (0ULL - x))) >> 63);
}

static inline uint64_t ct_be64_load(const uint8_t *p) {
    return ((uint64_t)p[0] << 56) | ((uint64_t)p[1] << 48) |
           ((uint64_t)p[2] << 40) | ((uint64_t)p[3] << 32) |
           ((uint64_t)p[4] << 24) | ((uint64_t)p[5] << 16) |
           ((uint64_t)p[6] << 8)  | ((uint64_t)p[7]);
}

static inline void ct_be64_store(uint8_t *p, uint64_t v) {
    p[0] = (uint8_t)(v >> 56);
    p[1] = (uint8_t)(v >> 48);
    p[2] = (uint8_t)(v >> 40);
    p[3] = (uint8_t)(v >> 32);
    p[4] = (uint8_t)(v >> 24);
    p[5] = (uint8_t)(v >> 16);
    p[6] = (uint8_t)(v >> 8);
    p[7] = (uint8_t)(v);
}

/* Subtract n if r >= n; return 1 iff r >= n. */
static inline uint64_t sc_cond_sub_n(uint64_t *r0, uint64_t *r1, uint64_t *r2, uint64_t *r3) {
    u128 d0 = (u128)(*r0) - SC_N0;
    uint64_t bw = (uint64_t)(d0 >> 127);
    u128 d1 = (u128)(*r1) - SC_N1 - bw; bw = (uint64_t)(d1 >> 127);
    u128 d2 = (u128)(*r2) - SC_N2 - bw; bw = (uint64_t)(d2 >> 127);
    u128 d3 = (u128)(*r3) - SC_N3 - bw; bw = (uint64_t)(d3 >> 127);
    /* bw == 0 iff r >= n */
    uint64_t ge = 1ULL - bw;
    uint64_t mask = 0ULL - ge;
    *r0 = (*r0 & ~mask) | ((uint64_t)d0 & mask);
    *r1 = (*r1 & ~mask) | ((uint64_t)d1 & mask);
    *r2 = (*r2 & ~mask) | ((uint64_t)d2 & mask);
    *r3 = (*r3 & ~mask) | ((uint64_t)d3 & mask);
    return ge;
}

CT_NOINLINE void ct_sc_cmov(sc_t *r, const sc_t *a, uint64_t flag) {
    uint64_t mask = 0ULL - (flag & 1ULL);
    uint64_t r0 = r->d[0], r1 = r->d[1], r2 = r->d[2], r3 = r->d[3];
    uint64_t a0 = a->d[0], a1 = a->d[1], a2 = a->d[2], a3 = a->d[3];
    r->d[0] = (r0 & ~mask) | (a0 & mask);
    r->d[1] = (r1 & ~mask) | (a1 & mask);
    r->d[2] = (r2 & ~mask) | (a2 & mask);
    r->d[3] = (r3 & ~mask) | (a3 & mask);
}

CT_NOINLINE uint64_t ct_sc_is_zero(const sc_t *a) {
    return ct_u64_is_zero(a->d[0] | a->d[1] | a->d[2] | a->d[3]);
}

CT_NOINLINE uint64_t ct_sc_is_canonical(const sc_t *a) {
    u128 d0 = (u128)a->d[0] - SC_N0;
    uint64_t bw = (uint64_t)(d0 >> 127);
    u128 d1 = (u128)a->d[1] - SC_N1 - bw; bw = (uint64_t)(d1 >> 127);
    u128 d2 = (u128)a->d[2] - SC_N2 - bw; bw = (uint64_t)(d2 >> 127);
    u128 d3 = (u128)a->d[3] - SC_N3 - bw; bw = (uint64_t)(d3 >> 127);
    return bw; /* 1 iff a < n */
}

CT_NOINLINE uint64_t ct_sc_is_high(const sc_t *a) {
    /* Return 1 iff a > floor(n/2) (i.e. floor(n/2) - a borrows). */
    u128 d0 = (u128)SC_H0 - a->d[0];
    uint64_t bw = (uint64_t)(d0 >> 127);
    u128 d1 = (u128)SC_H1 - a->d[1] - bw; bw = (uint64_t)(d1 >> 127);
    u128 d2 = (u128)SC_H2 - a->d[2] - bw; bw = (uint64_t)(d2 >> 127);
    u128 d3 = (u128)SC_H3 - a->d[3] - bw; bw = (uint64_t)(d3 >> 127);
    return bw;
}

CT_NOINLINE void ct_sc_neg(sc_t *r, const sc_t *a) {
    uint64_t a0 = a->d[0], a1 = a->d[1], a2 = a->d[2], a3 = a->d[3];
    uint64_t nz = 1ULL - ct_u64_is_zero(a0 | a1 | a2 | a3);
    uint64_t mask = 0ULL - nz;
    u128 d0 = (u128)SC_N0 - a0;
    uint64_t bw = (uint64_t)(d0 >> 127);
    u128 d1 = (u128)SC_N1 - a1 - bw; bw = (uint64_t)(d1 >> 127);
    u128 d2 = (u128)SC_N2 - a2 - bw; bw = (uint64_t)(d2 >> 127);
    u128 d3 = (u128)SC_N3 - a3 - bw;
    r->d[0] = (uint64_t)d0 & mask;
    r->d[1] = (uint64_t)d1 & mask;
    r->d[2] = (uint64_t)d2 & mask;
    r->d[3] = (uint64_t)d3 & mask;
}

CT_NOINLINE void ct_sc_add(sc_t *r, const sc_t *a, const sc_t *b) {
    u128 s0 = (u128)a->d[0] + b->d[0];
    u128 s1 = (u128)a->d[1] + b->d[1] + (uint64_t)(s0 >> 64);
    u128 s2 = (u128)a->d[2] + b->d[2] + (uint64_t)(s1 >> 64);
    u128 s3 = (u128)a->d[3] + b->d[3] + (uint64_t)(s2 >> 64);
    uint64_t carry = (uint64_t)(s3 >> 64);
    uint64_t mask = 0ULL - carry;
    /* If carry == 1, add C = 2^256 - n (a+b < 2n < 2^257 => no second overflow). */
    u128 u0 = (u128)(uint64_t)s0 + (SC_C0 & mask);
    u128 u1 = (u128)(uint64_t)s1 + (SC_C1 & mask) + (uint64_t)(u0 >> 64);
    u128 u2 = (u128)(uint64_t)s2 + (SC_C2 & mask) + (uint64_t)(u1 >> 64);
    u128 u3 = (u128)(uint64_t)s3 + (uint64_t)(u2 >> 64);
    uint64_t r0 = (uint64_t)u0, r1 = (uint64_t)u1, r2 = (uint64_t)u2, r3 = (uint64_t)u3;
    sc_cond_sub_n(&r0, &r1, &r2, &r3);
    r->d[0] = r0; r->d[1] = r1; r->d[2] = r2; r->d[3] = r3;
}

/* Column accumulator helpers (192-bit (c0, c1, c2) accumulator):
 * Keeps carry propagation in GPRs so clang never spills NZCV and emits
 * zero conditional branches.
 */
#define MULADD(a, b) do { \
    u128 _p = (u128)(a) * (b); \
    uint64_t _lo = (uint64_t)_p; \
    uint64_t _hi = (uint64_t)(_p >> 64); \
    c0 += _lo; \
    uint64_t _k0 = (c0 < _lo); \
    _hi += _k0; \
    uint64_t _k1 = (_hi < _k0); \
    c1 += _hi; \
    c2 += _k1 + (c1 < _hi); \
} while (0)

#define SUMADD(a) do { \
    uint64_t _v = (a); \
    c0 += _v; \
    uint64_t _k0 = (c0 < _v); \
    c1 += _k0; \
    c2 += (c1 < _k0); \
} while (0)

#define EXTRACT(out) do { \
    (out) = c0; \
    c0 = c1; \
    c1 = c2; \
    c2 = 0; \
} while (0)

CT_NOINLINE void ct_sc_mul(sc_t *r, const sc_t *a, const sc_t *b) {
    uint64_t a0 = a->d[0], a1 = a->d[1], a2 = a->d[2], a3 = a->d[3];
    uint64_t b0 = b->d[0], b1 = b->d[1], b2 = b->d[2], b3 = b->d[3];
    uint64_t l0, l1, l2, l3, l4, l5, l6, l7;
    uint64_t c0 = 0, c1 = 0, c2 = 0;

    /* 4x4 schoolbook product -> 512-bit (l0..l7) */
    MULADD(a0, b0);
    EXTRACT(l0);
    MULADD(a0, b1); MULADD(a1, b0);
    EXTRACT(l1);
    MULADD(a0, b2); MULADD(a1, b1); MULADD(a2, b0);
    EXTRACT(l2);
    MULADD(a0, b3); MULADD(a1, b2); MULADD(a2, b1); MULADD(a3, b0);
    EXTRACT(l3);
    MULADD(a1, b3); MULADD(a2, b2); MULADD(a3, b1);
    EXTRACT(l4);
    MULADD(a2, b3); MULADD(a3, b2);
    EXTRACT(l5);
    MULADD(a3, b3);
    EXTRACT(l6);
    l7 = c0;

    /* Pass 1: p[0..6] = l[0..3] + l[4..7] * C (C = SC_C0 + SC_C1*2^64 + 1*2^128) */
    uint64_t p0, p1, p2, p3, p4, p5, p6;
    c0 = l0; c1 = 0; c2 = 0;
    MULADD(l4, SC_C0);
    EXTRACT(p0);
    SUMADD(l1); MULADD(l4, SC_C1); MULADD(l5, SC_C0);
    EXTRACT(p1);
    SUMADD(l2); SUMADD(l4); MULADD(l5, SC_C1); MULADD(l6, SC_C0);
    EXTRACT(p2);
    SUMADD(l3); SUMADD(l5); MULADD(l6, SC_C1); MULADD(l7, SC_C0);
    EXTRACT(p3);
    SUMADD(l6); MULADD(l7, SC_C1);
    EXTRACT(p4);
    SUMADD(l7);
    EXTRACT(p5);
    p6 = c0;

    /* Pass 2: q[0..4] = p[0..3] + p[4..6] * C (p[4..6] < 2^130 => q[4] <= 8) */
    uint64_t q0, q1, q2, q3, q4;
    c0 = p0; c1 = 0; c2 = 0;
    MULADD(p4, SC_C0);
    EXTRACT(q0);
    SUMADD(p1); MULADD(p4, SC_C1); MULADD(p5, SC_C0);
    EXTRACT(q1);
    SUMADD(p2); SUMADD(p4); MULADD(p5, SC_C1); MULADD(p6, SC_C0);
    EXTRACT(q2);
    SUMADD(p3); SUMADD(p5); MULADD(p6, SC_C1);
    EXTRACT(q3);
    SUMADD(p6);
    q4 = c0;

    /* Pass 3: r = q[0..3] + q[4] * C */
    u128 acc;
    acc = (u128)q0 + (u128)q4 * SC_C0;
    uint64_t r0 = (uint64_t)acc;
    acc = (acc >> 64) + q1 + (u128)q4 * SC_C1;
    uint64_t r1 = (uint64_t)acc;
    acc = (acc >> 64) + q2 + (u128)q4;
    uint64_t r2 = (uint64_t)acc;
    acc = (acc >> 64) + q3;
    uint64_t r3 = (uint64_t)acc;
    uint64_t c3 = (uint64_t)(acc >> 64); /* c3 in {0, 1} */
    uint64_t mask = 0ULL - c3;

    acc = (u128)r0 + (SC_C0 & mask); r0 = (uint64_t)acc;
    acc = (acc >> 64) + r1 + (SC_C1 & mask); r1 = (uint64_t)acc;
    acc = (acc >> 64) + r2 + (SC_C2 & mask); r2 = (uint64_t)acc;
    acc = (acc >> 64) + r3; r3 = (uint64_t)acc;

    sc_cond_sub_n(&r0, &r1, &r2, &r3);
    sc_cond_sub_n(&r0, &r1, &r2, &r3);
    r->d[0] = r0; r->d[1] = r1; r->d[2] = r2; r->d[3] = r3;
}

#undef MULADD
#undef SUMADD
#undef EXTRACT

CT_NOINLINE void ct_sc_sqr_n(sc_t *r, const sc_t *a, uint32_t n) {
    sc_t tmp = *a;
    for (uint32_t i = 0; i < n; i++) {
        ct_sc_mul(&tmp, &tmp, &tmp);
    }
    *r = tmp;
}

/* Fermat inversion x^(n-2) mod n via compact straight-line sliding-window addition chain.
 * Zero conditional branches inside ct_sc_inv; stack <= 384 B.
 * High 127 bits of n-2: (2^127 - 1).
 * Low 129 bits of n-2: 0 || 0xBAAEDCE6AF48A03BBFD25E8CD036413F (26 fixed window steps).
 */
CT_NOINLINE void ct_sc_inv(sc_t *r, const sc_t *x) {
    sc_t p[8]; /* p[i] = x^(2*i + 1) for i = 0..7 */
    sc_t t, u, v;

    p[0] = *x;
    ct_sc_mul(&t, &p[0], &p[0]);   /* t = x^2 */
    ct_sc_mul(&p[1], &p[0], &t);   /* x^3 */
    ct_sc_mul(&p[2], &p[1], &t);   /* x^5 */
    ct_sc_mul(&p[3], &p[2], &t);   /* x^7 */
    ct_sc_mul(&p[4], &p[3], &t);   /* x^9 */
    ct_sc_mul(&p[5], &p[4], &t);   /* x^11 */
    ct_sc_mul(&p[6], &p[5], &t);   /* x^13 */
    ct_sc_mul(&p[7], &p[6], &t);   /* x^15 */

    /* High 127 bits: x^(2^127 - 1) */
    ct_sc_sqr_n(&t, &p[1], 1);  ct_sc_mul(&t, &t, &p[0]); /* t = 2^3 - 1 */
    ct_sc_sqr_n(&u, &t, 3);     ct_sc_mul(&u, &u, &t);    /* u = 2^6 - 1 */
    ct_sc_sqr_n(&t, &u, 2);     ct_sc_mul(&t, &t, &p[1]); /* t = 2^8 - 1 */
    ct_sc_sqr_n(&v, &t, 6);     ct_sc_mul(&u, &v, &u);    /* u = 2^14 - 1 */
    ct_sc_sqr_n(&v, &u, 14);    ct_sc_mul(&v, &v, &u);    /* v = 2^28 - 1 */
    ct_sc_sqr_n(&t, &v, 28);    ct_sc_mul(&t, &t, &v);    /* t = 2^56 - 1 */
    ct_sc_sqr_n(&v, &t, 56);    ct_sc_mul(&v, &v, &t);    /* v = 2^112 - 1 */
    ct_sc_sqr_n(&t, &v, 14);    ct_sc_mul(&t, &t, &u);    /* t = 2^126 - 1 */
    ct_sc_sqr_n(&t, &t, 1);     ct_sc_mul(&t, &t, &p[0]); /* t = 2^127 - 1 */

    /* Low 129 bits of n-2 (26 fixed sliding-window steps, 0 branches) */
    ct_sc_sqr_n(&t, &t,  5); ct_sc_mul(&t, &t, &p[5]); /* x^11 */
    ct_sc_sqr_n(&t, &t,  3); ct_sc_mul(&t, &t, &p[2]); /* x^5  */
    ct_sc_sqr_n(&t, &t,  4); ct_sc_mul(&t, &t, &p[2]); /* x^5  */
    ct_sc_sqr_n(&t, &t,  4); ct_sc_mul(&t, &t, &p[3]); /* x^7  */
    ct_sc_sqr_n(&t, &t,  5); ct_sc_mul(&t, &t, &p[6]); /* x^13 */
    ct_sc_sqr_n(&t, &t,  2); ct_sc_mul(&t, &t, &p[1]); /* x^3  */
    ct_sc_sqr_n(&t, &t,  5); ct_sc_mul(&t, &t, &p[3]); /* x^7  */
    ct_sc_sqr_n(&t, &t,  6); ct_sc_mul(&t, &t, &p[6]); /* x^13 */
    ct_sc_sqr_n(&t, &t,  5); ct_sc_mul(&t, &t, &p[5]); /* x^11 */
    ct_sc_sqr_n(&t, &t,  4); ct_sc_mul(&t, &t, &p[6]); /* x^13 */
    ct_sc_sqr_n(&t, &t,  3); ct_sc_mul(&t, &t, &p[0]); /* x^1  */
    ct_sc_sqr_n(&t, &t,  6); ct_sc_mul(&t, &t, &p[2]); /* x^5  */
    ct_sc_sqr_n(&t, &t, 10); ct_sc_mul(&t, &t, &p[3]); /* x^7  */
    ct_sc_sqr_n(&t, &t,  4); ct_sc_mul(&t, &t, &p[3]); /* x^7  */
    ct_sc_sqr_n(&t, &t,  5); ct_sc_mul(&t, &t, &p[7]); /* x^15 */
    ct_sc_sqr_n(&t, &t,  4); ct_sc_mul(&t, &t, &p[7]); /* x^15 */
    ct_sc_sqr_n(&t, &t,  5); ct_sc_mul(&t, &t, &p[4]); /* x^9  */
    ct_sc_sqr_n(&t, &t,  6); ct_sc_mul(&t, &t, &p[5]); /* x^11 */
    ct_sc_sqr_n(&t, &t,  4); ct_sc_mul(&t, &t, &p[6]); /* x^13 */
    ct_sc_sqr_n(&t, &t,  5); ct_sc_mul(&t, &t, &p[1]); /* x^3  */
    ct_sc_sqr_n(&t, &t,  6); ct_sc_mul(&t, &t, &p[6]); /* x^13 */
    ct_sc_sqr_n(&t, &t, 10); ct_sc_mul(&t, &t, &p[6]); /* x^13 */
    ct_sc_sqr_n(&t, &t,  4); ct_sc_mul(&t, &t, &p[4]); /* x^9  */
    ct_sc_sqr_n(&t, &t,  9); ct_sc_mul(&t, &t, &p[4]); /* x^9  */
    ct_sc_sqr_n(&t, &t,  4); ct_sc_mul(&t, &t, &p[7]); /* x^15 */
    ct_sc_sqr_n(&t, &t,  1); ct_sc_mul(&t, &t, &p[0]); /* x^1  */

    *r = t;
}

CT_NOINLINE uint64_t ct_sc_from_bytes(sc_t *r, const uint8_t in[32]) {
    uint64_t r3 = ct_be64_load(in + 0);
    uint64_t r2 = ct_be64_load(in + 8);
    uint64_t r1 = ct_be64_load(in + 16);
    uint64_t r0 = ct_be64_load(in + 24);
    uint64_t ov = sc_cond_sub_n(&r0, &r1, &r2, &r3);
    r->d[0] = r0; r->d[1] = r1; r->d[2] = r2; r->d[3] = r3;
    return ov;
}

CT_NOINLINE void ct_sc_to_bytes(uint8_t out[32], const sc_t *a) {
    uint64_t r0 = a->d[0], r1 = a->d[1], r2 = a->d[2], r3 = a->d[3];
    sc_cond_sub_n(&r0, &r1, &r2, &r3);
    ct_be64_store(out + 0,  r3);
    ct_be64_store(out + 8,  r2);
    ct_be64_store(out + 16, r1);
    ct_be64_store(out + 24, r0);
}
