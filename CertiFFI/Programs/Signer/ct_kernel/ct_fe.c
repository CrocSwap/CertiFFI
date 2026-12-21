/* SPDX-License-Identifier: Apache-2.0 */
/* D2902: Constant-time secp256k1 field arithmetic (mod p = 2^256 - 2^32 - 977). */
#include "ct_kernel.h"

/* p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F */
#define FE_P0 0xFFFFFFFEFFFFFC2FULL
#define FE_P1 0xFFFFFFFFFFFFFFFFULL
#define FE_P2 0xFFFFFFFFFFFFFFFFULL
#define FE_P3 0xFFFFFFFFFFFFFFFFULL
#define FE_C  0x1000003D1ULL /* 2^256 - p */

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

CT_NOINLINE void ct_fe_cmov(fe_t *r, const fe_t *a, uint64_t flag) {
    uint64_t mask = 0ULL - (flag & 1ULL);
    r->d[0] = (r->d[0] & ~mask) | (a->d[0] & mask);
    r->d[1] = (r->d[1] & ~mask) | (a->d[1] & mask);
    r->d[2] = (r->d[2] & ~mask) | (a->d[2] & mask);
    r->d[3] = (r->d[3] & ~mask) | (a->d[3] & mask);
}

/* Reduce a 256-bit value < 2^256 into [0, p-1] in constant time. */
CT_NOINLINE void ct_fe_norm(fe_t *r) {
    u128 t0 = (u128)r->d[0] + FE_C;
    uint64_t c = (uint64_t)(t0 >> 64);
    u128 t1 = (u128)r->d[1] + c; c = (uint64_t)(t1 >> 64);
    u128 t2 = (u128)r->d[2] + c; c = (uint64_t)(t2 >> 64);
    u128 t3 = (u128)r->d[3] + c; c = (uint64_t)(t3 >> 64);
    /* c == 1 iff r >= p, in which case (t0..t3) == r - p mod 2^256. */
    uint64_t mask = 0ULL - c;
    r->d[0] = (r->d[0] & ~mask) | ((uint64_t)t0 & mask);
    r->d[1] = (r->d[1] & ~mask) | ((uint64_t)t1 & mask);
    r->d[2] = (r->d[2] & ~mask) | ((uint64_t)t2 & mask);
    r->d[3] = (r->d[3] & ~mask) | ((uint64_t)t3 & mask);
}

CT_NOINLINE uint64_t ct_fe_is_zero(const fe_t *a) {
    fe_t t = *a;
    ct_fe_norm(&t);
    return ct_u64_is_zero(t.d[0] | t.d[1] | t.d[2] | t.d[3]);
}

CT_NOINLINE void ct_fe_add(fe_t *r, const fe_t *a, const fe_t *b) {
    u128 s0 = (u128)a->d[0] + b->d[0];
    u128 s1 = (u128)a->d[1] + b->d[1] + (uint64_t)(s0 >> 64);
    u128 s2 = (u128)a->d[2] + b->d[2] + (uint64_t)(s1 >> 64);
    u128 s3 = (u128)a->d[3] + b->d[3] + (uint64_t)(s2 >> 64);
    uint64_t carry = (uint64_t)(s3 >> 64);
    /* If carry = 1, add FE_C (since 2^256 == FE_C mod p). */
    u128 u0 = (u128)(uint64_t)s0 + (carry ? FE_C : 0ULL);
    u128 u1 = (u128)(uint64_t)s1 + (uint64_t)(u0 >> 64);
    u128 u2 = (u128)(uint64_t)s2 + (uint64_t)(u1 >> 64);
    u128 u3 = (u128)(uint64_t)s3 + (uint64_t)(u2 >> 64);
    r->d[0] = (uint64_t)u0;
    r->d[1] = (uint64_t)u1;
    r->d[2] = (uint64_t)u2;
    r->d[3] = (uint64_t)u3;
    ct_fe_norm(r);
}

CT_NOINLINE void ct_fe_sub(fe_t *r, const fe_t *a, const fe_t *b) {
    /* Compute a - b; if borrow, add p (= subtract FE_C mod 2^256). */
    u128 d0 = (u128)a->d[0] - b->d[0];
    uint64_t bw = (uint64_t)(d0 >> 127);
    u128 d1 = (u128)a->d[1] - b->d[1] - bw; bw = (uint64_t)(d1 >> 127);
    u128 d2 = (u128)a->d[2] - b->d[2] - bw; bw = (uint64_t)(d2 >> 127);
    u128 d3 = (u128)a->d[3] - b->d[3] - bw; bw = (uint64_t)(d3 >> 127);
    uint64_t mask = 0ULL - bw;
    u128 u0 = (u128)(uint64_t)d0 - (FE_C & mask);
    uint64_t bw2 = (uint64_t)(u0 >> 127);
    u128 u1 = (u128)(uint64_t)d1 - bw2; bw2 = (uint64_t)(u1 >> 127);
    u128 u2 = (u128)(uint64_t)d2 - bw2; bw2 = (uint64_t)(u2 >> 127);
    u128 u3 = (u128)(uint64_t)d3 - bw2;
    r->d[0] = (uint64_t)u0;
    r->d[1] = (uint64_t)u1;
    r->d[2] = (uint64_t)u2;
    r->d[3] = (uint64_t)u3;
    ct_fe_norm(r);
}

CT_NOINLINE void ct_fe_neg(fe_t *r, const fe_t *a) {
    fe_t z = {{0, 0, 0, 0}};
    ct_fe_sub(r, &z, a);
}

static inline void fe_reduce_512(fe_t *r, const uint64_t t[8]) {
    /* First fold: lo[0..3] + hi[0..3] * FE_C -> 5-limb (r0..r3, c4) */
    u128 acc;
    uint64_t m0, m1, m2, m3, m4;
    acc = (u128)t[0] + (u128)t[4] * FE_C;
    m0 = (uint64_t)acc;
    acc = (acc >> 64) + (u128)t[1] + (u128)t[5] * FE_C;
    m1 = (uint64_t)acc;
    acc = (acc >> 64) + (u128)t[2] + (u128)t[6] * FE_C;
    m2 = (uint64_t)acc;
    acc = (acc >> 64) + (u128)t[3] + (u128)t[7] * FE_C;
    m3 = (uint64_t)acc;
    m4 = (uint64_t)(acc >> 64);

    /* Second fold: m0..m3 + m4 * FE_C (m4 < 2^34, so m4 * FE_C < 2^68) */
    acc = (u128)m0 + (u128)m4 * FE_C;
    m0 = (uint64_t)acc;
    acc = (acc >> 64) + m1;
    m1 = (uint64_t)acc;
    acc = (acc >> 64) + m2;
    m2 = (uint64_t)acc;
    acc = (acc >> 64) + m3;
    m3 = (uint64_t)acc;
    uint64_t c = (uint64_t)(acc >> 64); /* c in {0, 1} */

    /* Final fold if c == 1 */
    acc = (u128)m0 + (c ? FE_C : 0ULL);
    m0 = (uint64_t)acc;
    acc = (acc >> 64) + m1; m1 = (uint64_t)acc;
    acc = (acc >> 64) + m2; m2 = (uint64_t)acc;
    acc = (acc >> 64) + m3; m3 = (uint64_t)acc;

    r->d[0] = m0;
    r->d[1] = m1;
    r->d[2] = m2;
    r->d[3] = m3;
    ct_fe_norm(r);
}

CT_NOINLINE void ct_fe_mul(fe_t *r, const fe_t *a, const fe_t *b) {
    uint64_t t[8] = {0, 0, 0, 0, 0, 0, 0, 0};
    for (int i = 0; i < 4; i++) {
        u128 carry = 0;
        for (int j = 0; j < 4; j++) {
            u128 prod = (u128)a->d[i] * b->d[j] + t[i + j] + carry;
            t[i + j] = (uint64_t)prod;
            carry = prod >> 64;
        }
        t[i + 4] = (uint64_t)carry;
    }
    fe_reduce_512(r, t);
}

CT_NOINLINE void ct_fe_sqr(fe_t *r, const fe_t *a) {
    ct_fe_mul(r, a, a);
}

CT_NOINLINE void ct_fe_sqr_n(fe_t *r, const fe_t *a, uint32_t n) {
    fe_t tmp = *a;
    for (uint32_t i = 0; i < n; i++) {
        ct_fe_sqr(&tmp, &tmp);
    }
    *r = tmp;
}

/* Fermat inversion a^(p-2) mod p using standard 255-sqr + 15-mul secp256k1 addition chain. */
CT_NOINLINE void ct_fe_inv(fe_t *r, const fe_t *a) {
    fe_t x2, x3, x22, t1, t2, t3;
    ct_fe_sqr(&x2, a);          ct_fe_mul(&x2, &x2, a);       /* a^(2^2 - 1) */
    ct_fe_sqr(&x3, &x2);        ct_fe_mul(&x3, &x3, a);       /* a^(2^3 - 1) */
    ct_fe_sqr_n(&t1, &x3, 3);   ct_fe_mul(&t1, &t1, &x3);     /* a^(2^6 - 1) */
    ct_fe_sqr_n(&t1, &t1, 3);   ct_fe_mul(&t1, &t1, &x3);     /* a^(2^9 - 1) */
    ct_fe_sqr_n(&t1, &t1, 2);   ct_fe_mul(&t1, &t1, &x2);     /* a^(2^11 - 1) */
    ct_fe_sqr_n(&x22, &t1, 11); ct_fe_mul(&x22, &x22, &t1);   /* a^(2^22 - 1) */
    ct_fe_sqr_n(&t2, &x22, 22); ct_fe_mul(&t2, &t2, &x22);    /* a^(2^44 - 1) */
    ct_fe_sqr_n(&t1, &t2, 44);  ct_fe_mul(&t1, &t1, &t2);     /* a^(2^88 - 1) */
    ct_fe_sqr_n(&t3, &t1, 88);  ct_fe_mul(&t1, &t3, &t1);     /* a^(2^176 - 1) */
    ct_fe_sqr_n(&t1, &t1, 44);  ct_fe_mul(&t1, &t1, &t2);     /* a^(2^220 - 1) */
    ct_fe_sqr_n(&t1, &t1, 3);   ct_fe_mul(&t1, &t1, &x3);     /* a^(2^223 - 1) */
    ct_fe_sqr_n(&t1, &t1, 23);  ct_fe_mul(&t1, &t1, &x22);
    ct_fe_sqr_n(&t1, &t1, 5);   ct_fe_mul(&t1, &t1, a);
    ct_fe_sqr_n(&t1, &t1, 3);   ct_fe_mul(&t1, &t1, &x2);
    ct_fe_sqr_n(&t1, &t1, 2);   ct_fe_mul(r, &t1, a);
}

CT_NOINLINE void ct_fe_from_bytes(fe_t *r, const uint8_t in[32]) {
    r->d[3] = ct_be64_load(in + 0);
    r->d[2] = ct_be64_load(in + 8);
    r->d[1] = ct_be64_load(in + 16);
    r->d[0] = ct_be64_load(in + 24);
    ct_fe_norm(r);
}

CT_NOINLINE void ct_fe_to_bytes(uint8_t out[32], const fe_t *a) {
    fe_t t = *a;
    ct_fe_norm(&t);
    ct_be64_store(out + 0,  t.d[3]);
    ct_be64_store(out + 8,  t.d[2]);
    ct_be64_store(out + 16, t.d[1]);
    ct_be64_store(out + 24, t.d[0]);
}
