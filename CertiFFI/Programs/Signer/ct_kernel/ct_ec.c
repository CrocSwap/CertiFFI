/* SPDX-License-Identifier: Apache-2.0 */
/* D2902: Constant-time secp256k1 elliptic curve ops (complete Jacobian, 16-entry CT table). */
#include "ct_kernel.h"
#include "ct_ec_table.h"

static inline uint64_t ct_eq_u64(uint64_t a, uint64_t b) {
    uint64_t x = a ^ b;
    return (uint64_t)((~(x | (0ULL - x))) >> 63);
}

CT_NOINLINE void ct_ge_cmov(ge_t *r, const ge_t *a, uint64_t flag) {
    ct_fe_cmov(&r->x, &a->x, flag);
    ct_fe_cmov(&r->y, &a->y, flag);
    uint64_t mask = 0ULL - (flag & 1ULL);
    __asm__("" : "+r"(mask));
    r->inf = r->inf ^ ((r->inf ^ a->inf) & mask);
}

CT_NOINLINE void ct_gej_cmov(gej_t *r, const gej_t *a, uint64_t flag) {
    ct_fe_cmov(&r->x, &a->x, flag);
    ct_fe_cmov(&r->y, &a->y, flag);
    ct_fe_cmov(&r->z, &a->z, flag);
}

/* Linear scan over all 16 entries of CT_G_TABLE: 100% secret-independent memory accesses. */
CT_NOINLINE void ct_table_select(ge_t *out, uint64_t idx) {
    ge_t acc = CT_G_TABLE[0];
    for (uint64_t i = 1; i < 16; i++) {
        ct_ge_cmov(&acc, &CT_G_TABLE[i], ct_eq_u64(idx, i));
    }
    *out = acc;
}

/* Branch-free Jacobian doubling on y^2 = x^3 + 7 (a = 0).
 * Preserves infinity automatically since Z = 0 => Z' = 2*Y*Z = 0. */
CT_NOINLINE void ct_gej_double(gej_t *r, const gej_t *a) {
    fe_t t1, t2, t3, x3, y3, z3;
    /* z3 = 2 * Y * Z */
    ct_fe_mul(&z3, &a->y, &a->z);
    ct_fe_add(&z3, &z3, &z3);
    /* t1 = Y^2, s = 4 * X * Y^2 */
    ct_fe_sqr(&t1, &a->y);
    ct_fe_mul(&t2, &a->x, &t1);
    ct_fe_add(&t2, &t2, &t2);
    ct_fe_add(&t2, &t2, &t2); /* t2 = S = 4*X*Y^2 */
    /* t3 = 3 * X^2 = M */
    ct_fe_sqr(&t3, &a->x);
    ct_fe_add(&x3, &t3, &t3);
    ct_fe_add(&t3, &x3, &t3); /* t3 = M = 3*X^2 */
    /* x3 = M^2 - 2*S */
    ct_fe_sqr(&x3, &t3);
    ct_fe_sub(&x3, &x3, &t2);
    ct_fe_sub(&x3, &x3, &t2);
    /* y3 = M * (S - x3) - 8 * Y^4 */
    ct_fe_sub(&t2, &t2, &x3);
    ct_fe_mul(&y3, &t3, &t2);
    ct_fe_sqr(&t1, &t1);       /* Y^4 */
    ct_fe_add(&t1, &t1, &t1);  /* 2*Y^4 */
    ct_fe_add(&t1, &t1, &t1);  /* 4*Y^4 */
    ct_fe_add(&t1, &t1, &t1);  /* 8*Y^4 */
    ct_fe_sub(&y3, &y3, &t1);

    r->x = x3;
    r->y = y3;
    r->z = z3;
}

/* Complete branch-free mixed addition: Jacobian a + affine b. */
CT_NOINLINE void ct_gej_add_ge(gej_t *r, const gej_t *a, const ge_t *b) {
    fe_t z1z1, u2, s2, h, rr, hh, hhh, v, t1;
    gej_t gen, dbl, b_j;

    ct_fe_sqr(&z1z1, &a->z);
    ct_fe_mul(&u2, &b->x, &z1z1);
    ct_fe_mul(&s2, &b->y, &a->z);
    ct_fe_mul(&s2, &s2, &z1z1);

    ct_fe_sub(&h, &u2, &a->x);
    ct_fe_sub(&rr, &s2, &a->y);

    uint64_t a_inf = ct_fe_is_zero(&a->z);
    uint64_t b_inf = b->inf & 1ULL;
    uint64_t h_zero = ct_fe_is_zero(&h);
    uint64_t r_zero = ct_fe_is_zero(&rr);

    /* General case (a != +-b, neither inf) */
    ct_fe_sqr(&hh, &h);
    ct_fe_mul(&hhh, &h, &hh);
    ct_fe_mul(&v, &a->x, &hh);

    ct_fe_sqr(&gen.x, &rr);
    ct_fe_sub(&gen.x, &gen.x, &hhh);
    ct_fe_sub(&gen.x, &gen.x, &v);
    ct_fe_sub(&gen.x, &gen.x, &v);

    ct_fe_sub(&t1, &v, &gen.x);
    ct_fe_mul(&gen.y, &rr, &t1);
    ct_fe_mul(&t1, &a->y, &hhh);
    ct_fe_sub(&gen.y, &gen.y, &t1);

    ct_fe_mul(&gen.z, &a->z, &h); /* = 0 automatically when h=0 & rr!=0 (a == -b) */

    /* Doubling case: a == b (neither inf) */
    ct_gej_double(&dbl, a);
    uint64_t is_dbl = h_zero & r_zero & (1ULL - a_inf) & (1ULL - b_inf);
    ct_gej_cmov(&gen, &dbl, is_dbl);

    /* If a is infinity, result is b (or infinity if b is also infinity) */
    b_j.x = b->x;
    b_j.y = b->y;
    b_j.z = (fe_t){{1ULL - b_inf, 0, 0, 0}};
    ct_gej_cmov(&gen, &b_j, a_inf);

    /* If b is infinity, result is a */
    ct_gej_cmov(&gen, a, b_inf);

    *r = gen;
}

/* Complete branch-free Jacobian + Jacobian addition (used by FR0 verify). */
CT_NOINLINE void ct_gej_add(gej_t *r, const gej_t *a, const gej_t *b) {
    fe_t z1z1, z2z2, u1, u2, s1, s2, h, rr, hh, hhh, v, t1;
    gej_t gen, dbl;

    ct_fe_sqr(&z1z1, &a->z);
    ct_fe_sqr(&z2z2, &b->z);
    ct_fe_mul(&u1, &a->x, &z2z2);
    ct_fe_mul(&u2, &b->x, &z1z1);
    ct_fe_mul(&s1, &a->y, &b->z);
    ct_fe_mul(&s1, &s1, &z2z2);
    ct_fe_mul(&s2, &b->y, &a->z);
    ct_fe_mul(&s2, &s2, &z1z1);

    ct_fe_sub(&h, &u2, &u1);
    ct_fe_sub(&rr, &s2, &s1);

    uint64_t a_inf = ct_fe_is_zero(&a->z);
    uint64_t b_inf = ct_fe_is_zero(&b->z);
    uint64_t h_zero = ct_fe_is_zero(&h);
    uint64_t r_zero = ct_fe_is_zero(&rr);

    ct_fe_sqr(&hh, &h);
    ct_fe_mul(&hhh, &h, &hh);
    ct_fe_mul(&v, &u1, &hh);

    ct_fe_sqr(&gen.x, &rr);
    ct_fe_sub(&gen.x, &gen.x, &hhh);
    ct_fe_sub(&gen.x, &gen.x, &v);
    ct_fe_sub(&gen.x, &gen.x, &v);

    ct_fe_sub(&t1, &v, &gen.x);
    ct_fe_mul(&gen.y, &rr, &t1);
    ct_fe_mul(&t1, &s1, &hhh);
    ct_fe_sub(&gen.y, &gen.y, &t1);

    ct_fe_mul(&t1, &a->z, &b->z);
    ct_fe_mul(&gen.z, &t1, &h);

    ct_gej_double(&dbl, a);
    uint64_t is_dbl = h_zero & r_zero & (1ULL - a_inf) & (1ULL - b_inf);
    ct_gej_cmov(&gen, &dbl, is_dbl);
    ct_gej_cmov(&gen, b, a_inf);
    ct_gej_cmov(&gen, a, b_inf);

    *r = gen;
}

/* Fixed 64-iteration 4-bit window scalar multiplication R = k * G. */
CT_NOINLINE void ct_ecmult_gen(gej_t *r, const sc_t *k) {
    gej_t acc = { {{0,0,0,0}}, {{1,0,0,0}}, {{0,0,0,0}} };
    ge_t pt;
    const uint64_t *kp = &k->d[3];
    for (int l = 0; l < 4; l++, kp--) {
        uint64_t limb = *kp;
        for (int s = 60; s >= 0; s -= 4) {
            ct_gej_double(&acc, &acc);
            ct_gej_double(&acc, &acc);
            ct_gej_double(&acc, &acc);
            ct_gej_double(&acc, &acc);
            uint64_t nib = (limb >> (uint32_t)s) & 0xFULL;
            ct_table_select(&pt, nib);
            ct_gej_add_ge(&acc, &acc, &pt);
        }
    }
    *r = acc;
}

/* Fixed 256-iteration double-and-add scalar multiplication R = k * P (used by FR0 verify). */
CT_NOINLINE void ct_ecmult(gej_t *r, const ge_t *p, const sc_t *k) {
    gej_t acc = { {{0,0,0,0}}, {{1,0,0,0}}, {{0,0,0,0}} };
    gej_t added;
    const uint64_t *kp = &k->d[3];
    for (int l = 0; l < 4; l++, kp--) {
        uint64_t limb = *kp;
        for (int s = 63; s >= 0; s--) {
            ct_gej_double(&acc, &acc);
            uint64_t b = (limb >> (uint32_t)s) & 1ULL;
            ct_gej_add_ge(&added, &acc, p);
            ct_gej_cmov(&acc, &added, b);
        }
    }
    *r = acc;
}

CT_NOINLINE void ct_gej_to_affine(ge_t *r, const gej_t *a) {
    fe_t zinv, z2, z3;
    r->inf = ct_fe_is_zero(&a->z);
    ct_fe_inv(&zinv, &a->z);
    ct_fe_sqr(&z2, &zinv);
    ct_fe_mul(&z3, &z2, &zinv);
    ct_fe_mul(&r->x, &a->x, &z2);
    ct_fe_mul(&r->y, &a->y, &z3);
    ct_fe_norm(&r->x);
    ct_fe_norm(&r->y);
}
