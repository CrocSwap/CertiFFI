/* SPDX-License-Identifier: Apache-2.0 */
/* D2902: Purpose-built constant-time secp256k1 signing kernel.
 * Fixed-size stack buffers only; 0 heap alloc, 0 Lean RC, 0 runtime calls,
 * 0 indirect calls, 0 FP/SIMD/SVE/SME instructions.
 */
#ifndef CT_KERNEL_H
#define CT_KERNEL_H

#include <stdint.h>

#define CT_NOINLINE __attribute__((noinline, visibility("hidden")))

/* 256-bit field element (mod p = 2^256 - 2^32 - 977), 4x64 little-endian limbs. */
typedef struct {
    uint64_t d[4];
} fe_t;

/* 256-bit scalar (mod n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141),
 * 4x64 little-endian limbs. */
typedef struct {
    uint64_t d[4];
} sc_t;

/* Affine point on y^2 = x^3 + 7 (inf = 1 iff point at infinity, else 0). */
typedef struct {
    fe_t x;
    fe_t y;
    uint64_t inf;
} ge_t;

/* Jacobian point (X : Y : Z); Z = 0 represents infinity. */
typedef struct {
    fe_t x;
    fe_t y;
    fe_t z;
} gej_t;

/* Fixed-size RFC6979 HMAC-SHA256 DRBG state (no heap allocation). */
typedef struct {
    uint8_t v[32];
    uint8_t k[32];
    uint32_t retry;
} rfc6979_t;

/* --- Field ops (ct_fe.c; Phase 2 owner: isc-callee) --- */
CT_NOINLINE void ct_fe_cmov(fe_t *r, const fe_t *a, uint64_t flag);
CT_NOINLINE void ct_fe_norm(fe_t *r);
CT_NOINLINE uint64_t ct_fe_is_zero(const fe_t *a);
CT_NOINLINE void ct_fe_add(fe_t *r, const fe_t *a, const fe_t *b);
CT_NOINLINE void ct_fe_sub(fe_t *r, const fe_t *a, const fe_t *b);
CT_NOINLINE void ct_fe_neg(fe_t *r, const fe_t *a);
CT_NOINLINE void ct_fe_mul(fe_t *r, const fe_t *a, const fe_t *b);
CT_NOINLINE void ct_fe_sqr(fe_t *r, const fe_t *a);
CT_NOINLINE void ct_fe_sqr_n(fe_t *r, const fe_t *a, uint32_t n);
CT_NOINLINE void ct_fe_inv(fe_t *r, const fe_t *a);
CT_NOINLINE void ct_fe_from_bytes(fe_t *r, const uint8_t in[32]);
CT_NOINLINE void ct_fe_to_bytes(uint8_t out[32], const fe_t *a);

/* --- Scalar ops (ct_sc.c; Phase 2 owner: concurrency) --- */
CT_NOINLINE void ct_sc_cmov(sc_t *r, const sc_t *a, uint64_t flag);
CT_NOINLINE uint64_t ct_sc_is_zero(const sc_t *a);
CT_NOINLINE uint64_t ct_sc_is_canonical(const sc_t *a);
CT_NOINLINE uint64_t ct_sc_is_high(const sc_t *a);
CT_NOINLINE void ct_sc_neg(sc_t *r, const sc_t *a);
CT_NOINLINE void ct_sc_add(sc_t *r, const sc_t *a, const sc_t *b);
CT_NOINLINE void ct_sc_mul(sc_t *r, const sc_t *a, const sc_t *b);
CT_NOINLINE void ct_sc_sqr_n(sc_t *r, const sc_t *a, uint32_t n);
CT_NOINLINE void ct_sc_inv(sc_t *r, const sc_t *a);
CT_NOINLINE uint64_t ct_sc_from_bytes(sc_t *r, const uint8_t in[32]);
CT_NOINLINE void ct_sc_to_bytes(uint8_t out[32], const sc_t *a);

/* --- Curve & CT table ops (ct_ec.c; Phase 2 owner: ct0) --- */
CT_NOINLINE void ct_ge_cmov(ge_t *r, const ge_t *a, uint64_t flag);
CT_NOINLINE void ct_gej_cmov(gej_t *r, const gej_t *a, uint64_t flag);
CT_NOINLINE void ct_table_select(ge_t *out, uint64_t idx);
CT_NOINLINE void ct_gej_double(gej_t *r, const gej_t *a);
CT_NOINLINE void ct_gej_add_ge(gej_t *r, const gej_t *a, const ge_t *b);
CT_NOINLINE void ct_gej_add(gej_t *r, const gej_t *a, const gej_t *b);
CT_NOINLINE void ct_ecmult_gen(gej_t *r, const sc_t *k);
CT_NOINLINE void ct_ecmult(gej_t *r, const ge_t *p, const sc_t *k);
CT_NOINLINE void ct_gej_to_affine(ge_t *r, const gej_t *a);

/* --- SHA-256 / HMAC / RFC6979 (ct_sha256.c; Phase 2 owner: callee-c2) --- */
CT_NOINLINE void ct_sha256_compress(uint32_t state[8], const uint8_t block[64]);
CT_NOINLINE void ct_hmac_sha256(uint8_t out[32], const uint8_t key[32],
                                const uint8_t *msg, uint32_t msg_len);
CT_NOINLINE void ct_rfc6979_init(rfc6979_t *st, const uint8_t sk[32],
                                 const uint8_t msg[32], const uint8_t *ndata,
                                 uint32_t has_ndata);
CT_NOINLINE void ct_rfc6979_next(uint8_t nonce[32], rfc6979_t *st);

/* --- Signing, FR0 verify, and Envelope (ct_sign.c + ct_envelope.S; Phase 2 owner: runtime-arch) --- */
CT_NOINLINE void ct_ecdsa_attempt(uint8_t out66[66], const uint8_t sk[32],
                                  const uint8_t msg[32], const uint8_t nonce[32]);
CT_NOINLINE uint64_t ct_ecdsa_verify_key(const uint8_t sk[32], const uint8_t msg[32],
                                         const uint8_t sig64[64]);
CT_NOINLINE uint64_t ct_ecdsa_sign_inner(uint8_t sig65[65], const uint8_t sk[32],
                                         const uint8_t msg[32], const uint8_t *ndata,
                                         uint32_t has_ndata);
uint64_t ct_ecdsa_sign_envelope(uint8_t sig65[65], const uint8_t sk[32],
                                const uint8_t msg[32], const uint8_t *ndata,
                                uint32_t has_ndata);

#endif /* CT_KERNEL_H */
