/* SPDX-License-Identifier: Apache-2.0 */
/* D2902/D2903: Constant-time ECDSA attempt, FR0 self-verify, and signing retry loop.
 * Owner: runtime-arch-790c.
 * Matches runtime-arch E1Statements.lean (378205aa) 66-byte attempt payload verbatim:
 *   out66[0]     = ok (1 iff valid signature produced, else 0)
 *   out66[1..32] = r (32B big-endian, masked to 0 when ok == 0)
 *   out66[33..64]= s (32B big-endian, low-s normalized, masked to 0 when ok == 0)
 *   out66[65]    = recid (0..3, masked to 0 when ok == 0)
 *
 * Invariants (D2903 §3-5):
 *   - ct_ecdsa_attempt, ct_ecdsa_verify_key: Straight-line (0 conditional branches).
 *   - ct_ecdsa_sign_inner: Public retry/key-valid loop only.
 *   - 0 external calls, 0 FP/SIMD, 0 indirect calls, <= 512B stack per function.
 */
#include "ct_kernel.h"

/* Implements AttemptCalleeContract (Straight-line: 0 conditional branches). */
CT_NOINLINE void ct_ecdsa_attempt(uint8_t out66[66], const uint8_t sk[32],
                                  const uint8_t msg[32], const uint8_t nonce[32]) {
    sc_t d, z, k, r_sc, s_sc, t1;
    gej_t Rj;
    ge_t Ra;
    uint8_t rx_bytes[32];

    uint64_t sk_ov = ct_sc_from_bytes(&d, sk);
    uint64_t k_ov  = ct_sc_from_bytes(&k, nonce);
    (void)ct_sc_from_bytes(&z, msg);

    uint64_t sk_ok = (1ULL - sk_ov) & (1ULL - ct_sc_is_zero(&d));
    uint64_t k_ok  = (1ULL - k_ov)  & (1ULL - ct_sc_is_zero(&k));

    /* R = k * G */
    ct_ecmult_gen(&Rj, &k);
    ct_gej_to_affine(&Ra, &Rj);

    /* r = R.x mod n */
    ct_fe_to_bytes(rx_bytes, &Ra.x);
    uint64_t r_ov = ct_sc_from_bytes(&r_sc, rx_bytes);
    uint64_t r_ok = (1ULL - Ra.inf) & (1ULL - ct_sc_is_zero(&r_sc));

    /* s = k^-1 * (z + r * d) mod n */
    ct_sc_mul(&t1, &r_sc, &d);
    ct_sc_add(&t1, &t1, &z);
    ct_sc_inv(&k, &k);           /* k := k^-1 (aliasing-safe per D2903 §3.3) */
    ct_sc_mul(&s_sc, &k, &t1);
    uint64_t s_ok = 1ULL - ct_sc_is_zero(&s_sc);

    /* Low-s normalization (BIP-62 / libsecp256k1) */
    uint64_t high = ct_sc_is_high(&s_sc);
    ct_sc_neg(&t1, &s_sc);
    ct_sc_cmov(&s_sc, &t1, high);

    uint64_t recid = (Ra.y.d[0] & 1ULL) ^ high ^ (r_ov << 1);
    uint64_t ok = sk_ok & k_ok & r_ok & s_ok;
    uint64_t mask64 = 0ULL - ok;

    /* Mask limbs directly before serialization: strictly straight-line (0 loops, 0 branches). */
    r_sc.d[0] &= mask64;
    r_sc.d[1] &= mask64;
    r_sc.d[2] &= mask64;
    r_sc.d[3] &= mask64;
    s_sc.d[0] &= mask64;
    s_sc.d[1] &= mask64;
    s_sc.d[2] &= mask64;
    s_sc.d[3] &= mask64;

    out66[0] = (uint8_t)ok;
    ct_sc_to_bytes(out66 + 1, &r_sc);
    ct_sc_to_bytes(out66 + 33, &s_sc);
    out66[65] = (uint8_t)((recid & 3ULL) & mask64);
}

/* Implements VerifyKeyCalleeContract (FR0 self-verification, Straight-line: 0 cond branches).
 * Computes Q = d*G, checks R' = (z*s^-1)*G + (r*s^-1)*Q has R'.x mod n == r.
 * Reuses sc_t/gej_t locals in place (aliasing-safe per D2903 §3.3) to stay <= 512B stack. */
CT_NOINLINE uint64_t ct_ecdsa_verify_key(const uint8_t sk[32], const uint8_t msg[32],
                                         const uint8_t sig64[64]) {
    sc_t d, z, r_sc, s_sc;
    gej_t P1, P2;
    ge_t Qa;
    uint8_t rx_bytes[32];

    uint64_t valid_in = 1ULL - ct_sc_from_bytes(&d, sk);
    valid_in &= 1ULL - ct_sc_is_zero(&d);
    valid_in &= 1ULL - ct_sc_from_bytes(&r_sc, sig64);
    valid_in &= 1ULL - ct_sc_is_zero(&r_sc);
    valid_in &= 1ULL - ct_sc_from_bytes(&s_sc, sig64 + 32);
    valid_in &= 1ULL - ct_sc_is_zero(&s_sc);
    valid_in &= 1ULL - ct_sc_is_high(&s_sc);
    (void)ct_sc_from_bytes(&z, msg);

    /* Q = d * G (affine in Qa) */
    ct_ecmult_gen(&P1, &d);
    ct_gej_to_affine(&Qa, &P1);

    /* s_sc := s^-1; z := u1 = z*s^-1; d := u2 = r*s^-1 */
    ct_sc_inv(&s_sc, &s_sc);
    ct_sc_mul(&z, &z, &s_sc);
    ct_sc_mul(&d, &r_sc, &s_sc);

    /* R' = u1*G + u2*Q (affine in Qa) */
    ct_ecmult_gen(&P1, &z);
    ct_ecmult(&P2, &Qa, &d);
    ct_gej_add(&P1, &P1, &P2);
    ct_gej_to_affine(&Qa, &P1);

    ct_fe_to_bytes(rx_bytes, &Qa.x);
    (void)ct_sc_from_bytes(&s_sc, rx_bytes);

    /* Use ct_sc_is_zero on limb-wise XOR so clang never emits CCMP (D2904 narrow DIT). */
    s_sc.d[0] ^= r_sc.d[0];
    s_sc.d[1] ^= r_sc.d[1];
    s_sc.d[2] ^= r_sc.d[2];
    s_sc.d[3] ^= r_sc.d[3];
    uint64_t eq = ct_sc_is_zero(&s_sc);
    return valid_in & (1ULL - Qa.inf) & eq;
}

/* Inner signing loop (called inside ct_ecdsa_sign_envelope):
 * Public key-valid check -> RFC6979 retry loop -> ct_ecdsa_attempt -> FR0 ct_ecdsa_verify_key. */
CT_NOINLINE uint64_t ct_ecdsa_sign_inner(uint8_t sig65[65], const uint8_t sk[32],
                                         const uint8_t msg[32], const uint8_t *ndata,
                                         uint32_t has_ndata) {
    rfc6979_t drbg;
    sc_t d;
    uint8_t nonce[32];
    uint8_t out66[66];
    volatile uint8_t *vout = sig65;

    /* Public key-validity check up front (avoids 256 wasted retries on invalid sk). */
    uint64_t sk_ov = ct_sc_from_bytes(&d, sk);
    uint64_t sk_ok = (1ULL - sk_ov) & (1ULL - ct_sc_is_zero(&d));
    if (sk_ok == 0ULL) {
        volatile uint8_t *dst = vout;
        for (uint32_t i = 0; i < 65U; i++) {
            *dst = 0U;
            dst++;
        }
        return 0ULL;
    }

    ct_rfc6979_init(&drbg, sk, msg, ndata, has_ndata);
    for (uint32_t attempt = 0; attempt < 256U; attempt++) {
        ct_rfc6979_next(nonce, &drbg);
        ct_ecdsa_attempt(out66, sk, msg, nonce);
        if (out66[0] == 1U) {
            uint64_t ok = ct_ecdsa_verify_key(sk, msg, out66 + 1);
            uint8_t mask = (uint8_t)(0U - (uint32_t)ok);
            const uint8_t *src = out66 + 1;
            volatile uint8_t *dst = vout;
            for (uint32_t i = 0; i < 65U; i++) {
                __asm__ volatile("" : "+r"(src), "+r"(dst));
                *dst = (uint8_t)((*src) & mask);
                src++;
                dst++;
            }
            return ok;
        }
    }
    {
        volatile uint8_t *dst = vout;
        for (uint32_t i = 0; i < 65U; i++) {
            *dst = 0U;
            dst++;
        }
    }
    return 0ULL;
}
