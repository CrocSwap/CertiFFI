/* SPDX-License-Identifier: Apache-2.0 */
/* D2902: Pure-integer constant-time SHA-256, HMAC-SHA256, and RFC6979 (Option B).
 * Fixed-size stack buffers only; 0 heap alloc, 0 FP/SIMD. */
#include "ct_kernel.h"

/* Keep the public pointer induction variables in registers. The empty
 * constraint prevents clang folding them into indexed addressing modes. */
#define CT_CURSOR(p) __asm__("" : "+r"(p))
#define CT_LOOP _Pragma("clang loop unroll(disable)")
#define CT_INLINE static inline __attribute__((always_inline))

static const uint32_t SHA256_K[64] = {
    0x428a2f98U,0x71374491U,0xb5c0fbcfU,0xe9b5dba5U,0x3956c25bU,0x59f111f1U,0x923f82a4U,0xab1c5ed5U,
    0xd807aa98U,0x12835b01U,0x243185beU,0x550c7dc3U,0x72be5d74U,0x80deb1feU,0x9bdc06a7U,0xc19bf174U,
    0xe49b69c1U,0xefbe4786U,0x0fc19dc6U,0x240ca1ccU,0x2de92c6fU,0x4a7484aaU,0x5cb0a9dcU,0x76f988daU,
    0x983e5152U,0xa831c66dU,0xb00327c8U,0xbf597fc7U,0xc6e00bf3U,0xd5a79147U,0x06ca6351U,0x14292967U,
    0x27b70a85U,0x2e1b2138U,0x4d2c6dfcU,0x53380d13U,0x650a7354U,0x766a0abbU,0x81c2c92eU,0x92722c85U,
    0xa2bfe8a1U,0xa81a664bU,0xc24b8b70U,0xc76c51a3U,0xd192e819U,0xd6990624U,0xf40e3585U,0x106aa070U,
    0x19a4c116U,0x1e376c08U,0x2748774cU,0x34b0bcb5U,0x391c0cb3U,0x4ed8aa4aU,0x5b9cca4fU,0x682e6ff3U,
    0x748f82eeU,0x78a5636fU,0x84c87814U,0x8cc70208U,0x90befffaU,0xa4506cebU,0xbef9a3f7U,0xc67178f2U
};

CT_INLINE uint32_t ror32(uint32_t x, uint32_t n) {
    return (x >> n) | (x << (32U - n));
}

CT_INLINE uint32_t be32_load(const uint8_t *p) {
    return ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) |
           ((uint32_t)p[2] << 8)  | ((uint32_t)p[3]);
}

CT_INLINE void be32_store(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v >> 24);
    p[1] = (uint8_t)(v >> 16);
    p[2] = (uint8_t)(v >> 8);
    p[3] = (uint8_t)(v);
}

CT_NOINLINE void ct_sha256_compress(uint32_t state[8], const uint8_t block[64]) {
    uint32_t w[64];
    uint32_t *dst = w;
    for (uint32_t i = 0; i < 16; i++) {
        CT_CURSOR(dst);
        CT_CURSOR(block);
        *dst++ = be32_load(block);
        block += 4;
    }
    for (uint32_t i = 16; i < 64; i++) {
        uint32_t s0 = ror32(w[i - 15], 7) ^ ror32(w[i - 15], 18) ^ (w[i - 15] >> 3);
        uint32_t s1 = ror32(w[i - 2], 17) ^ ror32(w[i - 2], 19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }

    uint32_t a = state[0], b = state[1], c = state[2], d = state[3];
    uint32_t e = state[4], f = state[5], g = state[6], h = state[7];

    const uint32_t *kp = SHA256_K, *wp = w;
    for (uint32_t i = 0; i < 64; i++) {
        CT_CURSOR(kp);
        CT_CURSOR(wp);
        uint32_t S1 = ror32(e, 6) ^ ror32(e, 11) ^ ror32(e, 25);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t temp1 = h + S1 + ch + *kp++ + *wp++;
        uint32_t S0 = ror32(a, 2) ^ ror32(a, 13) ^ ror32(a, 22);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t temp2 = S0 + maj;

        h = g; g = f; f = e; e = d + temp1;
        d = c; c = b; b = a; a = temp1 + temp2;
    }

    state[0] += a; state[1] += b; state[2] += c; state[3] += d;
    state[4] += e; state[5] += f; state[6] += g; state[7] += h;
}

CT_INLINE void sha256_init(uint32_t s[8]) {
    s[0] = 0x6a09e667U; s[1] = 0xbb67ae85U; s[2] = 0x3c6ef372U; s[3] = 0xa54ff53aU;
    s[4] = 0x510e527fU; s[5] = 0x9b05688cU; s[6] = 0x1f83d9abU; s[7] = 0x5be0cd19U;
}

CT_INLINE void sha256_finish(uint8_t out[32], uint32_t state[8],
                                            const uint8_t *msg, uint32_t len,
                                            uint64_t prefix_bytes) {
    /* Public msg length (RFC6979 calls with len in {32, 33, 97, 129}). */
    uint8_t buf[64];
    uint32_t off = 0;
    while (len - off >= 64U) {
        ct_sha256_compress(state, msg + off);
        off += 64U;
    }
    uint32_t rem = len - off;
    for (uint32_t i = 0; i < 64U; i++) buf[i] = 0;
    const uint8_t *src = msg;
    if (off != 0) src += off;
    uint8_t *dst = buf;
    for (uint32_t i = 0; i < rem; i++) {
        CT_CURSOR(src);
        CT_CURSOR(dst);
        *dst++ = *src++;
    }
    CT_CURSOR(dst);
    *dst = 0x80U;
    if (rem >= 56U) {
        ct_sha256_compress(state, buf);
        for (uint32_t i = 0; i < 64U; i++) buf[i] = 0;
    }
    uint64_t total_bits = (prefix_bytes + (uint64_t)len) * 8ULL;
    uint8_t *length = buf + 56;
    CT_CURSOR(length);
    for (uint32_t i = 0; i < 8U; i++) {
        CT_CURSOR(length);
        *length++ = (uint8_t)(total_bits >> (56U - 8U * i));
    }
    ct_sha256_compress(state, buf);
    for (uint32_t i = 0; i < 8U; i++) {
        be32_store(out + 4U * i, state[i]);
    }
}

CT_INLINE void xor32(uint8_t *dst, const uint8_t *src, uint8_t mask) {
    CT_LOOP
    for (uint32_t i = 0; i < 32U; i++) {
        CT_CURSOR(src);
        CT_CURSOR(dst);
        *dst++ = (uint8_t)(*src++ ^ mask);
    }
}

/* HMAC-SHA256 with fixed 32-byte key and public msg_len. */
CT_NOINLINE void ct_hmac_sha256(uint8_t out[32], const uint8_t key[32],
                                const uint8_t *msg, uint32_t msg_len) {
    uint8_t pad[64];
    uint8_t inner[32];
    uint32_t st[8];

    /* Inner hash: SHA256((key || 0^32) xor 0x36 || msg) */
    xor32(pad, key, 0x36U);
    for (uint32_t i = 32U; i < 64U; i++) pad[i] = 0x36U;
    sha256_init(st);
    ct_sha256_compress(st, pad);
    sha256_finish(inner, st, msg, msg_len, 64ULL);

    /* Outer hash: SHA256((key || 0^32) xor 0x5c || inner) */
    xor32(pad, key, 0x5cU);
    for (uint32_t i = 32U; i < 64U; i++) pad[i] = 0x5cU;
    sha256_init(st);
    ct_sha256_compress(st, pad);
    sha256_finish(out, st, inner, 32U, 64ULL);
}

/* RFC 6979 §3.2 initialization (HMAC-SHA256, optional 32-byte ndata). */
CT_NOINLINE void ct_rfc6979_init(rfc6979_t *st, const uint8_t sk[32],
                                 const uint8_t msg[32], const uint8_t *ndata,
                                 uint32_t has_ndata) {
    uint8_t seed[129]; /* V(32) || sep(1) || sk(32) || bits2octets(msg) [|| ndata(32)] */
    /* RFC6979 bits2octets. The scalar decoder reduces even on overflow. */
    sc_t reduced;
    (void)ct_sc_from_bytes(&reduced, msg);
    ct_sc_to_bytes(seed + 65, &reduced);
    xor32(seed + 33, sk, 0);
    if (has_ndata) {
        xor32(seed + 97, ndata, 0);
    }

    CT_LOOP
    for (uint32_t i = 0; i < 32U; i++) {
        st->v[i] = 0x01U;
        st->k[i] = 0x00U;
    }
    st->retry = 0;

    const uint32_t seed_len = has_ndata ? 129U : 97U;
    xor32(seed, st->v, 0);
    seed[32] = 0x00U;
    ct_hmac_sha256(st->k, st->k, seed, seed_len);
    ct_hmac_sha256(st->v, st->k, st->v, 32U);

    xor32(seed, st->v, 0);
    seed[32] = 0x01U;
    ct_hmac_sha256(st->k, st->k, seed, seed_len);
    ct_hmac_sha256(st->v, st->k, st->v, 32U);
}

/* RFC 6979 §3.2.h: produce next 32-byte nonce candidate. */
CT_NOINLINE void ct_rfc6979_next(uint8_t nonce[32], rfc6979_t *st) {
    if (st->retry != 0U) {
        uint8_t buf[33];
        xor32(buf, st->v, 0);
        buf[32] = 0x00U;
        ct_hmac_sha256(st->k, st->k, buf, 33U);
        ct_hmac_sha256(st->v, st->k, st->v, 32U);
    }
    ct_hmac_sha256(st->v, st->k, st->v, 32U);
    xor32(nonce, st->v, 0);
    st->retry = 1U; /* Boolean state: every subsequent call uses the retry update. */
}
