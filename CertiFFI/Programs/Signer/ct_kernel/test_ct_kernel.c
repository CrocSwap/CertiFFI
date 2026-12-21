/* Native AArch64 differential test suite for D2902/D2903 CT secp256k1 signing kernel. */
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
#include "ct_kernel.h"
#include "ct_ec_table.h"

#define FE_P0 0xFFFFFFFEFFFFFC2FULL
#define FE_P1 0xFFFFFFFFFFFFFFFFULL
#define FE_P2 0xFFFFFFFFFFFFFFFFULL
#define FE_P3 0xFFFFFFFFFFFFFFFFULL

#define SC_N0 0xBFD25E8CD0364141ULL
#define SC_N1 0xBAAEDCE6AF48A03BULL
#define SC_N2 0xFFFFFFFFFFFFFFFEULL
#define SC_N3 0xFFFFFFFFFFFFFFFFULL

#define SC_HALF0 0xDFE92F46681B20A0ULL
#define SC_HALF1 0x5D576E7357A4501DULL
#define SC_HALF2 0xFFFFFFFFFFFFFFFFULL
#define SC_HALF3 0x7FFFFFFFFFFFFFFFULL

static int fails = 0;

static void check(int cond, const char *name) {
    if (!cond) {
        fprintf(stderr, "FAIL: %s\n", name);
        fails++;
    }
}

static void hex_to_bytes(const char *hex, uint8_t *out, size_t n) {
    for (size_t i = 0; i < n; i++) {
        unsigned int b = 0;
        sscanf(hex + 2 * i, "%02x", &b);
        out[i] = (uint8_t)b;
    }
}

static void print_hex(const char *label, const uint8_t *buf, size_t n) {
    printf("%s: ", label);
    for (size_t i = 0; i < n; i++) printf("%02x", buf[i]);
    printf("\n");
}

static int fe_eq(const fe_t *a, const fe_t *b) {
    return a->d[0] == b->d[0] && a->d[1] == b->d[1] &&
           a->d[2] == b->d[2] && a->d[3] == b->d[3];
}

static int sc_eq(const sc_t *a, const sc_t *b) {
    return a->d[0] == b->d[0] && a->d[1] == b->d[1] &&
           a->d[2] == b->d[2] && a->d[3] == b->d[3];
}

static void test_fe(void) {
    fe_t zero = {{0, 0, 0, 0}};
    fe_t one  = {{1, 0, 0, 0}};
    fe_t pm1  = {{FE_P0 - 1ULL, FE_P1, FE_P2, FE_P3}};
    fe_t r, inv, prod;

    check(ct_fe_is_zero(&zero) == 1ULL, "fe_is_zero(0)");
    check(ct_fe_is_zero(&one) == 0ULL, "fe_is_zero(1)");

    ct_fe_add(&r, &pm1, &one);
    check(fe_eq(&r, &zero), "fe_add(p-1, 1) == 0");

    ct_fe_sub(&r, &zero, &one);
    check(fe_eq(&r, &pm1), "fe_sub(0, 1) == p-1");

    ct_fe_neg(&r, &one);
    check(fe_eq(&r, &pm1), "fe_neg(1) == p-1");
    ct_fe_neg(&r, &zero);
    check(fe_eq(&r, &zero), "fe_neg(0) == 0");

    ct_fe_mul(&r, &pm1, &pm1);
    check(fe_eq(&r, &one), "fe_mul(p-1, p-1) == 1");

    fe_t samples[4] = {
        {{1, 0, 0, 0}},
        {{2, 0, 0, 0}},
        {{0x123456789abcdef0ULL, 0xfedcba9876543210ULL, 0xdeadbeefcafebabeULL, 0x0123456789abcdefULL}},
        {{FE_P0 - 1ULL, FE_P1, FE_P2, FE_P3}}
    };
    for (int i = 0; i < 4; i++) {
        ct_fe_inv(&inv, &samples[i]);
        ct_fe_mul(&prod, &samples[i], &inv);
        check(fe_eq(&prod, &one), "fe_inv(a) * a == 1");
    }
    ct_fe_inv(&inv, &zero);
    check(fe_eq(&inv, &zero), "fe_inv(0) == 0");

    uint8_t buf[32];
    fe_t rt;
    ct_fe_to_bytes(buf, &samples[2]);
    ct_fe_from_bytes(&rt, buf);
    check(fe_eq(&rt, &samples[2]), "fe bytes round-trip");
}

static void test_sc(void) {
    sc_t zero = {{0, 0, 0, 0}};
    sc_t one  = {{1, 0, 0, 0}};
    sc_t nm1  = {{SC_N0 - 1ULL, SC_N1, SC_N2, SC_N3}};
    sc_t half = {{SC_HALF0, SC_HALF1, SC_HALF2, SC_HALF3}};
    sc_t halfp1;
    sc_t r, inv, prod;

    check(ct_sc_is_zero(&zero) == 1ULL, "sc_is_zero(0)");
    check(ct_sc_is_zero(&one) == 0ULL, "sc_is_zero(1)");
    check(ct_sc_is_canonical(&nm1) == 1ULL, "sc_is_canonical(n-1)");
    sc_t n_val = {{SC_N0, SC_N1, SC_N2, SC_N3}};
    check(ct_sc_is_canonical(&n_val) == 0ULL, "sc_is_canonical(n) == 0");

    check(ct_sc_is_high(&half) == 0ULL, "sc_is_high(n/2) == 0");
    ct_sc_add(&halfp1, &half, &one);
    check(ct_sc_is_high(&halfp1) == 1ULL, "sc_is_high(n/2+1) == 1");

    ct_sc_add(&r, &nm1, &one);
    check(sc_eq(&r, &zero), "sc_add(n-1, 1) == 0");
    ct_sc_neg(&r, &one);
    check(sc_eq(&r, &nm1), "sc_neg(1) == n-1");
    ct_sc_neg(&r, &zero);
    check(sc_eq(&r, &zero), "sc_neg(0) == 0");
    ct_sc_mul(&r, &nm1, &nm1);
    check(sc_eq(&r, &one), "sc_mul(n-1, n-1) == 1");

    sc_t samples[4] = {
        {{1, 0, 0, 0}},
        {{2, 0, 0, 0}},
        {{0x1122334455667788ULL, 0x99aabbccddeeff00ULL, 0x0f1e2d3c4b5a6978ULL, 0x7061524334251607ULL}},
        {{SC_N0 - 1ULL, SC_N1, SC_N2, SC_N3}}
    };
    for (int i = 0; i < 4; i++) {
        ct_sc_inv(&inv, &samples[i]);
        ct_sc_mul(&prod, &samples[i], &inv);
        check(sc_eq(&prod, &one), "sc_inv(a) * a == 1");
    }
    ct_sc_inv(&inv, &zero);
    check(sc_eq(&inv, &zero), "sc_inv(0) == 0");
}

static void test_ec(void) {
    for (uint64_t k = 0; k < 16; k++) {
        ge_t sel;
        ct_table_select(&sel, k);
        check(fe_eq(&sel.x, &CT_G_TABLE[k].x) &&
              fe_eq(&sel.y, &CT_G_TABLE[k].y) &&
              sel.inf == CT_G_TABLE[k].inf, "ct_table_select(k)");

        sc_t sk = {{k, 0, 0, 0}};
        gej_t rj;
        ge_t ra;
        ct_ecmult_gen(&rj, &sk);
        ct_gej_to_affine(&ra, &rj);
        check(fe_eq(&ra.x, &CT_G_TABLE[k].x) &&
              fe_eq(&ra.y, &CT_G_TABLE[k].y) &&
              ra.inf == CT_G_TABLE[k].inf, "ct_ecmult_gen(k) == k*G");
    }

    sc_t nm1 = {{SC_N0 - 1ULL, SC_N1, SC_N2, SC_N3}};
    gej_t rj;
    ge_t ra;
    fe_t neg_gy;
    ct_ecmult_gen(&rj, &nm1);
    ct_gej_to_affine(&ra, &rj);
    ct_fe_neg(&neg_gy, &CT_G_TABLE[1].y);
    check(ra.inf == 0ULL && fe_eq(&ra.x, &CT_G_TABLE[1].x) && fe_eq(&ra.y, &neg_gy),
          "ct_ecmult_gen(n-1) == -G");

    gej_t sumj;
    ge_t suma;
    ct_gej_add_ge(&sumj, &rj, &CT_G_TABLE[1]);
    ct_gej_to_affine(&suma, &sumj);
    check(suma.inf == 1ULL, "gej_add_ge(-G, G) == inf");

    gej_t g_j = { CT_G_TABLE[1].x, CT_G_TABLE[1].y, {{1, 0, 0, 0}} };
    ct_gej_add(&sumj, &rj, &g_j);
    ct_gej_to_affine(&suma, &sumj);
    check(suma.inf == 1ULL, "gej_add(-G, G) == inf");

    ct_gej_add_ge(&sumj, &g_j, &CT_G_TABLE[1]);
    ct_gej_to_affine(&suma, &sumj);
    check(suma.inf == 0ULL && fe_eq(&suma.x, &CT_G_TABLE[2].x) && fe_eq(&suma.y, &CT_G_TABLE[2].y),
          "gej_add_ge(G, G) == 2G");

    ct_gej_add(&sumj, &g_j, &g_j);
    ct_gej_to_affine(&suma, &sumj);
    check(suma.inf == 0ULL && fe_eq(&suma.x, &CT_G_TABLE[2].x) && fe_eq(&suma.y, &CT_G_TABLE[2].y),
          "gej_add(G, G) == 2G");

    /* ct_ecmult(2G, 3) == 6G */
    sc_t s3 = {{3, 0, 0, 0}};
    ct_ecmult(&rj, &CT_G_TABLE[2], &s3);
    ct_gej_to_affine(&ra, &rj);
    check(ra.inf == 0ULL && fe_eq(&ra.x, &CT_G_TABLE[6].x) && fe_eq(&ra.y, &CT_G_TABLE[6].y),
          "ct_ecmult(2G, 3) == 6G");
}

static void test_sha256_hmac(void) {
    uint32_t st[8] = {
        0x6a09e667U, 0xbb67ae85U, 0x3c6ef372U, 0xa54ff53aU,
        0x510e527fU, 0x9b05688cU, 0x1f83d9abU, 0x5be0cd19U
    };
    uint8_t blk[64];
    memset(blk, 0, 64);
    blk[0] = 'a'; blk[1] = 'b'; blk[2] = 'c';
    blk[3] = 0x80;
    blk[63] = 24;
    ct_sha256_compress(st, blk);
    uint8_t got[32], exp[32];
    for (int i = 0; i < 8; i++) {
        got[4*i+0] = (uint8_t)(st[i] >> 24);
        got[4*i+1] = (uint8_t)(st[i] >> 16);
        got[4*i+2] = (uint8_t)(st[i] >> 8);
        got[4*i+3] = (uint8_t)(st[i]);
    }
    hex_to_bytes("ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad", exp, 32);
    check(memcmp(got, exp, 32) == 0, "SHA-256('abc')");

    /* HMAC-SHA256 with 32-byte key (0x0b * 32) and data "Hi There" (8B) */
    uint8_t key[32];
    memset(key, 0x0b, 32);
    const uint8_t data[8] = "Hi There";
    uint8_t mac[32], mac_exp[32];
    ct_hmac_sha256(mac, key, data, 8);
    /* Python hmac.new(b'\x0b'*32, b'Hi There', hashlib.sha256).hexdigest() */
    hex_to_bytes("198a607eb44bfbc69903a0f1cf2bbdc5ba0aa3f3d9ae3c1c7a3b1696a0b68cf7", mac_exp, 32);
    check(memcmp(mac, mac_exp, 32) == 0, "HMAC-SHA256(0x0b*32, 'Hi There')");
}

__attribute__((noinline))
static void poison_stack(void) {
    volatile uint8_t buf[4096];
    for (size_t i = 0; i < sizeof(buf); i++) buf[i] = 0xAA;
}

__attribute__((noinline))
static size_t count_nonzero_stack(void) {
    volatile uint8_t buf[2048];
    size_t nz = 0;
    for (size_t i = 0; i < sizeof(buf); i++) {
        if (buf[i] != 0) nz++;
    }
    return nz;
}

static void test_ecdsa_sign(void) {
    uint8_t seckey[32], msg[32], sig65[65];
    memset(seckey, 0, 32);
    seckey[31] = 1;
    hex_to_bytes("af2bdbe1aa9b6ec1e2ade1d694f41fc71a831d0268e9891562113d8a62add1bf", msg, 32);

    poison_stack();
    uint64_t rc = ct_ecdsa_sign_envelope(sig65, seckey, msg, NULL, 0);
    size_t nz = count_nonzero_stack();
    check(rc == 1ULL, "ct_ecdsa_sign_envelope rc == 1");
    printf("stack nonzero bytes after scrub (in 2048B probe): %zu\n", nz);
    print_hex("sig_r", sig65, 32);
    print_hex("sig_s", sig65 + 32, 32);
    printf("recid: %u\n", (unsigned)sig65[64]);

    /* Verify via ct_ecdsa_verify_key AND algebraic u1*G + u2*Q */
    check(ct_ecdsa_verify_key(seckey, msg, sig65) == 1ULL, "ct_ecdsa_verify_key == 1");

    sc_t r_sc, s_sc, z_sc, s_inv, u1, u2, d_sc;
    ct_sc_from_bytes(&r_sc, sig65);
    ct_sc_from_bytes(&s_sc, sig65 + 32);
    ct_sc_from_bytes(&z_sc, msg);
    ct_sc_from_bytes(&d_sc, seckey);
    check(ct_sc_is_high(&s_sc) == 0ULL, "signature s is low-S");
    ct_sc_inv(&s_inv, &s_sc);
    ct_sc_mul(&u1, &z_sc, &s_inv);
    ct_sc_mul(&u2, &r_sc, &s_inv);
    gej_t qj, p1, p2, rp_j;
    ge_t qa, rp_a;
    ct_ecmult_gen(&qj, &d_sc);
    ct_gej_to_affine(&qa, &qj);
    ct_ecmult_gen(&p1, &u1);
    ct_ecmult(&p2, &qa, &u2);
    ct_gej_add(&rp_j, &p1, &p2);
    ct_gej_to_affine(&rp_a, &rp_j);
    uint8_t rpx_bytes[32];
    sc_t rpx_sc;
    ct_fe_to_bytes(rpx_bytes, &rp_a.x);
    ct_sc_from_bytes(&rpx_sc, rpx_bytes);
    check(rp_a.inf == 0ULL && sc_eq(&rpx_sc, &r_sc), "ECDSA algebraic verify (seckey=1)");

    /* Invalid key = 0 must fail */
    uint8_t zero_key[32];
    memset(zero_key, 0, 32);
    check(ct_ecdsa_sign_envelope(sig65, zero_key, msg, NULL, 0) == 0ULL, "seckey=0 rejected");
}

int main(void) {
    test_fe();
    test_sc();
    test_ec();
    test_sha256_hmac();
    test_ecdsa_sign();
    if (fails == 0) {
        printf("ALL CT KERNEL TESTS PASSED!\n");
        return 0;
    } else {
        fprintf(stderr, "%d TESTS FAILED!\n", fails);
        return 1;
    }
}
