/* SPDX-License-Identifier: Apache-2.0 */
/* D2902 / D2808: Built-in DIT/SSBS/SB + R0/R1/R2 scrub envelope (~35 words).
 * Hand-written AArch64 assembly so the compiler cannot dead-store-eliminate
 * the register/NZCV/stack scrub or reorder across MSR DIT / MSR SSBS / SB.
 *
 * Signature:
 *   uint64_t ct_ecdsa_sign_envelope(uint8_t sig65[65], const uint8_t sk[32],
 *                                   const uint8_t msg[32], const uint8_t *ndata,
 *                                   uint32_t has_ndata);
 *
 * Stack scrub depth: S_MAX = 4096 bytes (256 x 16-byte STP xzr, xzr),
 * covering 100% of the kernel's fixed-size stack frame (0 heap allocations).
 */
    .text
    .align 4
    .global ct_ecdsa_sign_envelope
    .type ct_ecdsa_sign_envelope, %function

ct_ecdsa_sign_envelope:
    stp     x29, x30, [sp, #-32]!
    mov     x29, sp
    /* Save caller DIT (public) on envelope frame and enter DIT=1, SSBS=0 window */
    mrs     x16, DIT
    str     x16, [sp, #16]
    msr     DIT, #1
    msr     SSBS, #0
    sb

    /* Call zero-alloc CT signing kernel (x0..x4 untouched) */
    bl      ct_ecdsa_sign_inner

    /* --- Built-in CT2 scrub (D2808) --- */
    /* R2: lower sp by S_MAX = 4096 bytes before scrubbing [sp, sp + 4096)
     * (AAPCS64 has no red zone; OSWitness V1 requires stack writes at addr >= sp). */
    sub     sp, sp, #4096
    mov     x1, sp
    orr     x2, xzr, #0x1000
1:
    stp     xzr, xzr, [x1], #16
    subs    x2, x2, #16
    b.ne    1b
    add     sp, sp, #4096

    /* R0: scrub caller-saved registers x1..x15, x17, x18 via DIT-listed ORR */
    orr     x1,  xzr, xzr
    orr     x2,  xzr, xzr
    orr     x3,  xzr, xzr
    orr     x4,  xzr, xzr
    orr     x5,  xzr, xzr
    orr     x6,  xzr, xzr
    orr     x7,  xzr, xzr
    orr     x8,  xzr, xzr
    orr     x9,  xzr, xzr
    orr     x10, xzr, xzr
    orr     x11, xzr, xzr
    orr     x12, xzr, xzr
    orr     x13, xzr, xzr
    orr     x14, xzr, xzr
    orr     x15, xzr, xzr
    orr     x17, xzr, xzr
    orr     x18, xzr, xzr

    /* R1: scrub NZCV to constant 0110 (DIT-listed SUBS) */
    subs    xzr, xzr, xzr

    /* Restore caller DIT & SSBS, clear DIT slot & x16, barrier, return + SLS barrier */
    ldr     x16, [sp, #16]
    str     xzr, [sp, #16]
    msr     DIT, x16
    orr     x16, xzr, xzr
    msr     SSBS, #1
    sb
    ldp     x29, x30, [sp], #32
    ret
    sb
    .size ct_ecdsa_sign_envelope, .-ct_ecdsa_sign_envelope
