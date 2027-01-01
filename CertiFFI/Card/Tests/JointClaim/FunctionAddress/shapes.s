// SPDX-License-Identifier: Apache-2.0
// The address of a function as a number: shapes that a compiler seldom writes. target(x) = x + 1.
        .text
        .macro begin name
        .p2align 4
        .global \name
        .hidden \name
        .type \name, %function
\name:
        .endm
        .macro finish name
        .size \name, . - \name
        .endm
        begin target
        add w0, w0, #1
        ret
        finish target
        begin plus_four         // stores the address of target + 4 at x0, made by a second ADD
        adrp x1, target
        add x1, x1, :lo12:target
        add x1, x1, #4
        str x1, [x0]
        ret
        finish plus_four
        begin near              // the same by ADR, without the second step
        adr x1, target
        str x1, [x0]
        ret
        finish near
        begin read_code         // reads the first instruction of target as data
        adrp x1, target
        add x1, x1, :lo12:target
        ldr w0, [x1]
        ret
        finish read_code
        begin from_table        // gives the address of target, from a place that the loader writes
        adrp x0, entry
        ldr x0, [x0, :lo12:entry]
        ret
        finish from_table
        begin by_blr            // calls target through a register, on every way
        stp x29, x30, [sp, #-16]!
        mov x29, sp
        adrp x1, target
        add x1, x1, :lo12:target
        blr x1
        ldp x29, x30, [sp], #16
        ret
        finish by_blr
        begin by_br             // jumps to target through a register, on every way
        adrp x16, target
        add x16, x16, :lo12:target
        br x16
        finish by_br
        begin some_blr          // calls target through a register only if w0 is negative; gives w0 else
        tbnz w0, #31, 1f
        ret
1:      stp x29, x30, [sp, #-16]!
        mov x29, sp
        adrp x1, target
        add x1, x1, :lo12:target
        blr x1
        ldp x29, x30, [sp], #16
        ret
        finish some_blr
        begin some_br           // jumps to target through a register only if w0 is negative; gives w0 else
        tbnz w0, #31, 1f
        ret
1:      adrp x16, target
        add x16, x16, :lo12:target
        br x16
        finish some_br
        .section .data.rel.ro, "aw", %progbits
        .p2align 3
        .type entry, %object
        .size entry, 8
entry:  .xword target
        .section .note.GNU-stack, "", %progbits
