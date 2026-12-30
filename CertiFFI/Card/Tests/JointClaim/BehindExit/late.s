/* Built with: gcc -nostdlib -static -no-pie -Wl,-Ttext=0x10000000 late.s -o late.elf */
        .text
        .globl late
        .type late, %function
late:   bl stop
        bl malloc
        ret
        .size late, .-late
        .globl malloc
        .type malloc, %function
malloc: mov x0, xzr
        ret
        .size malloc, .-malloc
        .globl stop
        .type stop, %function
stop:   b stop
        .size stop, .-stop
        .globl _start
_start: ret
