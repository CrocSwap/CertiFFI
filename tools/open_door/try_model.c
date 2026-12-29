// SPDX-License-Identifier: Apache-2.0
// Run trusted local functions. A separate process catches accidents, not hostile code.
#define _GNU_SOURCE
#include <dlfcn.h>
#include <elf.h>
#include <errno.h>
#include <fcntl.h>
#include <link.h>
#include <stdint.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <unistd.h>

static void fail(const char *why) {
    fprintf(stderr, "%s\n", why);
    _exit(2);
}

static size_t page;

#ifndef PRELOAD
static uintptr_t load_static(const char *path) {
    int fd = open(path, O_RDONLY);
    Elf64_Ehdr e;
    if (fd < 0 || read(fd, &e, sizeof e) != sizeof e ||
        e.e_type != ET_EXEC || e.e_phentsize != sizeof(Elf64_Phdr))
        fail("Cannot read the fixed program.");
    for (unsigned i = 0; i < e.e_phnum; i++) {
        Elf64_Phdr h;
        if (pread(fd, &h, sizeof h, e.e_phoff + i * sizeof h) != sizeof h)
            fail("Cannot read a segment header.");
        if (h.p_type != PT_LOAD || !h.p_memsz) continue;
        size_t lead = h.p_vaddr % page, n = lead + h.p_memsz;
        if (n < lead || h.p_filesz > h.p_memsz ||
            (h.p_flags & (PF_W|PF_X)) == (PF_W|PF_X))
            fail("Invalid or writable code segment.");
        void *start = (void *)(h.p_vaddr - lead);
        void *area = mmap(start, n, PROT_READ|PROT_WRITE,
                          MAP_PRIVATE|MAP_ANONYMOUS|MAP_FIXED_NOREPLACE, -1, 0);
        if (area == MAP_FAILED || area != start)
            fail("Cannot place a segment at its own address.");
        char *p = (char *)area + lead;
        if (pread(fd, p, h.p_filesz, h.p_offset) != (ssize_t)h.p_filesz)
            fail("Cannot read a load segment.");
        int prot = (h.p_flags & PF_R ? PROT_READ : 0) |
                   (h.p_flags & PF_X ? PROT_EXEC : 0) |
                   (h.p_flags & PF_W ? PROT_WRITE : 0);
        if (h.p_flags & PF_X) __builtin___clear_cache(p, p + h.p_filesz);
        if (mprotect(area, n, prot)) fail("Cannot set segment permissions.");
    }
    close(fd);
    return 0;
}

static uintptr_t load_library(const char *path) {
    void *handle = dlopen(path, RTLD_NOW | RTLD_LOCAL);
    struct link_map *map;
    if (!handle || dlinfo(handle, RTLD_DI_LINKMAP, &map))
        fail(dlerror() ?: "Cannot load the library.");
    return map->l_addr;
}
#endif

// The saved stack pointer must be reachable even if the callee changed sp.
// Words 0..7 are x0..7, 8..18 x19..29, 19..26 d8..15, 27 the sp change.
__attribute__((visibility("hidden"))) uint64_t trial_regs[28], trial_sp, trial_top;
extern void invoke(uintptr_t);
asm(
".text\n"
".local invoke\n"
"invoke:\n"
"  sub sp, sp, #160\n"
"  stp x19,x20,[sp,#0]\n"
"  stp x21,x22,[sp,#16]\n"
"  stp x23,x24,[sp,#32]\n"
"  stp x25,x26,[sp,#48]\n"
"  stp x27,x28,[sp,#64]\n"
"  stp x29,x30,[sp,#80]\n"
"  stp d8,d9,[sp,#96]\n"
"  stp d10,d11,[sp,#112]\n"
"  stp d12,d13,[sp,#128]\n"
"  stp d14,d15,[sp,#144]\n"
"  adrp x9,trial_sp\n"
"  mov x10,sp\n"
"  str x10,[x9,:lo12:trial_sp]\n"
"  adrp x9,trial_top\n"
"  ldr x10,[x9,:lo12:trial_top]\n"
"  mov sp,x10\n"
"  mov x16,x0\n"
"  adrp x9,trial_regs\n"
"  add x9,x9,:lo12:trial_regs\n"
"  ldp x0,x1,[x9,#0]\n"
"  ldp x2,x3,[x9,#16]\n"
"  ldp x4,x5,[x9,#32]\n"
"  ldp x6,x7,[x9,#48]\n"
"  ldp x19,x20,[x9,#64]\n"
"  ldp x21,x22,[x9,#80]\n"
"  ldp x23,x24,[x9,#96]\n"
"  ldp x25,x26,[x9,#112]\n"
"  ldp x27,x28,[x9,#128]\n"
"  ldr x29,[x9,#144]\n"
"  ldp d8,d9,[x9,#152]\n"
"  ldp d10,d11,[x9,#168]\n"
"  ldp d12,d13,[x9,#184]\n"
"  ldp d14,d15,[x9,#200]\n"
"  blr x16\n"
"  adrp x9,trial_regs\n"
"  add x9,x9,:lo12:trial_regs\n"
"  stp x0,x1,[x9,#0]\n"
"  stp x2,x3,[x9,#16]\n"
"  stp x4,x5,[x9,#32]\n"
"  stp x6,x7,[x9,#48]\n"
"  stp x19,x20,[x9,#64]\n"
"  stp x21,x22,[x9,#80]\n"
"  stp x23,x24,[x9,#96]\n"
"  stp x25,x26,[x9,#112]\n"
"  stp x27,x28,[x9,#128]\n"
"  str x29,[x9,#144]\n"
"  stp d8,d9,[x9,#152]\n"
"  stp d10,d11,[x9,#168]\n"
"  stp d12,d13,[x9,#184]\n"
"  stp d14,d15,[x9,#200]\n"
"  adrp x10,trial_sp\n"
"  ldr x10,[x10,:lo12:trial_sp]\n"
"  adrp x12,trial_top\n"
"  ldr x12,[x12,:lo12:trial_top]\n"
"  sub x11,sp,x12\n"
"  str x11,[x9,#216]\n"
"  mov sp,x10\n"
"  ldp x19,x20,[sp,#0]\n"
"  ldp x21,x22,[sp,#16]\n"
"  ldp x23,x24,[sp,#32]\n"
"  ldp x25,x26,[sp,#48]\n"
"  ldp x27,x28,[sp,#64]\n"
"  ldp x29,x30,[sp,#80]\n"
"  ldp d8,d9,[sp,#96]\n"
"  ldp d10,d11,[sp,#112]\n"
"  ldp d12,d13,[sp,#128]\n"
"  ldp d14,d15,[sp,#144]\n"
"  add sp,sp,#160\n"
"  ret\n");

static void fault(int sig, siginfo_t *si, void *context) {
    (void)context;
    uintptr_t addr = (uintptr_t)si->si_addr;
    ssize_t sent = write(STDERR_FILENO, &addr, sizeof addr);
    (void)sent;
    _exit(128 + sig);
}

static void serve(uintptr_t base) {
    struct sigaction sa = {.sa_sigaction = fault, .sa_flags = SA_SIGINFO};
    sigemptyset(&sa.sa_mask);
    sigaction(SIGSEGV, &sa, NULL);
    sigaction(SIGBUS, &sa, NULL);
    struct rlimit no_core = {0,0};
    setrlimit(RLIMIT_CORE, &no_core);
    uintptr_t entry = base + strtoull(getenv("TRY_AT"), NULL, 0);
    size_t count = strtoul(getenv("TRY_COUNT"), NULL, 10);
    size_t room = strtoul(getenv("TRY_ROOM"), NULL, 10);
    if (count > 256 || !room || room % page) fail("Invalid area sizes.");
    // Give the function its own stack. Filling it cannot disturb the driver.
    size_t depth = strtoul(getenv("TRY_STACK"), NULL, 10);
    depth = (depth + page - 1) / page * page;
    char *stack = mmap(NULL, depth + 2*page, PROT_NONE,
                       MAP_PRIVATE|MAP_ANONYMOUS, -1, 0);
    if (stack == MAP_FAILED || mprotect(stack+page, depth, PROT_READ|PROT_WRITE))
        fail("Cannot place the trial stack.");
    trial_top = (uintptr_t)(stack + page + depth);
    unsigned pattern = 0;
    char *start[256], *arg[256];
    uint64_t sizes[256], side;
    for (size_t i = 0; i < count; i++) {
        char *p = mmap(NULL, room + 2*page, PROT_NONE,
                       MAP_PRIVATE|MAP_ANONYMOUS, -1, 0);
        if (p == MAP_FAILED || mprotect(p+page, room, PROT_READ|PROT_WRITE))
            fail("Cannot place a guard page.");
        start[i] = p + page;
    }
    fwrite("TRYMODEL", 1, 8, stdout);
    fwrite(start, sizeof(void *), count, stdout);
    fflush(stdout);
    while (fread(&side, sizeof side, 1, stdin)) {
        if (fread(sizes, sizeof *sizes, count, stdin) != count ||
            fread(trial_regs, sizeof trial_regs, 1, stdin) != 1)
            fail("Short call header.");
        for (size_t i = 0; i < count; i++) {
            size_t n = sizes[i];
            if (n > room) fail("An area is too large.");
            arg[i] = start[i] + (side ? 0 : room-n);
            if (fread(arg[i], 1, n, stdin) != n) fail("Short call data.");
        }
        // Every byte changes, including between the two placements of one call.
        pattern = pattern % 255 + 1;
        memset(stack + page, pattern, depth);
        alarm(2);
        invoke(entry);
        alarm(0);
        fwrite(trial_regs, sizeof trial_regs, 1, stdout);
        for (size_t i = 0; i < count; i++)
            fwrite(arg[i], 1, sizes[i], stdout);
        fflush(stdout);
    }
    _exit(0);
}
#ifdef PRELOAD
static int first(struct dl_phdr_info *info, size_t n, void *out) {
    (void)n;
    *(uintptr_t *)out = info->dlpi_addr;
    return 1;
}
__attribute__((constructor)) static void before_main(void) {
    if (!getenv("TRY_AT")) return;
    uintptr_t base = 0;
    page = sysconf(_SC_PAGESIZE);
    dl_iterate_phdr(first, &base);
    serve(base);
}
#else
int main(int argc, char **argv) {
    page = sysconf(_SC_PAGESIZE);
    if (argc != 3 || !getenv("TRY_AT")) return 2;
    serve(!strcmp(argv[1], "static") ? load_static(argv[2]) : load_library(argv[2]));
}
#endif
