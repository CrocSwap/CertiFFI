// D2311 M6 (Doug D2349): the v2 signer's state at sealPos, the first EL0 state at
// Facts.postSealRootOff (v1_seal has returned), recorded three ways (same image, ASLR off, env
// empty, stdin/stdout /dev/null):
//   U: unperturbed (PR_SET_DUMPABLE(0) runs); stop by a HARDWARE breakpoint (no text write);
//      registers, FP/SIMD, TLS, /proc status; dumpable = 0 witnessed by the refused mem/maps reads.
//   P: PR_SET_DUMPABLE(0) skipped; single-stepped from launch (outline-atomics helpers run to
//      return under a BRK): step index of sealPos and of the first card entry, the same dumps plus
//      the frame chain from x29, maps, smaps Locked total, the image's mapped bytes (files).
//   N: unperturbed, SIGKILLed at a pre-seal hardware breakpoint (the PR_SET_DUMPABLE svc site).
//   A: as P, but at sealPos walk the whole mimalloc page map (D2367): owners vs TPIDR_EL0.
//   C: as P, frame chain from x29 at sealPos AND at the first card entry (D2311 L7 negative control).
//   H: as P, every VMA at the first card entry and the VMAs holding x0/x1/code (D2417).
//   E: (ct-m3, reviewer-2 MED-1 on D-CT0LAYOUT, boss D2422) PR_SET_DUMPABLE(0) skipped as in P/H, but by a
//      HARDWARE breakpoint at its svc (no single-step); then a hardware breakpoint at sealPos, then one at the card
//      entry, hit by hit, until the tracee EXITS: at EVERY post-seal card entry x0, x1, lr, the maps line holding
//      each operand's 48-byte object and its smaps Locked, the full maps at sealPos, and the pool bump pointer. The window is [sealPos, exit]; no early detach.
// Usage: sealpos <elf> U|P|N|A|C|H|E <outdir> [helpers.txt]
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <stdlib.h>
#include <stddef.h>
#include <errno.h>
#include <fcntl.h>
#include <unistd.h>
#include <sys/ptrace.h>
#include <sys/wait.h>
#include <sys/uio.h>
#include <sys/personality.h>
#include <elf.h>
#include <asm/ptrace.h>
#include <signal.h>
#define ENTRY 0x12e0c0ULL
#define SEALRET 0x12e884ULL   // Facts.postSealRootOff
#define CARD 0x1ca878ULL      // Facts.lessThanBitOff
#define PAGEMAP 0x473dc0ULL   // Facts.miPageMapOff: _mi_page_map (root pointer)
#define PMMAX 0x144a7198ULL   // _mi_page_map_max_address (nm, .bss)
#define HEAPMAIN 0x144a0000ULL // mi_process_heap_main (nm): the heap [page+64] points to
#define PRESEAL 0x12e4acULL   // Facts.entryOff + 0x3ec: after the PR_SET_DUMPABLE(0) svc (entryOff + 0x3e8)
static pid_t p; static uint64_t lb; static FILE *out;
static uint64_t hs[256], he[256]; static int nh;
static int inHelper(uint64_t o) { for (int i = 0; i < nh; i++) if (o >= hs[i] && o < he[i]) return 1; return 0; }
static void hwbp(uint64_t addr) {
  struct user_hwdebug_state d; memset(&d, 0, sizeof d);
  d.dbg_regs[0].addr = addr; d.dbg_regs[0].ctrl = (0xf << 5) | (2 << 1) | 1;
  struct iovec io = {&d, offsetof(struct user_hwdebug_state, dbg_regs) + sizeof d.dbg_regs[0]};
  if (ptrace(PTRACE_SETREGSET, p, NT_ARM_HW_BREAK, &io)) { fprintf(out, "hwbp set failed errno %d\n", errno); exit(1); }
}
static int cont_to(uint64_t addr) {   // run (passing signals) until a SIGTRAP at addr
  struct user_pt_regs r; struct iovec io = {&r, sizeof r}; int st, sig = 0;
  for (;;) {
    ptrace(PTRACE_CONT, p, 0, (void *)(long)sig); waitpid(p, &st, 0);
    if (WIFEXITED(st) || WIFSIGNALED(st)) { fprintf(out, "tracee ended before lb+%llx\n", (unsigned long long)(addr - lb)); return 0; }
    sig = WSTOPSIG(st); ptrace(PTRACE_GETREGSET, p, NT_PRSTATUS, &io);
    if (sig == SIGTRAP && r.pc == addr) return 1;
    if (sig == SIGTRAP) sig = 0;
  }
}
static void status(const char *tag) {
  char path[64], line[512]; snprintf(path, sizeof path, "/proc/%d/status", p);
  FILE *f = fopen(path, "r"); if (!f) { fprintf(out, "%s status unreadable errno %d\n", tag, errno); return; }
  while (fgets(line, sizeof line, f)) fprintf(out, "%s status %s", tag, line);
  fclose(f);
}
static void regs(const char *tag) {
  struct user_pt_regs r; struct iovec io = {&r, sizeof r};
  ptrace(PTRACE_GETREGSET, p, NT_PRSTATUS, &io);
  fprintf(out, "%s pc lb+%llx sp %llx pstate %llx\n", tag, (unsigned long long)(r.pc - lb), (unsigned long long)r.sp, (unsigned long long)r.pstate);
  for (int i = 0; i < 31; i++) fprintf(out, "%s x%d %llx\n", tag, i, (unsigned long long)r.regs[i]);
  uint64_t tls = 0; struct iovec tio = {&tls, sizeof tls};
  if (!ptrace(PTRACE_GETREGSET, p, NT_ARM_TLS, &tio)) fprintf(out, "%s tpidr %llx\n", tag, (unsigned long long)tls);
  struct user_fpsimd_state fp; struct iovec fio = {&fp, sizeof fp};
  if (!ptrace(PTRACE_GETREGSET, p, NT_PRFPREG, &fio)) {
    fprintf(out, "%s fpsr %x fpcr %x\n", tag, fp.fpsr, fp.fpcr);
    for (int i = 0; i < 32; i++) fprintf(out, "%s v%d %016llx%016llx\n", tag, i,
      (unsigned long long)(fp.vregs[i] >> 64), (unsigned long long)fp.vregs[i]);
  }
}
static int memrd(uint64_t a, void *b, size_t n) {
  char path[64]; snprintf(path, sizeof path, "/proc/%d/mem", p);
  int fd = open(path, O_RDONLY); if (fd < 0) return -errno;
  ssize_t k = pread(fd, b, n, (off_t)a); int e = errno; close(fd);
  return k == (ssize_t)n ? 0 : -(k < 0 ? e : EIO);
}
static void probe(const char *tag) {   // dumpable evidence: the reads a non-dumpable tracee refuses
  struct user_pt_regs r; struct iovec io = {&r, sizeof r}; ptrace(PTRACE_GETREGSET, p, NT_PRSTATUS, &io);
  uint64_t w; int e = memrd(r.sp, &w, 8); fprintf(out, "%s probe mem-read(sp) %s %d\n", tag, e ? "REFUSED errno" : "ok", -e);
  errno = 0; long pk = ptrace(PTRACE_PEEKDATA, p, (void *)r.sp, 0);
  fprintf(out, "%s probe peekdata(sp) %s %d\n", tag, (pk == -1 && errno) ? "REFUSED errno" : "ok", errno);
  char path[64]; snprintf(path, sizeof path, "/proc/%d/maps", p); FILE *f = fopen(path, "r");
  char line[512]; int got = f && fgets(line, sizeof line, f) != NULL;
  fprintf(out, "%s probe maps %s %d\n", tag, got ? "ok" : "REFUSED errno", got ? 0 : errno); if (f) fclose(f);
}
static void frames(const char *tag) {
  struct user_pt_regs r; struct iovec io = {&r, sizeof r}; ptrace(PTRACE_GETREGSET, p, NT_PRSTATUS, &io);
  uint64_t fp = r.regs[29];
  for (int i = 0; i < 64 && fp; i++) {
    uint64_t rec[2]; if (memrd(fp, rec, 16)) { fprintf(out, "%s frame %d fp %llx UNREADABLE\n", tag, i, (unsigned long long)fp); break; }
    fprintf(out, "%s frame %d fp %llx next %llx lr %llx (lb+%llx)\n", tag, i, (unsigned long long)fp,
      (unsigned long long)rec[0], (unsigned long long)rec[1], (unsigned long long)(rec[1] - lb));
    if (rec[0] <= fp) { fprintf(out, "%s frame chain ends (next <= fp)\n", tag); break; }
    fp = rec[0];
  }
}
static void memdumps(const char *tag, const char *dir) {
  struct user_pt_regs r; struct iovec io = {&r, sizeof r}; ptrace(PTRACE_GETREGSET, p, NT_PRSTATUS, &io);
  frames(tag);
  char path[256], line[512]; snprintf(path, sizeof path, "/proc/%d/maps", p); FILE *f = fopen(path, "r");
  int seg = 0;
  while (f && fgets(line, sizeof line, f)) {
    fprintf(out, "%s map %s", tag, line);
    unsigned long long a, b; char perm[8];
    if (sscanf(line, "%llx-%llx %7s", &a, &b, perm) == 3 && strstr(line, ".elf") && perm[2] != 'w') {
      char fn[300]; snprintf(fn, sizeof fn, "%s/%s-image-%llx-%s.bin", dir, tag, a, perm);
      FILE *g = fopen(fn, "w"); static uint8_t buf[1 << 16];
      for (unsigned long long x = a; x < b; x += sizeof buf) { size_t n = b - x < sizeof buf ? b - x : sizeof buf;
        if (memrd(x, buf, n)) { fprintf(out, "%s image read failed at %llx\n", tag, x); break; } fwrite(buf, 1, n, g); }
      fclose(g); seg++;
    }
  }
  if (f) fclose(f);
  fprintf(out, "%s image segments dumped %d\n", tag, seg);
  snprintf(path, sizeof path, "/proc/%d/smaps", p); f = fopen(path, "r"); long lk = 0, rss = 0, v;
  while (f && fgets(line, sizeof line, f)) { if (sscanf(line, "Locked: %ld kB", &v) == 1) lk += v; if (sscanf(line, "Rss: %ld kB", &v) == 1) rss += v; }
  if (f) fclose(f);
  fprintf(out, "%s smaps Locked total %ld kB, Rss total %ld kB\n", tag, lk, rss);
}

static uint64_t rd64(uint64_t a, int *ok) { uint64_t w = 0; *ok = memrd(a, &w, 8) == 0; return w; }
// D2367: the whole mimalloc v3 page map at sealPos. L1 = *(_mi_page_map), L2 = L1[i] (i < l1Len),
// page = L2[j] (j < 8192); for every non-null page struct: owner word [pg+0] vs TPIDR_EL0.
static void pagemap(void) {
  uint64_t tls = 0; struct iovec tio = {&tls, sizeof tls}; ptrace(PTRACE_GETREGSET, p, NT_ARM_TLS, &tio);
  int ok; uint64_t l1 = rd64(lb + PAGEMAP, &ok), mx = rd64(lb + PMMAX, &ok);
  uint64_t l1Len = (mx + (1ULL << 29) - 1) >> 29;
  fprintf(out, "pm tpidr %llx pageMap@lb+%llx = %llx max_address %llx l1Len %llu l2Len 8192\n",
    (unsigned long long)tls, PAGEMAP, (unsigned long long)l1, (unsigned long long)mx, (unsigned long long)l1Len);
  static uint64_t L1[1 << 20], L2[8192], seen[1 << 16]; int ns = 0;
  if (l1Len > (1 << 20) || memrd(l1, L1, l1Len * 8)) { fprintf(out, "pm L1 unreadable\n"); return; }
  unsigned long long nl2 = 0, nent = 0, npg = 0, exact = 0, low2 = 0, other = 0;
  for (uint64_t i = 0; i < l1Len; i++) {
    if (!L1[i]) continue;
    nl2++;
    if (memrd(L1[i], L2, sizeof L2)) { fprintf(out, "pm L2[%llu] %llx unreadable\n", (unsigned long long)i, (unsigned long long)L1[i]); continue; }
    for (int j = 0; j < 8192; j++) {
      uint64_t pg = L2[j]; if (!pg) continue;
      nent++;
      int dup = 0; for (int k = 0; k < ns; k++) if (seen[k] == pg) { dup = 1; break; }
      if (dup) continue;
      if (ns < (1 << 16)) seen[ns++] = pg;
      npg++;
      uint8_t h[72]; if (memrd(pg, h, sizeof h)) { fprintf(out, "pm page %llx unreadable\n", (unsigned long long)pg); continue; }
      uint64_t own, fl, sub; uint32_t used; memcpy(&own, h, 8); memcpy(&used, h + 16, 4); memcpy(&fl, h + 24, 8); memcpy(&sub, h + 64, 8);
      const char *k = own == tls ? "exact" : ((own ^ tls) <= 3 ? "low2" : "OTHER");
      if (own == tls) exact++; else if ((own ^ tls) <= 3) low2++; else other++;
      fprintf(out, "pm page %llx (L1 %llu, L2 %d, VA %llx) owner %llx %s used %u b22 %u free %llx subproc %llx\n",
        (unsigned long long)pg, (unsigned long long)i, j, (unsigned long long)((i << 29) | ((uint64_t)j << 16)),
        (unsigned long long)own, k, used, h[22], (unsigned long long)fl, (unsigned long long)sub);
    }
  }
  fprintf(out, "pm SUMMARY non-null L1 %llu, non-null L2 entries %llu, distinct page structs %llu: owner == tpidr exactly %llu, low-2-bits only %llu, other %llu\n",
    nl2, nent, npg, exact, low2, other);
  // _mi_arenas_page_abandon: x23 = [page+64]; ldadd8 1 at x23 + 0x70 + 8*bin (bin <= 0x3c).
  unsigned long long nz = 0, nh = 0;
  for (int k = 0; k < ns; k++) { uint64_t h = rd64(seen[k] + 64, &ok); if (h != lb + HEAPMAIN) nh++; }
  fprintf(out, "pm pages whose [pg+64] != lb+%llx (mi_process_heap_main): %llu\n", HEAPMAIN, nh);
  for (int b = 0; b < 61; b++) { uint64_t c = rd64(lb + HEAPMAIN + 0x70 + 8 * b, &ok);
    if (!ok) { fprintf(out, "pm abandoned[%d] unreadable\n", b); continue; }
    if (c) { nz++; fprintf(out, "pm abandoned[%d] = %llu\n", b, (unsigned long long)c); } }
  fprintf(out, "pm abandoned_count[0..60] at lb+%llx+0x70: %llu nonzero\n", HEAPMAIN, nz);
}

// D2417: at the card entry, every VMA, the VMA holding x0's object (secret operand) and its limbs,
// the VMA holding the card code, and the VMA holding x1's object (public operand).
static void vmas(const char *tag) {
  struct user_pt_regs r; struct iovec io = {&r, sizeof r}; ptrace(PTRACE_GETREGSET, p, NT_PRSTATUS, &io);
  uint64_t q[3] = {r.regs[0], r.pc, r.regs[1]}; const char *nm[3] = {"x0-object(secret)", "card-code", "x1-object(public)"};
  char path[64], line[512]; snprintf(path, sizeof path, "/proc/%d/maps", p); FILE *f = fopen(path, "r");
  if (!f) { fprintf(out, "%s maps unreadable errno %d\n", tag, errno); return; }
  while (fgets(line, sizeof line, f)) {
    unsigned long long a, b; fprintf(out, "%s map %s", tag, line);
    if (sscanf(line, "%llx-%llx", &a, &b) != 2) continue;
    for (int k = 0; k < 3; k++) {
      uint64_t lo = q[k], hi = q[k] + (k == 1 ? 140 : 48);
      if (lo >= a && hi <= b) fprintf(out, "%s HOLDS %s [%llx,%llx) in VMA [%llx,%llx) size %llu: %s", tag, nm[k],
        (unsigned long long)lo, (unsigned long long)hi, a, b, b - a, line);
    }
  }
  fclose(f);
  snprintf(path, sizeof path, "/proc/%d/smaps", p); f = fopen(path, "r"); unsigned long long a = 0, b = 0;
  while (f && fgets(line, sizeof line, f)) {
    unsigned long long x, y; long v;
    if (sscanf(line, "%llx-%llx", &x, &y) == 2) { a = x; b = y; continue; }
    if (a <= r.regs[0] && r.regs[0] < b && sscanf(line, "Locked: %ld kB", &v) == 1)
      fprintf(out, "%s x0 VMA Locked %ld kB of %llu kB\n", tag, v, (b - a) / 1024);
  }
  if (f) fclose(f);
  uint64_t nx = 0; int e = memrd(lb + 0x490000, &nx, 8);   // Facts.v2PoolNextOff: the pool bump pointer
  fprintf(out, "%s v2PoolNext [lb+0x490000] = %llx (lb+%llx)%s; v2Pool base lb+0x4a0000 = %llx\n", tag,
    (unsigned long long)nx, (unsigned long long)(nx - lb), e ? " UNREADABLE" : "", (unsigned long long)(lb + 0x4a0000));
}
static void hwoff(void) {
  struct user_hwdebug_state d; memset(&d, 0, sizeof d);
  struct iovec io = {&d, offsetof(struct user_hwdebug_state, dbg_regs) + sizeof d.dbg_regs[0]};
  if (ptrace(PTRACE_SETREGSET, p, NT_ARM_HW_BREAK, &io)) { fprintf(out, "hwbp clear failed errno %d\n", errno); exit(1); }
}
static void entryE(unsigned long long k) {
  struct user_pt_regs r; struct iovec io = {&r, sizeof r}; ptrace(PTRACE_GETREGSET, p, NT_PRSTATUS, &io);
  fprintf(out, "E entry %llu pc lb+%llx x0 %llx x1 %llx lr lb+%llx\n", k, (unsigned long long)(r.pc - lb),
    (unsigned long long)r.regs[0], (unsigned long long)r.regs[1], (unsigned long long)(r.regs[30] - lb));
  for (int o = 0; o < 2; o++) {
  char path[64], line[512]; unsigned long long a = 0, b = 0, x; long v; int in = 0, held = 0;
  snprintf(path, sizeof path, "/proc/%d/smaps", p); FILE *f = fopen(path, "r");
  if (!f) { fprintf(out, "E entry %llu smaps unreadable errno %d\n", k, errno); exit(1); }
  while (fgets(line, sizeof line, f)) {
    unsigned long long y;
    if (sscanf(line, "%llx-%llx", &x, &y) == 2) { a = x; b = y; in = a <= r.regs[o] && r.regs[o] + 48 <= b;
      if (in) { held++; fprintf(out, "E entry %llu x%dmap %s", k, o, line); } continue; }
    if (in && sscanf(line, "Locked: %ld kB", &v) == 1)
      fprintf(out, "E entry %llu x%dlock %ld kB of %llu kB\n", k, o, v, (b - a) / 1024);
  }
  fclose(f);
  if (held != 1) fprintf(out, "E entry %llu x%d object in %d VMAs\n", k, o, held);
  }
  uint64_t nx = 0; int e = memrd(lb + 0x490000, &nx, 8);   // Facts.v2PoolNextOff
  fprintf(out, "E entry %llu poolnext %llx%s\n", k, (unsigned long long)nx, e ? " UNREADABLE" : "");
}
static int runE(void) {
  struct user_pt_regs r; struct iovec io = {&r, sizeof r}; int st;
  hwbp(lb + PRESEAL - 4);
  if (!cont_to(lb + PRESEAL - 4)) return 1;
  uint32_t w = 0; memrd(r.pc = lb + PRESEAL - 4, &w, 4); ptrace(PTRACE_GETREGSET, p, NT_PRSTATUS, &io);
  if (w != 0xd4000001 || r.regs[8] != 167 || r.regs[0] != 4 || r.regs[1] != 0) { fprintf(out, "E: svc site is not PR_SET_DUMPABLE(0)\n"); return 1; }
  r.pc += 4; r.regs[0] = 0; ptrace(PTRACE_SETREGSET, p, NT_PRSTATUS, &io);
  fprintf(out, "E skipped PR_SET_DUMPABLE(0) at lb+%llx\n", PRESEAL - 4);
  hwbp(lb + SEALRET);
  if (!cont_to(lb + SEALRET)) return 1;
  fprintf(out, "E window start: sealPos lb+%llx reached\n", SEALRET);
  { char path[64], line[512]; snprintf(path, sizeof path, "/proc/%d/maps", p); FILE *f = fopen(path, "r");
    if (!f) { fprintf(out, "E maps unreadable errno %d\n", errno); return 1; }
    while (fgets(line, sizeof line, f)) fprintf(out, "E map %s", line); fclose(f); }
  hwbp(lb + CARD);
  unsigned long long k = 0; int sig = 0;
  for (;;) {
    ptrace(PTRACE_CONT, p, 0, (void *)(long)sig); waitpid(p, &st, 0);
    if (WIFEXITED(st)) { fprintf(out, "E window end: tracee exited status %d; post-seal card entries %llu\n", WEXITSTATUS(st), k); return 0; }
    if (WIFSIGNALED(st)) { fprintf(out, "E window end: tracee killed by signal %d; post-seal card entries %llu\n", WTERMSIG(st), k); return 1; }
    sig = WSTOPSIG(st); ptrace(PTRACE_GETREGSET, p, NT_PRSTATUS, &io);
    if (sig == SIGTRAP && r.pc == lb + CARD) {
      entryE(++k); sig = 0;
      hwoff(); ptrace(PTRACE_SINGLESTEP, p, 0, 0); waitpid(p, &st, 0);
      if (!WIFSTOPPED(st)) { fprintf(out, "E: tracee ended in the step over the card entry\n"); return 1; }
      hwbp(lb + CARD); continue;
    }
    if (sig == SIGTRAP) sig = 0; else fprintf(out, "E passing signal %d\n", sig);
  }
}
int main(int c, char **v) {
  char mode = v[2][0]; const char *dir = v[3];
  char fn[256]; snprintf(fn, sizeof fn, "%s/%c.txt", dir, mode); out = fopen(fn, "w"); setvbuf(out, 0, _IONBF, 0);
  if (c > 4) { FILE *hf = fopen(v[4], "r"); unsigned long long a, b;
    while (nh < 256 && fscanf(hf, "%llx %llx", &a, &b) == 2) { hs[nh] = a; he[nh] = b; nh++; } fclose(hf); }
  p = fork();
  if (!p) {
    int fd = open("/dev/null", O_RDWR); dup2(fd, 0); dup2(fd, 1);
    personality(ADDR_NO_RANDOMIZE); ptrace(PTRACE_TRACEME, 0, 0, 0);
    execve(v[1], (char *[]){v[1], 0}, (char *[]){0}); _exit(127);
  }
  int st; waitpid(p, &st, 0);
  struct user_pt_regs r; struct iovec io = {&r, sizeof r};
  ptrace(PTRACE_GETREGSET, p, NT_PRSTATUS, &io); lb = r.pc - ENTRY;
  fprintf(out, "mode %c lb %llx\n", mode, (unsigned long long)lb);
  regs("launch");
  if (mode == 'E') return runE();
  if (mode == 'U' || mode == 'N') {
    uint64_t at = lb + (mode == 'U' ? SEALRET : PRESEAL);
    hwbp(at);
    if (!cont_to(at)) return 1;
    const char *tag = mode == 'U' ? "seal" : "preseal";
    regs(tag); status(tag); probe(tag);
    if (mode == 'N') memdumps(tag, dir);
    kill(p, SIGKILL); waitpid(p, &st, 0);
    fprintf(out, "%s tracee SIGKILLed here (%s)\n", tag, mode == 'N' ? "NONE arm: before the seal returns" : "after the dump");
    return 0;
  }
  // P: single-step with the dumpable prctl skipped
  unsigned long long n = 0, nseal = 0; int skipped = 0;
  for (;;) {
    uint64_t pc0 = r.pc;
    if (inHelper(pc0 - lb)) {
      uint64_t lr = r.regs[30]; long orig = ptrace(PTRACE_PEEKTEXT, p, (void *)lr, 0);
      ptrace(PTRACE_POKETEXT, p, (void *)lr, (void *)((orig & ~0xffffffffL) | 0xd4200000L));
      ptrace(PTRACE_CONT, p, 0, 0); waitpid(p, &st, 0);
      ptrace(PTRACE_POKETEXT, p, (void *)lr, (void *)orig);
      ptrace(PTRACE_GETREGSET, p, NT_PRSTATUS, &io);
      if (r.pc != lr) { fprintf(out, "helper return mismatch\n"); return 1; }
      n += 6; continue;
    }
    if (!skipped && r.regs[8] == 167 && r.regs[0] == 4 && r.regs[1] == 0) {
      uint32_t w = 0; memrd(pc0, &w, 4);
      if (w == 0xd4000001) { r.pc += 4; r.regs[0] = 0; ptrace(PTRACE_SETREGSET, p, NT_PRSTATUS, &io);
        skipped = 1; n++; fprintf(out, "skipped PR_SET_DUMPABLE(0) at step %llu\n", n); continue; }
    }
    ptrace(PTRACE_SINGLESTEP, p, 0, 0); waitpid(p, &st, 0);
    if (WIFEXITED(st)) { fprintf(out, "exited after %llu steps\n", n); return 1; }
    n++; ptrace(PTRACE_GETREGSET, p, NT_PRSTATUS, &io);
    if (r.pc == lb + SEALRET && !nseal) {
      nseal = n; fprintf(out, "sealPos step %llu (pre-seal steps %llu)\n", n, n);
      if (mode == 'A') { regs("seal"); pagemap(); break; }
      if (mode == 'C') { regs("seal"); frames("seal"); continue; }   // no P dumps (they overwrite P files)
      if (mode == 'H') continue;   // nothing at sealPos; no P dumps
      regs("seal"); status("seal"); probe("seal"); memdumps("seal", dir);
    }
    if (r.pc == lb + CARD && nseal) { fprintf(out, "card entry step %llu (post-seal steps to card %llu)\n", n, n - nseal);
      if (mode == 'C') { regs("card"); frames("card"); }
      if (mode == 'H') { regs("card"); vmas("card"); }
      break; }
  }
  kill(p, SIGKILL); return 0;
}
