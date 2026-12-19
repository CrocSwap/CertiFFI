# p2facts.py spec: sve-b P2 (AllocSmallIn) one-level facts at the v2 image of record d69f2a75
import os
sha256 = "d69f2a7503ffc80b2791ba390ec78c6538e89d38c40c60d930692f6e838d607b"
# Symbol interval with the non-object functions removed. The complete name set is pinned.
first_func = "_Z20_mi_page_ptr_unalignPK9mi_page_sPKv"
last_func = "_ZL22mi_error_bad_alignmentmmm"
exclude = {"mi_theap_malloc", "mi_theap_calloc", "mi_theap_zalloc", "mi_theap_malloc_small",
           "mi_theap_zalloc_small", "_Z24_mi_theap_malloc_zero_exP10mi_theap_smbmPP9mi_page_s",
           "__clang_call_terminate"}
funcs_sha256 = "5f7c99357b8e0e41abbf46469cdef8b51b9b3750f6617f4ca2b7b1228ce89dc5"
seg = "seg1"
seg_vaddr_name = "Facts.load1Vaddr"
pool_syms = ["v2_pool_mmap", "v2_pool_munmap", "v2_pool_mprotect", "v2_pool_madvise"]
# DATA (no claim about what they do): every other direct exit of the 520 functions
helper_syms = [
    "_ZNSt9bad_allocC1Ev", "_ZSt15get_new_handlerv",
    "__aarch64_cas8_acq_rel", "__aarch64_cas8_rel", "__aarch64_cas8_relax",
    "__aarch64_ldadd8_acq_rel", "__aarch64_ldadd8_relax", "__aarch64_ldclr8_acq_rel",
    "__aarch64_ldclr8_relax", "__aarch64_ldset8_acq_rel", "__aarch64_ldset8_relax",
    "__aarch64_swp8_rel", "__aarch64_swp8_relax",
    "__access", "__clang_call_terminate", "__clock_gettime", "__close",
    "__cxa_allocate_exception", "__cxa_begin_catch", "__cxa_end_catch", "__cxa_throw",
    "__errno_location", "__getrusage", "__open", "__prctl",
    "__pthread_key_create", "__pthread_key_delete", "__pthread_mutex_destroy",
    "__pthread_mutex_lock", "__pthread_mutex_trylock", "__pthread_mutex_unlock",
    "__pthread_setspecific", "__realpath", "__sleep", "__sysconf", "__sysinfo",
    "__wrap_memcpy", "__wrap_memset", "clock", "fputs", "getenv",
    "lean_internal_panic_out_of_memory", "pathconf", "read", "strtol"]
syscall_sym = "syscall"
syscall_nrs = [168, 278, 235]  # getcpu, getrandom, mbind (sve-b / runtime-arch)
errno_sym = "__errno_location"
forbidden_syms = ["__mmap", "mmap", "__mmap64", "mmap64", "__munmap", "munmap", "__mprotect",
                  "mprotect", "__madvise", "madvise", "mremap", "__mremap"]
ns = "CertiFFI.Programs.Signer.Runtime.MimallocP2"
signerfacts_module = "CertiFFI.Programs.Signer.Function.Runtime.Defs.SignerFacts"
signerfacts_ns = "CertiFFI.Programs.Signer.Runtime.SignerFacts"
defs_module = "CertiFFI.Programs.Signer.Function.Runtime.Defs.MimallocP2"
proofs_module = "CertiFFI.Programs.Signer.Function.Runtime.Proofs.MimallocP2"
defs_path = "CertiFFI/Programs/Signer/Function/Runtime/Defs/MimallocP2.lean"
proofs_path = "CertiFFI/Programs/Signer/Function/Runtime/Proofs/MimallocP2.lean"
