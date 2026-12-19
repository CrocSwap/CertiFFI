# programfacts.py spec v2: the signer image of record d69f2a75 (D2139/D2170, re-pin D2174)
import os
sha256 = "d69f2a7503ffc80b2791ba390ec78c6538e89d38c40c60d930692f6e838d607b"
ns = "CertiFFI.Programs.Signer.Runtime.SignerFacts"
defs_module = "CertiFFI.Programs.Signer.Function.Runtime.Defs.SignerFacts"
proofs_module = "CertiFFI.Programs.Signer.Function.Runtime.Proofs.SignerFacts"
defs_path = "CertiFFI/Programs/Signer/Function/Runtime/Defs/SignerFacts.lean"
proofs_path = "CertiFFI/Programs/Signer/Function/Runtime/Proofs/SignerFacts.lean"
seal_symbol = "v1_seal"
marker_call = "secp256k1_ecdsa_sign"  # D-SEALMARK: located (D2177), no literal
seal_window = 16  # max words from BL v1_seal to the card call
cards = [
    ("lessThanBit", "lp_secp256k1_Secp256k1_Words_lessThanBit",
     "CertiFFI.Programs.Signer.Function.Card.LessThanBit.codeBytes"),
    # no regression row: PremiseM2.isCanonicalCode IS isCanonicalWords, tied to the card's bytes by
    # isCanonicalWords_bytes and carried into the premise (reviewer-2 STEP B (a), sve-c), so the
    # proofs module does not import PremiseM2 (PremiseM2 imports it)
    ("isCanonical", "lp_secp256k1_Secp256k1_Scalar_isCanonical", None),
]
proofs_imports = ["CertiFFI.Programs.Signer.Function.Card.LessThanBit.View"]
# D2139 static allocator pool (bump-only .bss, locked by mlockall before the seal; sve-b row V)
zero_ranges = [("v2Pool", "v2_pool"), ("v2PoolNext", "v2_pool_next")]
# D2177: named image constants -> CertiFFI/Programs/Signer/Facts.lean + CertiFFI/Programs/Signer/Inputs/facts/signer.tsv
facts_ns = "CertiFFI.Programs.Signer.Facts"
facts_module = "CertiFFI.Programs.Signer.Interface.Facts"  # C-thin: an Interface module
facts_path = "CertiFFI/Programs/Signer/Interface/Facts.lean"
facts_tsv = "CertiFFI/Programs/Signer/Inputs/facts/signer.tsv"
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "signer_named.py")).read())
words_bytes = "CertiFFI.Programs.Signer.Function.Card.LessThanBit.wordBytes"
filter_symbol = "v2_filter"  # D2177 R4a: seccomp filter facts from its bytes
# Row V (sve-b, 2026-12-17): fast path S (cards), cut list C (a list only: no premise, no claim),
# F2 data ranges (the witness Pool; the TLS block stays a row parameter)
fast_path = [("isCanonical", "lp_secp256k1_Secp256k1_Scalar_isCanonical"),
             ("lessThanBit", "lp_secp256k1_Secp256k1_Words_lessThanBit"),
             ("allocSmallCore", "lean_alloc_small_object_core"),
             ("freeObjectFn", "lean_free_object"), ("decRefCold", "lean_dec_ref_cold"),
             ("miFree", "mi_free"), ("miFreeSize", "mi_free_size"),
             ("ldadd4AcqRel", "__aarch64_ldadd4_acq_rel")]
cuts = ["_Z18_mi_malloc_genericP10mi_theap_smmPP9mi_page_s", "lean_internal_panic_out_of_memory",
        "_ZN4lean3mpzD1Ev", "_ZL21mi_free_generic_localP9mi_page_sPv",
        "_Z15_mi_page_retireP9mi_page_s",
        "_ZL18mi_free_generic_mtP9mi_page_sPvb", "_ZL16mi_free_block_mtP9mi_page_sP10mi_block_sbb",
        "_ZN4leanL19lean_del_core_otherEP11lean_objecthS1_"]
data_ranges = [("v2Pool", None, None, "w"), ("v2PoolNext", None, None, "w"),
               ("miPageMap", ("sym", "_mi_page_map"), ("size", "_mi_page_map"), "w"),
               ("lseAtomics", ("sym", "__aarch64_have_lse_atomics"),
                ("size", "__aarch64_have_lse_atomics"), "w"),
               ("gotDataSlotWord", ("gotrel", "lp_secp256k1_Secp256k1_Words_scalarModulus"),
                ("const", 8), "r"),
               ("scalarModulusValue",
                ("sym", "lp_secp256k1_Secp256k1_Words_scalarModulus___closed__0_value"),
                ("size", "lp_secp256k1_Secp256k1_Words_scalarModulus___closed__0_value"), "r")]
data_write_def = "isCanonicalWriteRanges"
data_read_def = "isCanonicalReadRanges"
# MED-2 regression: filterAllow = the proved decision table's allow set (l6-c1, on master)
filter_act = "CertiFFI.Programs.Signer.Runtime.SignerV1Filter.v2Act"
filter_act_module = "CertiFFI.Programs.Signer.Function.Runtime.Defs.SignerV2Filter"
filter_proofs_ns = "CertiFFI.Programs.Signer.Runtime.FilterFacts"
filter_proofs_path = "CertiFFI/Programs/Signer/Function/Runtime/Proofs/FilterFacts.lean"
