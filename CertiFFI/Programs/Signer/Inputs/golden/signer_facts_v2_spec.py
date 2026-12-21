# programfacts.py spec v3: the batched signer re-image 1d24712c (D2899 bump arena + CT kernel, D2975)
import os
sha256 = "1d24712c70cdc70c42b6a682488209ffda03b8ee35fc09061a48cbb46f9743d0"
ns = "CertiFFI.Programs.Signer.Runtime.SignerFacts"
defs_module = "CertiFFI.Programs.Signer.Function.Runtime.Defs.SignerFacts"
proofs_module = "CertiFFI.Programs.Signer.Function.Runtime.Proofs.SignerFacts"
defs_path = "CertiFFI/Programs/Signer/Function/Runtime/Defs/SignerFacts.lean"
proofs_path = "CertiFFI/Programs/Signer/Function/Runtime/Proofs/SignerFacts.lean"
seal_symbol = "v1_seal"
marker_call = "ct_ecdsa_sign_envelope"  # D-SEALMARK: located (D2177), no literal
seal_window = 16  # max words from BL v1_seal to the card call (7 words in signer-v3)
cards = [
    ("lessThanBit", "lp_secp256k1_Secp256k1_Words_lessThanBit",
     "CertiFFI.Programs.Signer.Function.Card.LessThanBit.codeBytes"),
]
proofs_imports = ["CertiFFI.Programs.Signer.Function.Card.LessThanBit.View"]
# D2899 static bump-arena allocator (.bss, 4 MiB, locked by mlockall before the seal)
zero_ranges = [
    ("signerArena", "signer_arena"),
    ("signerArenaBump", "signer_arena_bump"),
    ("signerArenaMark", "signer_arena_mark"),
]
# D2177: named image constants -> CertiFFI/Programs/Signer/Interface/Facts.lean + Inputs/facts/signer.tsv
facts_ns = "CertiFFI.Programs.Signer.Facts"
facts_module = "CertiFFI.Programs.Signer.Interface.Facts"  # C-thin: an Interface module
facts_path = "CertiFFI/Programs/Signer/Interface/Facts.lean"
facts_tsv = "CertiFFI/Programs/Signer/Inputs/facts/signer.tsv"
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "signer_named.py")).read())
words_bytes = "CertiFFI.Programs.Signer.Function.Card.LessThanBit.wordBytes"
filter_symbol = "v2_filter"  # D2177 R4a: seccomp filter facts from its bytes
# MED-2 regression: filterAllow = the proved decision table's allow set (l6-c1, on master)
filter_act = "CertiFFI.Programs.Signer.Runtime.SignerV1Filter.v2Act"
filter_act_module = "CertiFFI.Programs.Signer.Function.Runtime.Defs.SignerV2Filter"
filter_proofs_ns = "CertiFFI.Programs.Signer.Runtime.FilterFacts"
filter_proofs_path = "CertiFFI/Programs/Signer/Function/Runtime/Proofs/FilterFacts.lean"
