# programfacts.py spec: the signer image 07fea54d (lessThanBit, isCanonical cards)
import os
elf = os.path.expanduser("~/fleet/sprint/rta-libuv/signer-1657-p2.elf")
sha256 = "07fea54d0a1d74009ad284990221ff3095157781a0a836fbd4c360f24d9bbadf"
ns = "CertiFFI.Programs.Signer.Runtime.SignerFacts"
defs_module = "CertiFFI.Programs.Signer.Function.Runtime.Defs.SignerFacts"
proofs_module = "CertiFFI.Programs.Signer.Function.Runtime.Proofs.SignerFacts"
defs_path = "CertiFFI/Programs/Signer/Function/Runtime/Defs/SignerFacts.lean"
proofs_path = "CertiFFI/Programs/Signer/Function/Runtime/Proofs/SignerFacts.lean"
seal_symbol = "v1_seal"
marker_call = "secp256k1_ecdsa_sign"  # D-SEALMARK: saved LR lb + 0x12e91c
seal_window = 16                      # BL v1_seal at 0x12e8fc, 7 words before
seal_off = 0x12e91c
cards = [
    ("lessThanBit", "lp_secp256k1_Secp256k1_Words_lessThanBit",
     "CertiFFI.Generic.Card.LessThanBit.codeBytes"),
    ("isCanonical", "lp_secp256k1_Secp256k1_Scalar_isCanonical",
     "CertiFFI.Programs.Signer.Runtime.isCanonicalCode.flatMap fun w =>\n"
     "      CertiFFI.Generic.Card.LessThanBit.wordBytes (BitVec.ofNat 32 w)"),
]
proofs_imports = ["CertiFFI.Generic.Card.LessThanBit.View",
                  "CertiFFI.Programs.Signer.Function.Runtime.Defs.PremiseM2"]
# D2177: named image constants -> CertiFFI/Programs/Signer/Facts.lean + tools/facts/signer.tsv
facts_ns = "CertiFFI.Programs.Signer.Facts"
facts_module = "CertiFFI.Programs.Signer.Interface.Facts"  # C-thin: an Interface module
facts_path = "CertiFFI/Programs/Signer/Interface/Facts.lean"
facts_tsv = "tools/facts/signer.tsv"
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "signer_named.py")).read())
words_bytes = "CertiFFI.Generic.Card.LessThanBit.wordBytes"
filter_symbol = "v1_filter"  # D2177 R4a: seccomp filter facts from its bytes
# MED-2 regression: filterAllow = the proved decision table's allow set (l6-c1, on master)
filter_act = "CertiFFI.Programs.Signer.Runtime.SignerV1Filter.v1Act"
filter_act_module = "CertiFFI.Programs.Signer.Function.Runtime.Defs.SignerV1Filter"
filter_proofs_ns = "CertiFFI.Programs.Signer.Runtime.FilterFacts"
filter_proofs_path = "CertiFFI/Programs/Signer/Function/Runtime/Proofs/FilterFacts.lean"
