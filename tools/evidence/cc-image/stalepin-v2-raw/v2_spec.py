# programfacts.py spec: v2 image be61c458 (stale-pin regen) (lessThanBit, isCanonical cards)
import os
elf = os.path.expanduser("~/fleet/rw/rta-trustv/d2139-v2-nomap-2026-12-17/signer-v2.elf")
sha256 = "be61c4580d777d085091d69c9111ad23bcd1c6c7fbf33a6482fc6758d1e6b81c"
ns = "CertiFFI.Programs.Signer.Runtime.SignerFacts"
defs_module = "CertiFFI.Programs.Signer.Function.Runtime.Defs.SignerFacts"
proofs_module = "CertiFFI.Programs.Signer.Function.Runtime.Proofs.SignerFacts"
defs_path = "CertiFFI/Programs/Signer/Function/Runtime/Defs/SignerFacts.lean"
proofs_path = "CertiFFI/Programs/Signer/Function/Runtime/Proofs/SignerFacts.lean"
seal_symbol = "v1_seal"
marker_call = "secp256k1_ecdsa_sign"  # D-SEALMARK: saved LR lb + 0x12e91c
seal_window = 16                      # BL v1_seal at 0x12e8fc, 7 words before
seal_off = 0x12e860
cards = [
    ("lessThanBit", "lp_secp256k1_Secp256k1_Words_lessThanBit",
     "CertiFFI.Generic.Card.LessThanBit.codeBytes"),
    ("isCanonical", "lp_secp256k1_Secp256k1_Scalar_isCanonical",
     "CertiFFI.Programs.Signer.Runtime.isCanonicalCode.flatMap fun w =>\n"
     "      CertiFFI.Generic.Card.LessThanBit.wordBytes (BitVec.ofNat 32 w)"),
]
proofs_imports = ["CertiFFI.Generic.Card.LessThanBit.View",
                  "CertiFFI.Programs.Signer.Function.Runtime.Defs.PremiseM2"]
