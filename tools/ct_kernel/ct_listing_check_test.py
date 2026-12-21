#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Self-test & negative plant suite for ct_listing_check.py (D2903/D2904)."""
import json
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
CHECKER = HERE / "ct_listing_check.py"
DIT_TABLE = HERE / "dit-narrow-signed-d2892.tsv"


def run_plant(name: str, funcs: list, expect_pass: bool = False):
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as tf:
        json.dump({"functions": funcs}, tf)
        tpath = tf.name
    try:
        r = subprocess.run(
            [sys.executable, str(CHECKER), "--listings", tpath, "--dit-table", str(DIT_TABLE), "--allow-subset"],
            capture_output=True, text=True,
        )
    finally:
        Path(tpath).unlink(missing_ok=True)
    ok = (r.returncode == 0) == expect_pass
    status = "OK" if ok else "MISMATCH"
    print(f"PLANT {name:28s}: rc={r.returncode} (expect {0 if expect_pass else 1}) -> {status}")
    if not ok:
        print(r.stdout, r.stderr, file=sys.stderr)
        sys.exit(1)


def main():
    clean_fn = {
        "unit": "t.o", "name": "ct_fe_add", "start_addr": 0,
        "words": [
            {"addr": 0, "word": 0x8B010000, "hex": "0x8b010000", "disasm": "add x0, x0, x1", "relocs": []},
            {"addr": 4, "word": 0xD65F03C0, "hex": "0xd65f03c0", "disasm": "ret", "relocs": []},
        ],
    }
    run_plant("clean-straight-line", [clean_fn], expect_pass=True)
    run_plant("cond-branch-in-straightline", [{**clean_fn, "words": [
        {"addr": 0, "word": 0xB4000040, "hex": "0xb4000040", "disasm": "cbz x0, 8", "relocs": []},
        {"addr": 4, "word": 0xD65F03C0, "hex": "0xd65f03c0", "disasm": "ret", "relocs": []},
    ]}])
    run_plant("cond-branch-in-public-loop", [{"unit": "t.o", "name": "ct_fe_sqr_n", "start_addr": 0, "words": [
        {"addr": 0, "word": 0xB4000020, "hex": "0xb4000020", "disasm": "cbz x0, 4", "relocs": []},
        {"addr": 4, "word": 0xD65F03C0, "hex": "0xd65f03c0", "disasm": "ret", "relocs": []},
    ]}], expect_pass=True)
    run_plant("non-dit-udiv", [{**clean_fn, "words": [
        {"addr": 0, "word": 0x9AC10800, "hex": "0x9ac10800", "disasm": "udiv x0, x0, x1", "relocs": []},
        {"addr": 4, "word": 0xD65F03C0, "hex": "0xd65f03c0", "disasm": "ret", "relocs": []},
    ]}])
    run_plant("movz-then-movk-const", [{**clean_fn, "words": [
        {"addr": 0, "word": 0xD2800028, "hex": "0xd2800028", "disasm": "mov x8, #1", "relocs": []},
        {"addr": 4, "word": 0xF2A00048, "hex": "0xf2a00048", "disasm": "movk x8, #2, lsl #16", "relocs": []},
        {"addr": 8, "word": 0xD65F03C0, "hex": "0xd65f03c0", "disasm": "ret", "relocs": []},
    ]}], expect_pass=True)
    run_plant("movk-on-secret-reg", [{**clean_fn, "words": [
        {"addr": 0, "word": 0xF2A00040, "hex": "0xf2a00040", "disasm": "movk x0, #2, lsl #16", "relocs": []},
        {"addr": 4, "word": 0xD65F03C0, "hex": "0xd65f03c0", "disasm": "ret", "relocs": []},
    ]}])
    run_plant("movz-in-envelope", [{"unit": "t.o", "name": "ct_ecdsa_sign_envelope", "start_addr": 0, "words": [
        {"addr": 0, "word": 0xD2800022, "hex": "0xd2800022", "disasm": "mov x2, #1", "relocs": []},
        {"addr": 4, "word": 0xD65F03C0, "hex": "0xd65f03c0", "disasm": "ret", "relocs": []},
    ]}])
    run_plant("undef-in-dit-mask-shift11", [{**clean_fn, "words": [
        {"addr": 0, "word": 0x8BC10000, "hex": "0x8bc10000", "disasm": "undef_add_shift11", "relocs": []},
        {"addr": 4, "word": 0xD65F03C0, "hex": "0xd65f03c0", "disasm": "ret", "relocs": []},
    ]}])
    run_plant("undef-in-dit-mask-sf0-imm6", [{**clean_fn, "words": [
        {"addr": 0, "word": 0x2A018000, "hex": "0x2a018000", "disasm": "undef_orr32_imm6", "relocs": []},
        {"addr": 4, "word": 0xD65F03C0, "hex": "0xd65f03c0", "disasm": "ret", "relocs": []},
    ]}])
    run_plant("external-bl-memcpy", [{**clean_fn, "words": [
        {"addr": 0, "word": 0x94000000, "hex": "0x94000000", "disasm": "bl memcpy",
         "relocs": [{"addr": 0, "type": "R_AARCH64_CALL26", "target": "memcpy"}]},
        {"addr": 4, "word": 0xD65F03C0, "hex": "0xd65f03c0", "disasm": "ret", "relocs": []},
    ]}])
    run_plant("indirect-branch-blr", [{**clean_fn, "words": [
        {"addr": 0, "word": 0xD63F0000, "hex": "0xd63f0000", "disasm": "blr x0", "relocs": []},
        {"addr": 4, "word": 0xD65F03C0, "hex": "0xd65f03c0", "disasm": "ret", "relocs": []},
    ]}])
    run_plant("envelope-msr-outside-env", [{**clean_fn, "words": [
        {"addr": 0, "word": 0xD503415F, "hex": "0xd503415f", "disasm": "msr dit, #1", "relocs": []},
        {"addr": 4, "word": 0xD65F03C0, "hex": "0xd65f03c0", "disasm": "ret", "relocs": []},
    ]}])
    run_plant("stack-overflow-8192B", [{"unit": "t.o", "name": "ct_ecdsa_sign_inner", "start_addr": 0, "words": [
        {"addr": 0, "word": 0xD14007FF, "hex": "0xd14007ff", "disasm": "sub sp, sp, #4096", "relocs": []},
        {"addr": 4, "word": 0xD14007FF, "hex": "0xd14007ff", "disasm": "sub sp, sp, #4096", "relocs": []},
        {"addr": 8, "word": 0xD65F03C0, "hex": "0xd65f03c0", "disasm": "ret", "relocs": []},
    ]}])
    # Adversarial plants from review-ct2-099d R1 (HIGH 1, HIGH 2a/b/c, MED 3a/b)
    run_plant("cond-branch-external-reloc", [{"unit": "t.o", "name": "ct_fe_sqr_n", "start_addr": 0, "words": [
        {"addr": 0, "word": 0xB4000000, "hex": "0xb4000000", "disasm": "cbz x0, memcpy",
         "relocs": [{"addr": 0, "type": "R_AARCH64_CONDBR19", "target": "memcpy"}]},
        {"addr": 4, "word": 0xD65F03C0, "hex": "0xd65f03c0", "disasm": "ret", "relocs": []},
    ]}])
    run_plant("dynamic-sp-add-ext", [{**clean_fn, "words": [
        {"addr": 0, "word": 0x8B2063FF, "hex": "0x8b2063ff", "disasm": "add sp, sp, x0", "relocs": []},
        {"addr": 4, "word": 0xD65F03C0, "hex": "0xd65f03c0", "disasm": "ret", "relocs": []},
    ]}])
    run_plant("looped-sub-sp", [{"unit": "t.o", "name": "ct_fe_sqr_n", "start_addr": 0, "words": [
        {"addr": 0, "word": 0xD10103FF, "hex": "0xd10103ff", "disasm": "sub sp, sp, #64", "relocs": []},
        {"addr": 4, "word": 0x54FFFFE1, "hex": "0x54ffffe1", "disasm": "b.ne 0", "relocs": []},
        {"addr": 8, "word": 0xD65F03C0, "hex": "0xd65f03c0", "disasm": "ret", "relocs": []},
    ]}])
    run_plant("post-index-sp-dec-5120B", [{"unit": "t.o", "name": "ct_ecdsa_sign_inner", "start_addr": 0, "words": [
        {"addr": 0, "word": 0xD14007FF, "hex": "0xd14007ff", "disasm": "sub sp, sp, #4096", "relocs": []},
        {"addr": 4, "word": 0xA8A007E0, "hex": "0xa8a007e0", "disasm": "stp x0, x1, [sp], #-512", "relocs": []},
        {"addr": 8, "word": 0xD65F03C0, "hex": "0xd65f03c0", "disasm": "ret", "relocs": []},
    ]}])
    run_plant("ldp-rt-eq-rt2-undef", [{**clean_fn, "words": [
        {"addr": 0, "word": 0xA9400020, "hex": "0xa9400020", "disasm": "ldp x0, x0, [x1]", "relocs": []},
        {"addr": 4, "word": 0xD65F03C0, "hex": "0xd65f03c0", "disasm": "ret", "relocs": []},
    ]}])
    run_plant("stp-pre-rt-eq-rn-undef", [{**clean_fn, "words": [
        {"addr": 0, "word": 0xA9BF0421, "hex": "0xa9bf0421", "disasm": "stp x1, x1, [x1, #-16]!", "relocs": []},
        {"addr": 4, "word": 0xD65F03C0, "hex": "0xd65f03c0", "disasm": "ret", "relocs": []},
    ]}])
    # Adversarial plants from review-ct2-099d R1 Round 2 (HIGH 1 & HIGH 2)
    run_plant("ldp-rt2-secret-then-movk", [{**clean_fn, "words": [
        {"addr": 0, "word": 0xD2800028, "hex": "0xd2800028", "disasm": "mov x8, #1", "relocs": []},
        {"addr": 4, "word": 0xA9402009, "hex": "0xa9402009", "disasm": "ldp x9, x8, [x0]", "relocs": []},
        {"addr": 8, "word": 0xF2A00048, "hex": "0xf2a00048", "disasm": "movk x8, #2, lsl #16", "relocs": []},
        {"addr": 12, "word": 0xD65F03C0, "hex": "0xd65f03c0", "disasm": "ret", "relocs": []},
    ]}])
    run_plant("and-imm-dynamic-sp-write", [{**clean_fn, "words": [
        {"addr": 0, "word": 0x9244EC1F, "hex": "0x9244ec1f", "disasm": "and sp, x0, #-16", "relocs": []},
        {"addr": 4, "word": 0xD65F03C0, "hex": "0xd65f03c0", "disasm": "ret", "relocs": []},
    ]}])
    run_plant("orr-imm-dynamic-sp-write", [{**clean_fn, "words": [
        {"addr": 0, "word": 0xB240001F, "hex": "0xb240001f", "disasm": "orr sp, x0, #1", "relocs": []},
        {"addr": 4, "word": 0xD65F03C0, "hex": "0xd65f03c0", "disasm": "ret", "relocs": []},
    ]}])
    # Adversarial plants from review-r2b-4c68 R2 (HIGH 1..6)
    run_plant("mov-sp-x29-bypass", [{**clean_fn, "words": [
        {"addr": 0, "word": 0xD14007FD, "hex": "0xd14007fd", "disasm": "sub x29, sp, #4096", "relocs": []},
        {"addr": 4, "word": 0xD14007BD, "hex": "0xd14007bd", "disasm": "sub x29, x29, #4096", "relocs": []},
        {"addr": 8, "word": 0x910003BF, "hex": "0x910003bf", "disasm": "mov sp, x29", "relocs": []},
        {"addr": 12, "word": 0xF90003E0, "hex": "0xf90003e0", "disasm": "str x0, [sp]", "relocs": []},
        {"addr": 16, "word": 0xD65F03C0, "hex": "0xd65f03c0", "disasm": "ret", "relocs": []},
    ]}])
    run_plant("duplicate-fn-name-clobber", [
        {"unit": "a.o", "name": "ct_ecdsa_sign_inner", "start_addr": 0, "words": [
            {"addr": 0, "word": 0xD14007FF, "hex": "0xd14007ff", "disasm": "sub sp, sp, #4096", "relocs": []},
            {"addr": 4, "word": 0xD14007FF, "hex": "0xd14007ff", "disasm": "sub sp, sp, #4096", "relocs": []},
            {"addr": 8, "word": 0xD65F03C0, "hex": "0xd65f03c0", "disasm": "ret", "relocs": []},
        ]},
        {"unit": "b.o", "name": "ct_ecdsa_sign_inner", "start_addr": 0, "words": [
            {"addr": 0, "word": 0xD65F03C0, "hex": "0xd65f03c0", "disasm": "ret", "relocs": []},
        ]},
    ])
    run_plant("unrelocated-adrp", [{**clean_fn, "words": [
        {"addr": 0, "word": 0x90001248, "hex": "0x90001248", "disasm": "adrp x8, #0x248000", "relocs": []},
        {"addr": 4, "word": 0xD65F03C0, "hex": "0xd65f03c0", "disasm": "ret", "relocs": []},
    ]}])
    run_plant("got-adrp-reloc", [{**clean_fn, "words": [
        {"addr": 0, "word": 0x90000008, "hex": "0x90000008", "disasm": "adrp x8, 0",
         "relocs": [{"addr": 0, "type": "R_AARCH64_ADR_GOT_PAGE", "target": "CT_G_TABLE"}]},
        {"addr": 4, "word": 0xD65F03C0, "hex": "0xd65f03c0", "disasm": "ret", "relocs": []},
    ]}])
    run_plant("got-dit-ldr-reloc", [{**clean_fn, "words": [
        {"addr": 0, "word": 0xF9400108, "hex": "0xf9400108", "disasm": "ldr x8, [x8]",
         "relocs": [{"addr": 0, "type": "R_AARCH64_LD64_GOT_LO12_NC", "target": "memcpy"}]},
        {"addr": 4, "word": 0xD65F03C0, "hex": "0xd65f03c0", "disasm": "ret", "relocs": []},
    ]}])
    run_plant("unreachable-fn-cycle-and-stack", [
        {"unit": "t.o", "name": "ct_ecdsa_sign_inner", "start_addr": 0, "words": [
            {"addr": 0, "word": 0xD65F03C0, "hex": "0xd65f03c0", "disasm": "ret", "relocs": []},
        ]},
        {"unit": "t.o", "name": "ct_sc_is_canonical", "start_addr": 0, "words": [
            {"addr": 0, "word": 0xD14007FF, "hex": "0xd14007ff", "disasm": "sub sp, sp, #4096", "relocs": []},
            {"addr": 4, "word": 0xD14007FF, "hex": "0xd14007ff", "disasm": "sub sp, sp, #4096", "relocs": []},
            {"addr": 8, "word": 0x94000000, "hex": "0x94000000", "disasm": "bl ct_sc_is_canonical",
             "relocs": [{"addr": 8, "type": "R_AARCH64_CALL26", "target": "ct_sc_is_canonical"}]},
            {"addr": 12, "word": 0xD65F03C0, "hex": "0xd65f03c0", "disasm": "ret", "relocs": []},
        ]},
    ])
    # Full-mode (no --allow-subset) plant: missing archive_sha256 must fail closed (HIGH-3)
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as tf, \
         tempfile.NamedTemporaryFile("wb", suffix=".a", delete=False) as af:
        json.dump({"functions": [clean_fn]}, tf)
        tpath, apath = tf.name, af.name
    try:
        r = subprocess.run(
            [sys.executable, str(CHECKER), "--listings", tpath, "--dit-table", str(DIT_TABLE), "--archive", apath],
            capture_output=True, text=True,
        )
        assert r.returncode == 1 and "archive_sha256" in r.stdout, f"missing-archive-sha256 failed: {r.stdout}"
        print(f"PLANT {'missing-archive-sha256':28s}: rc={r.returncode} (expect 1) -> OK")
    finally:
        Path(tpath).unlink(missing_ok=True)
        Path(apath).unlink(missing_ok=True)
    print("ALL 29 PLANTS PASS!")


if __name__ == "__main__":
    main()
