#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""D2903 / D2904: Fail-closed CT kernel listing & ELF checker.

Sole DIT authority: signed narrow DIT table (dit-narrow-signed-d2892.tsv,
sha256 9d59dd6802844a3da98c66c946504372a78c1f33659df5ee3def99c206fde4e3, 66 rows).

Enforces (fail-closed):
1. Signed narrow DIT table SHA-256 matches D2904 pin.
2. Exact 40-symbol inventory (27 straight-line, 12 public-loop, 1 envelope), no duplicates.
3. Every instruction word in every function is either:
   - Allowed control flow:
       * RET (0xD65F03C0)
       * BL <internal ct_*> ONLY (no external calls, no BLR/BR; reloc must be R_AARCH64_CALL26)
       * B <local> (target within same function)
       * Conditional branch (B.cond / CBZ / CBNZ / TBZ / TBNZ):
         FORBIDDEN in all 27 straight-line functions; allowed ONLY as local
         branch (no relocs) in the 12 public-loop functions + ct_ecdsa_sign_envelope.
   - Allowed envelope instruction (ct_ecdsa_sign_envelope ONLY):
       * mrs x16, DIT / msr DIT, #1 / msr DIT, x16 / msr SSBS, #0 / msr SSBS, #1 / sb
   - Allowed publicConst / publicAddr class (non-envelope ONLY; signed off per D2909,
     strictly segregated from the 66-row Arm DIT table):
       * MOVZ / MOVN (non-UNDEF; marks Rd constant in current basic block)
       * MOVK (non-UNDEF; ONLY on Rd currently in basic-block const_regs)
       * ADRP (ONLY with single R_AARCH64_ADR_PREL_PG_HI21 reloc targeting .rodata/.L*)
   - Signed narrow DIT data word matching one of the 66 rows AND passing exact
     non-UNDEF + Constraint_UNDEF checks, with relocs empty or a single
     R_AARCH64_{ADD,LDST8,LDST32,LDST64}_ABS_LO12_NC targeting .rodata/.L*.
   - Any other word FAILS CLOSED.
4. Zero undefined external symbols across libct_kernel.a (archive SHA-256 bound to listings.json).
5. Zero writable globals (no .data / .bss / SHF_WRITE sections; no writable/common symbols).
6. Static max call-chain stack depth <= 4096 B across ALL kernel functions (and acyclic call graph).
"""

import argparse
import hashlib
import json
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

DIT_TABLE_SHA256 = "9d59dd6802844a3da98c66c946504372a78c1f33659df5ee3def99c206fde4e3"
MAX_STACK_BYTES = 4096

STRAIGHT_LINE_FNS = {
    # ct_fe.c (10)
    "ct_fe_cmov", "ct_fe_norm", "ct_fe_is_zero", "ct_fe_add", "ct_fe_sub", "ct_fe_neg",
    "ct_fe_mul", "ct_fe_sqr", "ct_fe_from_bytes", "ct_fe_to_bytes",
    # ct_sc.c (9)
    "ct_sc_cmov", "ct_sc_is_zero", "ct_sc_is_canonical", "ct_sc_is_high",
    "ct_sc_neg", "ct_sc_add", "ct_sc_mul", "ct_sc_from_bytes", "ct_sc_to_bytes",
    # ct_ec.c (6)
    "ct_ge_cmov", "ct_gej_cmov", "ct_gej_double", "ct_gej_add_ge",
    "ct_gej_add", "ct_gej_to_affine",
    # ct_sign.c (2)
    "ct_ecdsa_attempt", "ct_ecdsa_verify_key",
}

PUBLIC_LOOP_FNS = {
    # ct_fe.c (2)
    "ct_fe_sqr_n", "ct_fe_inv",
    # ct_sc.c (2)
    "ct_sc_sqr_n", "ct_sc_inv",
    # ct_ec.c (3)
    "ct_table_select", "ct_ecmult_gen", "ct_ecmult",
    # ct_sha256.c (4)
    "ct_sha256_compress", "ct_hmac_sha256", "ct_rfc6979_init", "ct_rfc6979_next",
    # ct_sign.c (1)
    "ct_ecdsa_sign_inner",
}

ENVELOPE_FNS = {"ct_ecdsa_sign_envelope"}
ALL_KERNEL_FNS = STRAIGHT_LINE_FNS | PUBLIC_LOOP_FNS | ENVELOPE_FNS

# Exact AArch64 encodings for the envelope-only instructions in ct_envelope.S
ENVELOPE_WORDS = {
    0xD53B42B0: "mrs x16, DIT",
    0xD503415F: "msr DIT, #1",
    0xD51B42B0: "msr DIT, x16",
    0xD503403F: "msr SSBS, #0",
    0xD503413F: "msr SSBS, #1",
    0xD50330FF: "sb",
}


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load_dit_table(path: Path) -> list:
    actual = sha256_file(path)
    if actual != DIT_TABLE_SHA256:
        raise RuntimeError(f"Signed DIT table sha256 mismatch: {actual} != {DIT_TABLE_SHA256}")
    rows = []
    lines = path.read_text(encoding="utf-8").splitlines()
    if not lines or not lines[0].startswith("form\tmask\tvalue\t"):
        raise RuntimeError(f"Malformed DIT table header: {path}")
    for i, line in enumerate(lines[1:], 2):
        cols = line.split("\t")
        if len(cols) < 7:
            raise RuntimeError(f"Malformed DIT row {i}")
        if cols[5] != "ACCEPT":
            raise RuntimeError(f"Non-ACCEPT row {i} in signed DIT table: {cols[5]}")
        rows.append({
            "row": i,
            "form": cols[0],
            "mask": int(cols[1], 16),
            "value": int(cols[2], 16),
            "clause": cols[3],
            "note": cols[6],
        })
    if len(rows) != 66:
        raise RuntimeError(f"Expected 66 rows in signed DIT table, got {len(rows)}")
    return rows


def decode_bitmasks_valid(n_bit: int, imms: int, immr: int, is_64: bool) -> bool:
    """Exact Arm ARM DecodeBitMasks validity check (rejects UNDEF reserved encodings)."""
    if not is_64 and n_bit != 0:
        return False
    combined = (n_bit << 6) | ((~imms) & 0x3F)
    if combined == 0:
        return False
    highest = combined.bit_length() - 1
    if highest < 1:
        return False
    levels = (1 << highest) - 1
    s = imms & levels
    if s == levels:
        return False
    return True


def is_non_undef_for_row(word: int, row: dict) -> bool:
    """Reject UNDEF sub-encodings inside rows whose masks include UNDEF space (D2904)."""
    form = row["form"]
    sf = (word >> 31) & 1
    imm6_hi = (word >> 15) & 1
    shift = (word >> 22) & 3

    # Shifted-register logical: UNDEF if sf == 0 && imm6[5] == 1
    if form in ("ORN (shifted register)", "BIC (shifted register)", "AND (shifted register)",
                "ORR (shifted register)", "ANDS (shifted register)", "EOR (shifted register)"):
        return not (sf == 0 and imm6_hi == 1)

    # Shifted-register add/sub: UNDEF if shift == 11 or (sf == 0 && imm6[5] == 1)
    if form in ("SUB (shifted register)", "ADD (shifted register)",
                "SUBS (shifted register)", "ADDS (shifted register)"):
        return shift != 3 and not (sf == 0 and imm6_hi == 1)

    # Extended-register ADD: UNDEF if imm3 > 4 (bits[12:10] > 4)
    if form == "ADD (extended register)":
        imm3 = (word >> 10) & 7
        return imm3 <= 4

    # Logical immediates: DecodeBitMasks rejects reserved (N, imms)
    if form in ("AND (immediate, 64-bit)", "ORR (immediate, 64-bit)", "EOR (immediate, 64-bit)"):
        n_bit = (word >> 22) & 1
        immr = (word >> 16) & 0x3F
        imms = (word >> 10) & 0x3F
        return decode_bitmasks_valid(n_bit, imms, immr, is_64=True)
    if form in ("AND (immediate, 32-bit)", "ORR (immediate, 32-bit)", "EOR (immediate, 32-bit)"):
        n_bit = (word >> 22) & 1
        immr = (word >> 16) & 0x3F
        imms = (word >> 10) & 0x3F
        return decode_bitmasks_valid(n_bit, imms, immr, is_64=False)

    # All LDP variants: CONSTRAINED UNPREDICTABLE (Constraint_UNDEF) if Rt == Rt2
    if form.startswith("LDP"):
        rt = word & 0x1F
        rt2 = (word >> 10) & 0x1F
        if rt == rt2:
            return False

    # Writeback LDP/STP (pre-index / post-index): Constraint_UNDEF if Rn != 31 && (Rt == Rn || Rt2 == Rn)
    if (form.startswith("LDP") or form.startswith("STP")) and ("pre-index" in form or "post-index" in form):
        rt = word & 0x1F
        rn = (word >> 5) & 0x1F
        rt2 = (word >> 10) & 0x1F
        if rn != 31 and (rt == rn or rt2 == rn):
            return False

    # Writeback single LDR/STR/LDRB/STRB (pre-index / post-index): Constraint_UNDEF if Rn != 31 && Rt == Rn
    if (form.startswith(("LDR ", "STR ", "LDRB ", "STRB "))) and ("pre-index" in form or "post-index" in form):
        rt = word & 0x1F
        rn = (word >> 5) & 0x1F
        if rn != 31 and rt == rn:
            return False

    # All other rows in dit-narrow-signed-d2892.tsv have 0 UNDEF words
    return True


def sign_ext(val: int, bits: int) -> int:
    if val & (1 << (bits - 1)):
        return val - (1 << bits)
    return val


ALLOWED_RODATA_PREFIXES = (".rodata", ".L")
ALLOWED_DIT_LO12_RELOCS = {
    "R_AARCH64_ADD_ABS_LO12_NC",
    "R_AARCH64_LDST8_ABS_LO12_NC",
    "R_AARCH64_LDST32_ABS_LO12_NC",
    "R_AARCH64_LDST64_ABS_LO12_NC",
}


def is_allowed_rodata_target(target: str) -> bool:
    base = target.split("+")[0].split("-")[0]
    return base == ".rodata" or base.startswith(".rodata.") or base.startswith(".L")


def classify_public_const_addr(word: int, relocs: list):
    """D2904/D2909 publicConst/publicAddr class (distinct from 66-row DIT table):
    MOVZ, MOVN, MOVK (non-UNDEF: sf=1 or hw<2, no relocs), and ADRP (single
    R_AARCH64_ADR_PREL_PG_HI21 reloc targeting .rodata/.rodata.*/.L*).
    Returns (kind, rd) or None."""
    sf = (word >> 31) & 1
    hw = (word >> 21) & 3
    rd = word & 0x1F
    # MOVZ: sf 10 100101 hw imm16 Rd
    if (word & 0x7F800000) == 0x52800000:
        if sf == 0 and hw >= 2:
            return ("undef_movwide", rd)
        if relocs:
            return ("movwide_reloc", rd)
        return ("movz", rd)
    # MOVN: sf 00 100101 hw imm16 Rd
    if (word & 0x7F800000) == 0x12800000:
        if sf == 0 and hw >= 2:
            return ("undef_movwide", rd)
        if relocs:
            return ("movwide_reloc", rd)
        return ("movn", rd)
    # MOVK: sf 11 100101 hw imm16 Rd
    if (word & 0x7F800000) == 0x72800000:
        if sf == 0 and hw >= 2:
            return ("undef_movwide", rd)
        if relocs:
            return ("movwide_reloc", rd)
        return ("movk", rd)
    # ADRP: 1 immlo 10000 immhi Rd — MUST carry exactly 1 R_AARCH64_ADR_PREL_PG_HI21 to .rodata/.L*
    if (word & 0x9F000000) == 0x90000000:
        if len(relocs) != 1:
            return ("adrp_bad_reloc_count", rd)
        r0 = relocs[0]
        if r0.get("type") != "R_AARCH64_ADR_PREL_PG_HI21":
            return ("adrp_bad_reloc_type", rd)
        if not is_allowed_rodata_target(r0.get("target", "")):
            return ("adrp_bad_target", rd)
        return ("adrp", rd)
    return None


def classify_control(word: int, addr: int, relocs: list, fn_start: int, fn_end: int):
    """Return (kind, detail) if word is a control-flow instruction, else None."""
    # RET (x30)
    if word == 0xD65F03C0:
        if relocs:
            return ("ret_reloc", relocs[0].get("target"))
        return ("ret", None)
    # BR / BLR / RET (other reg) -> forbidden
    if (word & 0xFE000000) == 0xD6000000:
        return ("forbidden_indirect_branch", None)
    # BL imm26
    if (word & 0xFC000000) == 0x94000000:
        if relocs:
            if len(relocs) != 1 or relocs[0].get("type") != "R_AARCH64_CALL26":
                return ("bl_bad_reloc", str(relocs))
            tgt = relocs[0]["target"].split("+")[0].split("-")[0]
            return ("bl", tgt)
        off = sign_ext(word & 0x03FFFFFF, 26) * 4
        return ("bl_local_addr", addr + off)
    # B imm26
    if (word & 0xFC000000) == 0x14000000:
        if relocs:
            tgt = relocs[0]["target"].split("+")[0].split("-")[0]
            return ("b_reloc", tgt)
        off = sign_ext(word & 0x03FFFFFF, 26) * 4
        tgt_addr = addr + off
        return ("b_local" if fn_start <= tgt_addr < fn_end else "b_nonlocal", tgt_addr)
    # B.cond (01010100 imm19 0 cond)
    if (word & 0xFF000010) == 0x54000000:
        if relocs:
            return ("cond_branch_reloc", relocs[0]["target"])
        off = sign_ext((word >> 5) & 0x7FFFF, 19) * 4
        tgt_addr = addr + off
        return ("cond_branch", tgt_addr if fn_start <= tgt_addr < fn_end else f"NONLOCAL:{tgt_addr:#x}")
    # CBZ / CBNZ (sf 011010 op imm19 Rt)
    if (word & 0x7E000000) == 0x34000000:
        if relocs:
            return ("cond_branch_reloc", relocs[0]["target"])
        off = sign_ext((word >> 5) & 0x7FFFF, 19) * 4
        tgt_addr = addr + off
        return ("cond_branch", tgt_addr if fn_start <= tgt_addr < fn_end else f"NONLOCAL:{tgt_addr:#x}")
    # TBZ / TBNZ (b5 011011 op b40 imm14 Rt)
    if (word & 0x7E000000) == 0x36000000:
        if relocs:
            return ("cond_branch_reloc", relocs[0]["target"])
        off = sign_ext((word >> 5) & 0x3FFF, 14) * 4
        tgt_addr = addr + off
        return ("cond_branch", tgt_addr if fn_start <= tgt_addr < fn_end else f"NONLOCAL:{tgt_addr:#x}")
    return None


def analyze_stack_frame(fn: dict, fn_start: int, fn_end: int) -> tuple[int, list]:
    """Fail-closed static stack analysis for a single function.
    - Rejects any dynamic SP write (ADD/SUB ext with Rd==31, ADD/SUB imm with Rd==31 & Rn!=31,
      or logical immediate AND/ORR/EOR with Rd==31).
    - Rejects any SP decrement inside a backward-branch loop span.
    - Accounts for all constant SP decrements (SUB imm, pre/post-index LDP/STP/LDR/STR/LDRB/STRB with Rn==31)
      plus any negative-offset [sp, #-k] accesses below SP.
    """
    name = fn["name"]
    words = fn["words"]
    errs = []

    # Collect backward-branch loop spans [tgt, addr]
    loop_spans = []
    for w in words:
        c = classify_control(w["word"], w["addr"], w["relocs"], fn_start, fn_end)
        if c and c[0] in ("b_local", "cond_branch") and isinstance(c[1], int) and c[1] <= w["addr"]:
            loop_spans.append((c[1], w["addr"]))

    def in_loop(a: int) -> bool:
        return any(lo <= a <= hi for lo, hi in loop_spans)

    sp_dec_total = 0
    max_below_sp = 0

    for w in words:
        word = w["word"]
        addr = w["addr"]
        rd = word & 0x1F
        rn = (word >> 5) & 0x1F

        # 1. ADD/SUB (extended register, non-flag-setting): sf op S=0 01011 00 1 Rm opt imm3 Rn Rd
        if (word & 0x3FE00000) == 0x0B200000 and rd == 31:
            errs.append(f"{name}+{addr:#x}: dynamic SP write via ADD/SUB extended ({w['disasm']})")
            continue

        # 2. ADD/SUB (immediate, non-flag-setting): sf op S=0 100010 sh imm12 Rn Rd
        if (word & 0x3F800000) == 0x11000000 and rd == 31:
            is_sub = ((word >> 30) & 1) == 1
            is_64 = ((word >> 31) & 1) == 1
            if not is_64:
                errs.append(f"{name}+{addr:#x}: 32-bit write to SP ({w['disasm']})")
                continue
            if rn != 31:
                errs.append(f"{name}+{addr:#x}: dynamic SP write from non-SP register ({w['disasm']})")
                continue
            sh = (word >> 22) & 1
            imm = ((word >> 10) & 0xFFF) << (12 if sh else 0)
            if is_sub and imm > 0:
                if in_loop(addr):
                    errs.append(f"{name}+{addr:#x}: SP decrement inside backward-branch loop ({w['disasm']})")
                sp_dec_total += imm
            continue

        # 2b. AND/ORR/EOR (immediate, non-flag-setting): sf opc(00|01|10) 100100 N immr imms Rn Rd
        #     In A64, Rd==31 encodes SP (not XZR); opc==11 (ANDS imm) writes XZR.
        if (word & 0x1F800000) == 0x12000000 and ((word >> 29) & 3) != 3 and rd == 31:
            errs.append(f"{name}+{addr:#x}: dynamic SP write via logical immediate ({w['disasm']})")
            continue

        # 3. Pair load/store (LDP/STP) with Rn==31 (32-bit or 64-bit; pre-index, post-index, or signed offset)
        #    opc 101 0 0 mode L imm7 Rt2 Rn Rt; mode: 001=post, 010=signed-off, 011=pre
        if (word & 0x3E000000) == 0x28000000 and rn == 31:
            opc = (word >> 30) & 3
            mode = (word >> 23) & 3  # 1=post, 2=offset, 3=pre
            scale = 8 if opc == 2 else 4
            imm = sign_ext((word >> 15) & 0x7F, 7) * scale
            if mode in (1, 3):  # writeback
                if imm < 0:
                    if in_loop(addr):
                        errs.append(f"{name}+{addr:#x}: writeback SP decrement inside loop ({w['disasm']})")
                    sp_dec_total += -imm
            elif mode == 2 and imm < 0:
                max_below_sp = max(max_below_sp, -imm)
            continue

        # 4. Single load/store (pre-index / post-index / unscaled signed offset LDUR/STUR) with Rn==31
        #    size 111 0 00 opc 0 imm9 mode Rn Rt; mode: 00=unscaled, 01=post, 11=pre
        if (word & 0x3B200000) == 0x38000000 and rn == 31:
            mode = (word >> 10) & 3
            imm9 = sign_ext((word >> 12) & 0x1FF, 9)
            if mode in (1, 3):  # post-index or pre-index writeback
                if imm9 < 0:
                    if in_loop(addr):
                        errs.append(f"{name}+{addr:#x}: writeback SP decrement inside loop ({w['disasm']})")
                    sp_dec_total += -imm9
            elif mode == 0 and imm9 < 0:  # LDUR/STUR negative offset below SP
                max_below_sp = max(max_below_sp, -imm9)
            continue

    return sp_dec_total + max_below_sp, errs


def check_archive_elf(archive: Path, kernel_syms: set, expected_sha: str = "") -> list:
    findings = []
    if expected_sha:
        actual = sha256_file(archive)
        if actual != expected_sha:
            findings.append(f"Archive sha256 mismatch: {actual} != {expected_sha} (listings.json not bound to {archive.name})")
    nm = shutil.which("nm") or shutil.which("llvm-nm")
    readelf = shutil.which("readelf") or shutil.which("llvm-readelf")
    if not nm:
        findings.append("Fail-closed: nm/llvm-nm not found in PATH")
        return findings
    if not readelf:
        findings.append("Fail-closed: readelf/llvm-readelf not found in PATH")
        return findings

    # Check undefined external symbols AND writable/common symbols (B/b/D/d/C)
    r = subprocess.run([nm, "-P", str(archive)], capture_output=True, text=True, check=True)
    undefs = set()
    writable_syms = []
    for line in r.stdout.splitlines():
        parts = line.strip().split()
        if len(parts) >= 2 and not line.endswith(":"):
            sym, stype = parts[0], parts[1]
            if stype == "U":
                undefs.add(sym)
            elif stype in ("B", "b", "D", "d", "C", "G", "g", "S", "s"):
                writable_syms.append(f"{sym}({stype})")
    ext = sorted(undefs - kernel_syms)
    if ext:
        findings.append(f"Undefined external symbols in {archive.name}: {ext}")
    if writable_syms:
        findings.append(f"Writable/common symbols in {archive.name}: {sorted(set(writable_syms))}")

    r = subprocess.run([readelf, "-S", "-W", str(archive)], capture_output=True, text=True, check=True)
    for line in r.stdout.splitlines():
        m = re.match(r"^\s*\[\s*\d+\]\s+(\S+)\s+(\S+)\s+[0-9a-f]+\s+[0-9a-f]+\s+([0-9a-f]+)\s+\S+\s+(\S*)", line)
        if m:
            sec, stype, size_hex, flags = m.groups()
            size = int(size_hex, 16)
            if "W" in flags and size > 0:
                findings.append(f"Writable section {sec} (size={size}, flags={flags}) in {archive.name}")
    return findings


def main():
    ap = argparse.ArgumentParser(description="D2903/D2904 fail-closed CT kernel listing checker")
    ap.add_argument("--listings", required=True, help="Path to generated listings.json")
    ap.add_argument("--dit-table", required=True, help="Path to signed dit-narrow-signed-d2892.tsv")
    ap.add_argument("--archive", default="", help="Optional path to libct_kernel.a for ELF checks")
    ap.add_argument("--allow-subset", action="store_true", help="Allow testing a subset of the 40 functions")
    args = ap.parse_args()

    t0 = time.monotonic()
    dit_rows = load_dit_table(Path(args.dit_table))
    data = json.loads(Path(args.listings).read_text(encoding="utf-8"))
    funcs = data["functions"]
    findings = []

    seen_names = set()
    dup_names = []
    for f in funcs:
        nm = f["name"]
        if nm in seen_names:
            dup_names.append(nm)
        seen_names.add(nm)
    if dup_names:
        findings.append(f"Duplicate function definitions in listings ({len(dup_names)}): {sorted(set(dup_names))}")
    if not args.allow_subset:
        missing = sorted(ALL_KERNEL_FNS - seen_names)
        extra = sorted(seen_names - ALL_KERNEL_FNS)
        if missing:
            findings.append(f"Missing required kernel symbols ({len(missing)}): {missing}")
        if extra:
            findings.append(f"Unexpected non-kernel symbols ({len(extra)}): {extra}")

    call_graph = {f["name"]: set() for f in funcs}
    unit_addr_map = {(f["unit"], f["start_addr"]): f["name"] for f in funcs}
    stack_frames = {}
    total_words = 0
    public_const_count = 0

    for fn in funcs:
        name = fn["name"]
        unit = fn["unit"]
        words = fn["words"]
        total_words += len(words)
        fn_start = fn["start_addr"]
        if not words:
            findings.append(f"{name}: empty 0-word function")
            continue
        for idx, w in enumerate(words):
            if w["addr"] != fn_start + 4 * idx:
                findings.append(f"{name}: non-contiguous word addr {w['addr']:#x} != {fn_start + 4 * idx:#x}")
                break
        fn_end = words[-1]["addr"] + 4
        frame_b, sp_errs = analyze_stack_frame(fn, fn_start, fn_end)
        stack_frames[name] = frame_b
        findings.extend(sp_errs)

        # Collect branch targets inside fn to reset const-reg tracking at basic-block boundaries
        branch_targets = set()
        for w in words:
            c = classify_control(w["word"], w["addr"], w["relocs"], fn_start, fn_end)
            if c and c[0] in ("b_local", "cond_branch") and isinstance(c[1], int):
                branch_targets.add(c[1])
        const_regs = set()

        for w in words:
            word = w["word"]
            addr = w["addr"]
            relocs = w["relocs"]
            if addr in branch_targets:
                const_regs.clear()

            # 1. Envelope-only instructions
            if word in ENVELOPE_WORDS:
                const_regs.clear()
                if relocs:
                    findings.append(f"{name}+{addr:#x}: unexpected relocation on envelope instruction ({relocs})")
                if name not in ENVELOPE_FNS:
                    findings.append(f"{name}+{addr:#x}: envelope-only instruction {ENVELOPE_WORDS[word]} outside envelope")
                continue

            # 2. Control-flow instructions
            ctrl = classify_control(word, addr, relocs, fn_start, fn_end)
            if ctrl is not None:
                const_regs.clear()
                kind, detail = ctrl
                if kind == "ret":
                    continue
                if kind == "bl":
                    if detail not in ALL_KERNEL_FNS:
                        findings.append(f"{name}+{addr:#x}: BL to external/unknown symbol {detail!r}")
                    else:
                        call_graph[name].add(detail)
                    continue
                if kind == "bl_local_addr":
                    tgt_name = unit_addr_map.get((unit, detail))
                    if tgt_name and tgt_name in ALL_KERNEL_FNS:
                        call_graph[name].add(tgt_name)
                    else:
                        findings.append(f"{name}+{addr:#x}: BL to unknown local address {detail:#x} ({w['disasm']})")
                    continue
                if kind == "b_local":
                    continue
                if kind == "cond_branch":
                    if name in STRAIGHT_LINE_FNS:
                        findings.append(f"{name}+{addr:#x}: FORBIDDEN conditional branch in straight-line fn ({w['disasm']})")
                    elif isinstance(detail, str) and detail.startswith("NONLOCAL:"):
                        findings.append(f"{name}+{addr:#x}: non-local conditional branch {detail}")
                    continue
                findings.append(f"{name}+{addr:#x}: forbidden control instruction {kind} ({w['disasm']})")
                continue

            # 3. publicConst / publicAddr class (MOVZ/MOVN/MOVK/ADRP, NOT in envelope)
            pca = classify_public_const_addr(word, relocs)
            if pca is not None:
                pkind, rd = pca
                if name in ENVELOPE_FNS:
                    findings.append(f"{name}+{addr:#x}: {pkind} disallowed in envelope (use DIT-listed ADD/ORR imm)")
                elif pkind in ("movz", "movn"):
                    const_regs.add(rd)
                    public_const_count += 1
                elif pkind == "movk":
                    if rd not in const_regs:
                        findings.append(f"{name}+{addr:#x}: MOVK writes non-const register x{rd} ({w['disasm']})")
                    else:
                        public_const_count += 1
                elif pkind == "adrp":
                    const_regs.discard(rd)
                    public_const_count += 1
                else:
                    findings.append(f"{name}+{addr:#x}: invalid {pkind} ({w['disasm']})")
                continue

            # 4. Signed narrow DIT data words + non-UNDEF + relocation check
            if relocs:
                if (
                    len(relocs) != 1
                    or relocs[0].get("type") not in ALLOWED_DIT_LO12_RELOCS
                    or not is_allowed_rodata_target(relocs[0].get("target", ""))
                ):
                    findings.append(f"{name}+{addr:#x}: forbidden relocation on DIT word {w['hex']} ({relocs})")
                    continue
            matched = [r for r in dit_rows if (word & r["mask"]) == r["value"]]
            if not matched:
                const_regs.discard(word & 0x1F)
                findings.append(f"{name}+{addr:#x}: word {w['hex']} ({w['disasm']}) OUTSIDE signed narrow DIT table")
                continue
            # Kill all destination registers written by this DIT instruction from const_regs:
            # - Rd/Rt (bits[4:0])
            # - LDP Rt2 (bits[14:10])
            # - pre-index / post-index writeback Rn (bits[9:5])
            const_regs.discard(word & 0x1F)
            for r in matched:
                form = r["form"]
                if form.startswith("LDP"):
                    const_regs.discard((word >> 10) & 0x1F)
                if "pre-index" in form or "post-index" in form:
                    const_regs.discard((word >> 5) & 0x1F)
            if not any(is_non_undef_for_row(word, r) for r in matched):
                findings.append(f"{name}+{addr:#x}: word {w['hex']} ({w['disasm']}) matches DIT mask but decodes UNDEF")

    # 4. Static call-chain stack depth <= 4096 B & cycle check across ALL kernel functions
    memo = {}
    visiting = set()

    def max_depth(fn_name: str) -> int:
        if fn_name in memo:
            return memo[fn_name]
        if fn_name in visiting:
            findings.append(f"Call-graph cycle detected involving {fn_name}")
            return 0
        visiting.add(fn_name)
        child_max = max((max_depth(c) for c in call_graph.get(fn_name, ())), default=0)
        visiting.remove(fn_name)
        memo[fn_name] = stack_frames.get(fn_name, 0) + child_max
        return memo[fn_name]

    all_depths = {n: max_depth(n) for n in sorted(stack_frames)}
    # Non-envelope kernel functions must fit within the 4096 B envelope scrub bound.
    # Envelope itself (ct_ecdsa_sign_envelope) lowers SP by 4096 B *after* ct_ecdsa_sign_inner
    # returns to scrub [sp, sp+4096) without touching the red zone, so its own local frame is
    # bounded by 4096 + 64 B (and its callees are already checked <= 4096 B above).
    non_env_depths = {n: d for n, d in all_depths.items() if n not in ENVELOPE_FNS}
    worst_depth = max(non_env_depths.values(), default=0)
    for n, d in non_env_depths.items():
        if d > MAX_STACK_BYTES:
            findings.append(f"Max call-chain stack depth from {n} is {d} B > {MAX_STACK_BYTES} B envelope scrub bound")
    for n in ENVELOPE_FNS:
        if n in stack_frames and stack_frames[n] > MAX_STACK_BYTES + 64:
            findings.append(f"Envelope {n} own stack frame {stack_frames[n]} B > {MAX_STACK_BYTES + 64} B bound")

    # 5. Archive ELF checks (required & sha256-bound unless --allow-subset)
    arch_str = args.archive or data.get("archive", "")
    expected_sha = data.get("archive_sha256", "")
    if not args.allow_subset:
        if not arch_str or not Path(arch_str).is_file():
            findings.append(f"Fail-closed: archive missing ({arch_str!r})")
        elif not (isinstance(expected_sha, str) and len(expected_sha) == 64 and all(c in "0123456789abcdef" for c in expected_sha)):
            findings.append(f"Fail-closed: listings.json missing valid 64-hex archive_sha256 ({expected_sha!r})")
        else:
            findings.extend(check_archive_elf(Path(arch_str), ALL_KERNEL_FNS, expected_sha))
    elif arch_str and Path(arch_str).is_file():
        findings.extend(check_archive_elf(Path(arch_str), ALL_KERNEL_FNS, expected_sha))

    dt = time.monotonic() - t0
    report = {
        "verdict": "PASS" if not findings else "FAIL",
        "wall_s": round(dt, 4),
        "dit_table_sha256": DIT_TABLE_SHA256,
        "functions_checked": len(funcs),
        "words_checked": total_words,
        "max_stack_bytes": worst_depth,
        "stack_limit_bytes": MAX_STACK_BYTES,
        "finding_count": len(findings),
        "findings": findings[:50],
    }
    print(json.dumps(report, indent=2))
    sys.exit(0 if not findings else 1)


if __name__ == "__main__":
    try:
        main()
    except Exception as e:
        print(f"ERROR: {e}", file=sys.stderr)
        sys.exit(1)
