# SPDX-License-Identifier: Apache-2.0
"""Generate concrete memory read/write/mapped checks for every memory site on the seal route."""

from fixtures import seal_fields
from seal_program import BIAS, DIRECTORY, selection

ROUTE = DIRECTORY.parent / "Route"
NS = "CertiFFI.Programs.Signer.Runtime.SealWitness.Path.Places"
CHUNK_SIZE = 35
FRAME_BASE = 0x7000F000
CONTEXT_BASE = 0x20010000

SLICE_HELPERS = [
    """private theorem untouched_init (lo hi : Nat) :
    ∀ q : BitVec 64, lo ≤ q.toNat → q.toNat < hi → virtualByte q = virtualByte q :=
  fun _ _ _ => rfl""",
    """private theorem untouched_step {m : Bytes} {va : BitVec 64} {k : Nat} {d : BitVec (k * 8)}
    {lo hi : Nat} (h : ∀ q : BitVec 64, lo ≤ q.toNat → q.toNat < hi → m q = virtualByte q)
    (hdisj : hi ≤ va.toNat ∨ va.toNat + k ≤ lo) :
    ∀ q : BitVec 64, lo ≤ q.toNat → q.toNat < hi → patch m va k d q = virtualByte q := by
  intro q h1 h2
  unfold patch
  rw [ite_eq_right (fun hc => by omega)]
  exact h q h1 h2""",
    """private theorem vb_seg0 {q : BitVec 64} (h1 : bias ≤ q.toNat)
    (h2 : q.toNat - bias < Facts.load0Filesz) :
    virtualByte q = fileByte SignerImage.seg0 (q.toNat - bias) := by
  unfold virtualByte
  rw [ite_eq_right (fun h => by omega), ite_eq_left h2]""",
    """private theorem vb_frame_dataLo {q : BitVec 64}
    (h1 : 0x7000f000 + 336 ≤ q.toNat) (h2 : q.toNat < 0x7000f000 + 352) :
    virtualByte q = fileByte SignerImage.seg0 (dataLo + (q.toNat - (0x7000f000 + 336))) := by
  have hb : bias < 0x7000f000 := by decide
  have hf0 : Facts.load0Filesz < 0x20000000 - bias := by decide
  have hf1 : Facts.load1Vaddr + Facts.load1Filesz < 0x20000000 - bias := by decide
  have hf2 : Facts.load2Vaddr + Facts.load2Memsz < 0x20000000 - bias := by decide
  unfold virtualByte
  rw [ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega),
    ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega),
    ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega),
    ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega),
    ite_eq_left (by omega)]
  unfold frameByte
  rw [ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega),
    ite_eq_right (fun h => by omega), ite_eq_left (by omega)]
  exact congrArg (fileByte SignerImage.seg0) (by omega)""",
    """private theorem vb_frame_dataHi {q : BitVec 64}
    (h1 : 0x7000f000 + 352 ≤ q.toNat) (h2 : q.toNat < 0x7000f000 + 368) :
    virtualByte q = fileByte SignerImage.seg0 (dataHi + (q.toNat - (0x7000f000 + 352))) := by
  have hb : bias < 0x7000f000 := by decide
  have hf0 : Facts.load0Filesz < 0x20000000 - bias := by decide
  have hf1 : Facts.load1Vaddr + Facts.load1Filesz < 0x20000000 - bias := by decide
  have hf2 : Facts.load2Vaddr + Facts.load2Memsz < 0x20000000 - bias := by decide
  unfold virtualByte
  rw [ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega),
    ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega),
    ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega),
    ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega),
    ite_eq_left (by omega)]
  unfold frameByte
  rw [ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega),
    ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega),
    ite_eq_left (by omega)]
  exact congrArg (fileByte SignerImage.seg0) (by omega)""",
]


def _emit_module(stage, name, imports, body):
    root = ".".join(DIRECTORY.parent.parts)
    lines = [
        "/- SPDX-License-Identifier: Apache-2.0 -/",
        "module",
        *(f"public import {root}.{dep}" for dep in imports),
        "",
        "/- Generated from the seal route memory accesses. -/",
        "public section",
        f"namespace {NS}",
        "open CertiFFI.Programs.Signer.Runtime.Seal",
        "open ProgramWitness ArchWitness",
        "set_option autoImplicit false",
        "set_option maxRecDepth 20000",
        "set_option maxHeartbeats 4000000",
        "",
        *body,
        f"end {NS}",
        "end",
        "",
    ]
    with (stage / ROUTE / (name + ".lean")).open("w") as f:
        f.write("\n".join(lines))


def _elf_slice(img, fields, addr, n):
    """If virtualByte on [addr, addr + n) reduces to a contiguous fileByte seg0 slice,
    return (kind, pre_bias_vaddr, off_expr); else None."""
    seg0 = img.loads[0]
    off = addr - BIAS
    if BIAS <= addr and off + n <= seg0["filesz"]:
        return ("seg0", off, str(off))
    if FRAME_BASE + 336 <= addr and addr + n <= FRAME_BASE + 352:
        delta = addr - (FRAME_BASE + 336)
        return ("dataLo", fields["dataLo"] + delta, str(fields["dataLo"] + delta))
    if FRAME_BASE + 352 <= addr and addr + n <= FRAME_BASE + 368:
        delta = addr - (FRAME_BASE + 352)
        return ("dataHi", fields["dataHi"] + delta, str(fields["dataHi"] + delta))
    return None


def _reads_from_slice(thm_name, lay, mem, addr, n, data, kind, off_expr, slice_name, patch_chain):
    # Build untouched proof through patch_chain
    steps = [f"  have hu0 := untouched_init {addr} {addr + n}"]
    prev = "hu0"
    for idx, mname in enumerate(patch_chain, 1):
        cur = f"hu{idx}"
        steps.append(f"  have {cur} : ∀ q : BitVec 64, {addr} ≤ q.toNat → q.toNat < {addr + n} → {mname} q = virtualByte q := untouched_step {prev} (by decide)")
        prev = cur
    if kind == "seg0":
        vb_step = (
            f"  have hvb : ∀ j < {n}, virtualByte ({addr}#64 + BitVec.ofNat 64 j) =\n"
            f"      fileByte SignerImage.seg0 ({off_expr} + j) := by\n"
            f"    intro j hj\n"
            f"    have hq : ({addr}#64 + BitVec.ofNat 64 j).toNat = {addr} + j := by\n"
            f"      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega\n"
            f"    have hb : bias = {BIAS} := rfl\n"
            f"    have hfl : {off_expr} + {n} ≤ Facts.load0Filesz := by decide\n"
            f"    rw [vb_seg0 (by omega) (by omega)]\n"
            f"    exact congrArg (fileByte SignerImage.seg0) (by omega)"
        )
    else:
        lem = "vb_frame_dataLo" if kind == "dataLo" else "vb_frame_dataHi"
        base_const = FRAME_BASE + (336 if kind == "dataLo" else 352)
        vb_step = (
            f"  have hvb : ∀ j < {n}, virtualByte ({addr}#64 + BitVec.ofNat 64 j) =\n"
            f"      fileByte SignerImage.seg0 ({off_expr} + j) := by\n"
            f"    intro j hj\n"
            f"    have hq : ({addr}#64 + BitVec.ofNat 64 j).toNat = {addr} + j := by\n"
            f"      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega\n"
            f"    rw [{lem} (by omega) (by omega)]; exact congrArg (fileByte SignerImage.seg0) (by have : {kind} = {off_expr} := rfl; omega)"
        )
    steps_txt = "\n".join(steps)
    return (
        f"theorem {thm_name} : Reads {lay} {mem} {addr}#64 {n} {data}#{n * 8} := by\n"
        f"{steps_txt}\n"
        f"{vb_step}\n"
        f"  have hok : ∀ j : Fin {n}, ({lay}.mapped ({addr}#64 + BitVec.ofNat 64 j.val) &&\n"
        f"      bytes_{slice_name} j.val == ({data}#{n * 8}).extractLsb\x27 (8 * j.val) 8) = true := by\n"
        f"    decide +kernel\n"
        f"  unfold Reads\n"
        f"  rw [List.all_eq_true]\n"
        f"  intro j hj\n"
        f"  have hlt : j < {n} := List.mem_range.mp hj\n"
        f"  have hq : ({addr}#64 + BitVec.ofNat 64 j).toNat = {addr} + j := by\n"
        f"    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega\n"
        f"  rw [{prev} _ (by omega) (by omega), hvb j hlt, {slice_name} j hlt]\n"
        f"  exact hok ⟨j, hlt⟩"
    )


def access_items(img, points):
    """Return (items, slice_requests) where each item is (uses_slice, theorem_text)."""
    fields = seal_fields(img)
    end_id = points[-1]["i"]
    lay = f"(layout p{end_id}.pc)"
    patched = set()
    patch_chain = []
    items = []
    requests = []

    def add_read(thm_name, mem, addr, n, data):
        unpatched = all((addr + j) not in patched for j in range(n))
        sl = _elf_slice(img, fields, addr, n) if unpatched else None
        if sl is not None:
            kind, pre_bias, off_expr = sl
            slice_name = f"slice_{thm_name}"
            requests.append((slice_name, pre_bias, n))
            items.append((
                True,
                _reads_from_slice(
                    thm_name, lay, mem, addr, n, data, kind, off_expr, slice_name, list(patch_chain)
                ),
            ))
        else:
            items.append((
                False,
                f"theorem {thm_name} : Reads {lay} {mem} {addr}#64 {n} {data}#{n * 8} := by\n"
                f"  unfold Reads; decide +kernel",
            ))

    for h in points:
        if "addr" not in h:
            continue
        i = h["i"]
        addr = h["addr"]
        n = h["n"]
        data = h["data"]
        form = h["form"]
        mem = h["memory"]
        if h["store"]:
            items.append((
                False,
                f"theorem wr{i} : Writable {lay} {addr}#64 {n} := by\n  unfold Writable; decide +kernel",
            ))
            if form in ("stpQ", "sturQ", "strUQ") or (form == "stpOff" and addr % n != 0):
                items.append((
                    False,
                    f"theorem mp{i} : (List.range {n}).all (fun j => {lay}.mapped "
                    f"({addr}#64 + BitVec.ofNat 64 j)) = true := by\n  decide +kernel",
                ))
            for j in range(n):
                patched.add(addr + j)
            patch_chain.append(f"m{i + 1}")
        elif form == "ldpQ":
            lo = data & ((1 << 128) - 1)
            hi = data >> 128
            add_read(f"lo{i}", mem, addr, 16, lo)
            add_read(f"hi{i}", mem, addr + 16, 16, hi)
        else:
            add_read(f"read{i}", mem, addr, n, data)
    return items, requests


def generate(img, stage, points):
    """Emit Program.AccessBytes (if needed), Route.Access0.. and root Route.Access."""
    (stage / ROUTE).mkdir(parents=True, exist_ok=True)
    items, requests = access_items(img, points)
    if requests:
        selection(img, stage, "AccessBytes", requests)
    chunk_names = []
    for k in range(0, len(items), CHUNK_SIZE):
        idx = len(chunk_names)
        name = f"Access{idx}"
        chunk_names.append(name)
        chunk = items[k : k + CHUNK_SIZE]
        has_slice = any(uses_sl for uses_sl, _ in chunk)
        imports = ["Route.EndpointData", "Path.JoinMem"]
        body = []
        if has_slice:
            imports.append("Program.AccessBytes")
            body.extend(SLICE_HELPERS)
        body.extend(txt for _, txt in chunk)
        _emit_module(stage, name, imports, body)
    _emit_module(
        stage,
        "Access",
        [f"Route.{name}" for name in chunk_names],
        [],
    )
    return chunk_names
