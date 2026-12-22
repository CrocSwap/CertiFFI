# SPDX-License-Identifier: Apache-2.0
"""Register and cursor bindings for recorded nonce calls."""
from walk_gen.record_caller import tracked
from walk_gen.record_nested import Bind, Nested


def next_caller(root):
    modules = tracked(root, ("SHA." + m for m in (
        "HmacSite NextCopy NextEntry NextRetryCopy NextTag NextMAC NextGenerate NextOutput NextContract").split()))
    facts = """theorem World.src : c.src = ctx.args.p1 := by
  have h := ctx.ready.reg1
  rw [ctx.snap.2.1] at h
  exact h
"""
    key = Bind("", "Update c t", (
        "(by rw [h.result,ctx.src])", "(by rw [h.key,ctx.src])",
        "(by intro _; rw [h.msg,ctx.sp]; bv_omega)",
        "(BitVec.eq_of_toNat_eq (h.count.trans c.size))", "(by unfold Hmac.Length; decide)"))
    val = Bind("{k v : Bytes 32}", "ValueArgs c k v t", (
        "(by rw [h.result,ctx.src])", "(by rw [h.key,ctx.src])",
        "(by intro _; rw [h.msg,ctx.src])", "(BitVec.eq_of_toNat_eq h.count)",
        "(by unfold Hmac.Length; decide)"))
    cursor = {i: f"(by rw [{x},ctx.src]; exact ctx.ready.span1.subspan 0 (by decide) "
                 "(by simp) (by decide) (by decide))" for i, x in [(2, "h.fromV"), (7, "src")]}
    extra = {0: "(by change SpanAt P (c.src + _) _ _; rw [ctx.src]; "
                "exact ctx.ready.span1.subspan 64 (by decide) rfl (by decide) (by decide))",
             8: "(by rw [pre.sp]; exact ctx.frame)"}
    return Nested("SHA.Next", "ct_hmac_sha256", "SHA.Hmac", 304, modules, "SHA.HmacSite",
                  "SHA.NextCopy", "SHA.NextRetryCopy", {21: key, 26: val, 32: val},
                  {"value": val}, facts, cursor, extra)


def init_caller(root):
    modules = tracked(root, ("SHA." + m for m in (
        "HmacSite InitCopy InitScalar InitKey InitData InitLoop InitState InitValue InitTag "
        "InitEngine InitMAC InitRekey InitSecond InitContract").split()))
    support = tracked(root, ("SHA.NextRetryCopy", "SHA.ScalarBodies", "SHA.ScalarJoins"))
    facts = """theorem World.dst : c.dst = ctx.args.p0 := by
  have h := ctx.ready.reg0
  rw [ctx.snap.2.1] at h
  exact h
"""
    params = "{s : Rfc6979State} {tag : UInt8}"
    key = Bind(params, "Update c s tag t", (
        "(by rw [h.result,ctx.dst])", "(by rw [h.keyArg,ctx.dst])",
        "(by intro _; rw [h.msgArg,Call.buf,ctx.sp]; bv_omega)",
        "(by rw [h.count,Call.length]; split <;> decide)", "rfl",
        "(by rw [h.count,Call.length]; unfold Hmac.Length; split <;> decide)"),
        "(CertiFFI.Card.Walk.WordResult.low t.g[3])")
    val = Bind(params, "Generate c s tag t", (
        "(by rw [h.result,ctx.dst])", "(by rw [h.keyArg,ctx.dst])",
        "(by intro _; rw [h.msgArg,ctx.dst])", "(BitVec.eq_of_toNat_eq h.count)", "(by unfold Hmac.Length; decide)"))
    binds = {57: key, 75: key, 63: val, 80: val}
    forwards = {"keyCall": key, "valueCall": val}
    cursor = {i: f"(by rw [{x},ctx.dst]; exact ctx.ready.span0.subspan 0 (by decide) "
                 "(by simp) (by decide) (by decide))" for i, x in [(10, "h.src"), (14, "src")]}
    cursor[3] = "(by rw [s.key]; have eq := ctx.ready.reg1; rw [ctx.snap.2.1] at eq; rw [eq]; exact ctx.ready.span1)"
    cursor[6] = """(by
      have flag : ctx.args.x4.toNat ≠ 0 := by
        have e := ctx.ready.scalar4
        rw [ctx.snap.2.1] at e
        rw [← e]
        intro z
        exact (h.flag.mpr (by rw [hd]; rfl)) (BitVec.eq_of_toNat_eq z)
      rw [s.data]
      have r := ctx.ready.reg3 flag
      rw [ctx.snap.2.1] at r
      rw [r]
      exact ctx.ready.span3 flag)"""
    extra = {17: "(by rw [pre.sp]; exact ctx.frame)"}
    leaves = {"ct_sc_from_bytes": ("decode", "(by rw [h.target,ctx.sp]; bv_omega)",
              "(by rw [h.input]; have r := ctx.ready.reg2; rw [ctx.snap.2.1] at r; exact r)"),
              "ct_sc_to_bytes": ("encode", "(by rw [h.target,Call.buf,ctx.sp]; bv_omega)",
              "(by rw [h.input,ctx.sp]; bv_omega)")}
    return Nested("SHA.Init", "ct_hmac_sha256", "SHA.Hmac", 304, modules, "SHA.HmacSite",
                  "SHA.InitCopy", "SHA.NextRetryCopy", binds, forwards, facts, cursor, extra,
                  support, leaves)


def nested_sources(root, roots, incoming):
    result = {}
    if incoming and {"ct_hmac_sha256", "ct_sha256_compress"} <= set(roots):
        if "ct_rfc6979_next" in roots:
            result["ct_rfc6979_next"] = next_caller(root)
        if "ct_rfc6979_init" in roots:
            result["ct_rfc6979_init"] = init_caller(root)
    return result
