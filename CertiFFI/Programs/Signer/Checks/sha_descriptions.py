# SPDX-License-Identifier: Apache-2.0
"""Signer descriptions using CTKernel and Walk.OpStep names.

c is the existing SHA.<family>.Call, base the function address. snapN is
the snapshot at word N on entry to this invocation of a loop or region.
k counts remaining back edges. Guarded copies count 32 when reached.
"""
from walk_gen.function_spec import Buffer, FunctionSpec, Loop, LoopScope, Scalar


def _entry(family):
    return (f"fun s => SHA.{family}.Image E base ∧ SHA.{family}.Requirements E base c ∧ "
            "atSnap c.s₀ c.init s")


def _loop(family, head, size, predicate, snapshot=None, *, window="", helper=""):
    """Bind the existing call and, where needed, the actual loop-entry snapshot."""
    module = {"Compression": "Invariants", "Hmac": "HmacContract",
              "Init": "InitContract", "Next": "NextContract"}[family]
    args = (("c", f"SHA.{family}.Call"),)
    if snapshot is not None:
        args += ((f"snap{snapshot}", "StateSnap"),)
    return Loop(head, size, predicate, scope=LoopScope(
        imports=("CertiFFI.Programs.Signer.Function.CTKernel.SHA." + module,
                 "CertiFFI.Card.Walk.Snapshot"), binders=args), window=window, helper=helper)


def _copy(family, head, regs, data, size=32, *, window=""):
    return _loop(family, head, size, f"fun k => holds c.s₀ (SHA.Copy.Loop {regs} snap{head} "
                f"({data}) (({size}) - 1 - k))", head, window=window)


_K = Buffer("constants", None, 256, "r", 1, base="SHA.Compression.tableAddress sha",
            rodata_offset="layout.sha256KOff")
COMPRESS = FunctionSpec(
    "ct_sha256_compress",
    (Buffer("state", 0, 32, "rw", 8), Buffer("block", 1, 64, "r", 1),
     _K),
    304, ("state",), aliases=(("block", "constants"),),
    loops=(_loop("Compression", 6, 16, "fun k => holds c.s₀ (SHA.Compression.Loading c (15 - k))"),
           _loop("Compression", 14, 48, "fun k => holds c.s₀ (SHA.Compression.ExpandingWords c (47 - k))"),
           _loop("Compression", 48, 64, "fun k => holds c.s₀ (SHA.Compression.Running c (63 - k))")),
    pre=_entry("Compression"), post="holds c.s₀ (SHA.Compression.Post c)",
)

def args(dst, src):
    return f"""(by rw [pre.sp, stack, ctx.sp]; bv_omega)
        (by rw [pre.sp]; exact ctx.budget) (by rw [{dst},stack,ctx.sp]; bv_omega)
        {src} (ctx.table eng)"""


HMAC = FunctionSpec(
    "ct_hmac_sha256",
    (Buffer("dst", 0, 32, "w", 4), Buffer("key", 1, 32, "r", 1),
     Buffer("msg", 2, "n", "r", 1, capacity=129), _K), 304, ("dst",),
    scalars=(Scalar("n", 3, 32, domain="SHA.Hmac.Length n"),),
    aliases=(("dst", "key"), ("dst", "msg"), ("key", "msg"), ("key", "constants"), ("msg", "constants")),
    loops=(_loop("Hmac", 16, 32, "fun k => holds c.s₀ (SHA.Hmac.Mask.Progress false snap16 c.key (31 - k))", 16,
                 window="(by rw [src']; exact ctx.span1)", helper="Mask.innerLoop"),
           _loop("Hmac", 50, "n / 64", "fun k => holds c.s₀ (SHA.Hmac.Full.Running c.s₀ c.init "
                "c.key c.message (n / 64 - 1 - k))",
                 window=args("dest", "n (by rw [ctx.len msg]; omega) (by rw [toBlock,pre.stream.source,ctx.arg msg (by omega),Nat.zero_add])")),
           _copy("Hmac", 71, "SHA.Hmac.Padding.regs", "SHA.Hmac.rest c.message", "n % 64", window="""(by
          rw [h.src, suffix]
          have positive : 0 < m.size := by have := (bounds msg.length).1; omega
          exact (ctx.message msg positive).subspan (64*(m.size/64)) (by omega) rfl (by decide) (Nat.one_dvd _))"""),
           _loop("Hmac", 140, 32, "fun k => holds c.s₀ (SHA.Hmac.Mask.Progress true snap140 c.key (31 - k))", 140,
                 window="(by rw [h.src]; exact ctx.span1)", helper="Mask.outerLoop"),
           _copy("Hmac", 166, "SHA.Hmac.OuterCopy.regs",
                 "SHA.Hmac.digest (SHA.Hmac.keyBlock c.key 0x36) c.message",
                 window="(by rw [h.src]; exact ctx.frame.subspan 40 (by decide) rfl (by decide) (by decide))")),
    pre=_entry("Hmac"), post="holds c.s₀ (SHA.Hmac.Post c)",
)

INIT = FunctionSpec(
    "ct_rfc6979_init",
    (Buffer("state", 0, 68, "rw", 4), Buffer("key", 1, 32, "r", 1),
     Buffer("msg", 2, 32, "r", 1), Buffer("aux", 3, 32, "r", 1, active="flag ≠ 0"), _K),
    240, ("state",), scalars=(Scalar("flag", 4, 32),),
    aliases=(("key", "msg"), ("key", "aux"), ("msg", "aux"),
             ("key", "constants"), ("msg", "constants"), ("aux", "constants")),
    loops=(_copy("Init", 19, "SHA.Init.keyRegs", "c.key"),
           _loop("Init", 27, 32, "fun k s => ∃ d, c.data = some d ∧ "
                "holds c.s₀ (SHA.Copy.Loop SHA.Init.dataRegs snap27 d (31 - k)) s", 27),
           _loop("Init", 33, 32, "fun k => holds c.s₀ (SHA.Init.Fill.Progress snap31 (31 - k))", 31),
           _copy("Init", 43, "⟨10,8,9,11⟩", "SHA.Init.initial.v"),
           _copy("Init", 65, "⟨8,21,22,9⟩", "(c.step SHA.Init.initial 0).v")),
    pre=_entry("Init"), post="holds c.s₀ (SHA.Init.Post c)",
)

# Next.enter branches to 9 or 27 using the packed retry flag at state+64.
NEXT = FunctionSpec(
    "ct_rfc6979_next",
    (Buffer("dst", 0, 32, "w", 1), Buffer("state", 1, 68, "rw", 4), _K),
    96, ("dst", "state"),
    loops=(_copy("Next", 12, "SHA.Next.regs", "c.state.v"),
           _copy("Next", 34, "SHA.Next.outputRegs", "(SHA.Hmac.generate c.state).1")),
    pre=_entry("Next"), post="holds c.s₀ (SHA.Next.Post c)",
)

# Caller fragment only. Inner.checkStatus exits to 108 before the latch.
# Inner.retry exhausts to 41. Both continuations establish Inner.Exit at 122.
INNER_RETRY = Loop(
    28, 256, "fun k => holds c.s₀ (ECDSA.Inner.Round c (255 - k))",
    exit_relation="fun k edge s => holds c.s₀ (fun t => ECDSA.Inner.Stable c t ∧ "
                  "((edge = 41 ∧ k = 0) ∨ (edge = 108 ∧ c.es.secretValid c.a.sk = true ∧ "
                  "∃ b : Bytes 65, SHA.Buffer t.V (c.sp + 5#64) b ∧ "
                  "c.es.attemptValid c.a.ctx c.a.sk c.a.msg (c.a.nonce (255 - k)) b))) s",
)

# Loop entry requires the auxiliary input only on the flag-enabled arm.
OPTIONAL_COPIES = {INIT.symbol: {27: "aux"}}

SPECS = {f.symbol: f for f in (COMPRESS, HMAC, INIT, NEXT)}
SHA = tuple(SPECS.values())
