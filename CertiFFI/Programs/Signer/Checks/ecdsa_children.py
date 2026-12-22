# SPDX-License-Identifier: Apache-2.0
from walk_gen.record_caller import tracked
from walk_gen.record_children import Child, Children
from ecdsa_descriptions import INNER


def child_sources(root, roots, incoming=False):
    if INNER.symbol not in roots:
        return {}
    modules = ("DecodeSite", "ZeroSite", "InitPost", "NextPost")
    sources = tracked(root, ["ECDSA." + m for m in modules])
    return {INNER.symbol: Children(sources, "ECDSA.Inner", "(scalarBase : BitVec 64) (c : Call) (tab : Table)", {
        13: Child("decodeCall", "scalarBase", "t", "∀ t, Key.DecodeArgs c t", "t h",
                  "fun u => Restored t u ∧ u.V = SHA.Init.ScalarView.store t.V (c.sp + 104#64) (Key.fromKey c).1 ∧ u.g[0] = (Key.fromKey c).2",
                  "decodePost h v post.1.sp post.1.regs post.2.1 post.2.2", ("h.out", "h.src")),
        17: Child("zeroCall", "scalarBase", "t", "∀ t x ov, Key.CheckArgs c x ov t", "t x ov h",
                  "Scalar.ZeroSnap.Post (linked (pcAt base 17) t) x", "tested base h post", ("h.ptr",)),
        26: Child("seedRound", "tab.shaBase", "(Key.setup base v)", "∀ v, Key.Accepted c v → SHA.Init.Requirements E tab.shaBase (Key.initCall base c tab v)",
                  "v h (requirements a s h (scalar v h))", "SHA.Init.Post (Key.initCall base c tab v)",
                  pointers=("dst", "key", "msg", "data", "flag") if incoming else (), site="Key.InitSite", locate="Key.locate"),
        30: Child("generate", "tab.shaBase", "(setupNext base v)", "∀ i v, Round c i v → SHA.Next.Requirements E tab.shaBase (nextCall base c tab i v)",
                  "i v h (nextRequirements a s h)", "SHA.Next.Post (nextCall base c tab i v)",
                  pointers=("dst", "src") if incoming else (), site="NextSite", locate="locations"),
    }, 3808, ("a.keySep", "a.msgSep", "a.dataSep"))}
