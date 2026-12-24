# SPDX-License-Identifier: Apache-2.0
"""Lift an existing functional byte-leaf projection at a reached caller snapshot."""
from .program import program
from .function_entry import _camel_name, require
from .record_leaf_walk import leaf_walk, leaf_finish


def leaf_site(p, leaf, i, args, method, projection):
    name = _camel_name(p.spec.symbol)
    child = _camel_name(leaf.spec.symbol)
    require((i, leaf.spec.symbol) in p.calls and not leaf.calls and not leaf.depth,
            "expected direct leaf")
    inc = f"{name}.Incoming.{child}"
    bind = "\n    ".join(args)
    return f"""
open {program().card}.Standalone.{child} in
theorem recorded_{method} (k : LinuxK) (im : Image E base)
    (t : StateSnap) (h : {method.capitalize()}Args c t) :
    RecordedContract plan E P (pcAt base {i}) (pcAt base {i+1}) (atSnap ctx.parent t)
      (holds ctx.parent ({method.capitalize()}d c t)) := by
  have branch := ctx.code.bl {inc}.bl_{i}
  unfold {inc}.pc_{i} at branch
  have self : base = Shared.base Gen.{name}.listing := ctx.linkedBase.trans (by same_base)
  rw [← self] at branch
  let lr := pcAt base {i} + 4#64
  have next : pcAt base {i+1} = lr := by
    unfold lr pcAt
    rw [BitVec.add_assoc (base + _)]
    rfl
  obtain ⟨_,cont⟩ := im.code.2 {i+1} (by decide)
  have low := im.low {i+1} (by decide)
  rw [next] at cont low ⊢
  refine RecordedContract.snapshotCallExact im.good im.det branch (ctx.scope.rows {i} (by decide))
    (by decide +kernel) ?_
  intro before s st hs bp step atS snap
  have fill := ctx.ready.memory.filled ctx.sep hs
  let z := {inc}.child_{i} ctx.args (pcAt base {i})
  have ready : {child}.Ready E P z s := {inc}.bind_{i} (snap := t) ctx.ready fill
    (h.sp.trans ctx.sp)
    {bind}
    before s st hs bp step
{leaf_walk(leaf, i, name)}  have outArg := ready.reg0
  have inArg := ready.reg1
  rw [snap.2.1] at outArg inArg
  have dst : t.g[0] = z.p0 := by simpa [linked] using outArg
  have inp : t.g[1] = z.p1 := by simpa [linked] using inArg
  have rd : Reads s t.g[1] := by
    rw [inp]
    exact ⟨fun j hj => ready.memory.normal _ (ready.span1.covers j hj),ready.span1.low⟩
{projection[0]}
{leaf_finish(leaf)} {projection[1]}
{projection[2]}
"""


def byte_projection(source, method, fn, pair):
    """Keep the existing argument proof and post projection, plug in reached permissions."""
    _, token, decl = source.partition("\ntheorem " + method + " ")
    require(token and decl.count("  refine invoke ") >= 1, "missing byte call")
    proof = decl.split("\ntheorem ", 1)[0]
    before, tail = proof.split("  refine invoke ")
    forget, post = tail.split("?_ ", 1)[1].split("\n", 1)
    args = before[before.index("  have eq :"):before.index("  obtain ⟨imm,link⟩")]
    args = "\n".join(line for line in args.splitlines() if not line.startswith("  have rd :"))
    require("body v " in args and "sites." in before, "missing leaf contract")
    call = f"""  have body := {fn} (s₀ := s) (stopAt_safe im.good lr)
    (stopAt_det im.det lr) (clear.code ctx.code)
"""
    if pair:
        a, b = args.index("  have w :="), args.index("  obtain ⟨u,")
        args = args[:a] + """  have high : SpanAt P (z.p0 + 16#64) 16 8 :=
    ready.span0.subspan 16 (by decide) rfl (by decide) (by decide)
  have w : WriteNormalOK (stopAt E lr) s t.g[0] 16 ∧
      Mem.Store.isAligned t.g[0] 8 = true := by
    rw [dst]
    exact ⟨by simpa using (ready.writeSlice0 0 16 (by decide)).stopped lr,
      beq_iff_eq.mpr ready.span0.aligned⟩
  have w' : WriteNormalOK (stopAt E lr) s (t.g[0] + 16#64) 16 ∧
      Mem.Store.isAligned (t.g[0] + 16#64) 8 = true := by
    rw [dst]
    exact ⟨(ready.writeSlice0 16 16 (by decide)).stopped lr,beq_iff_eq.mpr high.aligned⟩
""" + args[b:]
    else:
        args = args.replace("by rw [h.target]; exact sites.out",
            "by rw [dst]; exact fun j hj => ((ready.writeSlice0 j 1 (by omega)).stopped lr).toWriteOK")
    require("sites." not in args, "unbound permissions")
    return call + args, forget, post.rstrip()


def generalize(source, method, child):
    body = source.split("\ntheorem " + method + " ",1)[1].split(" := by\n",1)[1].split("\ntheorem ",1)[0]
    body = body.replace("im.good im.det c.s₀ scalarBase sites.toCode", "good det s₀ scalarBase code")
    return f"""private theorem {method}At {{scalarBase : BitVec 64}} {{s₀ : State}}
    (good : E.Safe) (det : CodeDet E.code) (code : Gen.{child}Blocks.CodeAt E scalarBase) :
    EncodeBody E scalarBase s₀ := by
{body}"""


def byte_sites(p, spec, plans):
    from .function_entry import lean_header
    require(plans and {sym for _, sym in p.calls if sym != spec.child} == set(spec.leaves),
            "uncovered child schedule")
    name = _camel_name(p.spec.symbol)
    owner = program().kernel + "." + spec.owner
    imports = [f"{program().card}.Standalone.{name}World", "CertiFFI.Card.Entry.RecordedSnapshotLeaf",
               program().kernel + ".SHA.ScalarJoins"]
    for sym in spec.leaves:
        child = _camel_name(sym)
        imports.extend(f"{program().card}.Standalone.{m}" for m in
                       (child + "Placed", child + "Clear", name + "To" + child))
    out = lean_header().replace(program().card + ".WindowFacts", "\npublic import ".join(imports))
    out += f"""
namespace {owner}
open CertiFFI.Card.Entry {program().kernel}.Gen.{name}Blocks
open {program().result}
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export KitMem OSWitness.Linux
open CertiFFI.Math.Limbs4 Scalar.Math Scalar.CtScToBytes
open IsaWitness.Forms.Impl.Forms
namespace ScalarView
variable {{plan : AccessPlan}} {{E : Env}} {{P : BitVec 64 → Prop}} {{base : BitVec 64}}
  {{c : Call}} (ctx : World plan E P base c)
"""
    for i, sym in p.calls:
        if sym == spec.child:
            continue
        m, *args = spec.leaves[sym]
        require(m in ("decode", "encode"), "expected byte projection")
        pair = m == "decode"
        if not pair:
            out += generalize(spec.support["SHA.ScalarJoins"], "toBytes", _camel_name(sym))
        proj = byte_projection(spec.support["SHA.ScalarBodies"], m, "fromBytes" if pair else "toBytesAt", pair)
        out += leaf_site(p, plans[sym], i, args, m, proj)
    return out + f"end ScalarView\nend {owner}\nend\n"


def attach_bytes(key, d):
    k = "(kernel : OSWitness.Linux.LinuxK)"
    d = d.replace("(calls : ScalarCalls E base c)", k)
    d = d.replace("(h : Requirements E base c)", "(h : Requirements E base c) " + k)
    for m in ("decode", "encode"):
        d = d.replace(f"calls.{m} ", f"ScalarView.recorded_{m} ctx kernel im ")
    return d.replace("h.start h.calls", "h.start kernel").replace("contract im h)", "contract im h kernel)")
