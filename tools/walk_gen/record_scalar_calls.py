# SPDX-License-Identifier: Apache-2.0
"""Connect tracked snapshot projections to the scalar walk on the caller's deck."""
from .program import program
from dataclasses import dataclass
import re
from textwrap import dedent

from .function_entry import _camel_name, require
from .record_source import PARAMS, _common


@dataclass(frozen=True)
class ScalarCalls:
    sources: dict[str, str]
    owner: str
    methods: tuple[str, ...]


def _sites(head, scheduled, used):
    site = re.search(r"Contract E \(pcAt base (\w+)\)", head)
    require(site, "missing caller PC")
    idx = site[1]
    pcs = list(map(int, re.findall(r"\bi = (\d+)", head))) if idx == "i" else [int(idx)]
    require(pcs and len(set(pcs)) == len(pcs) and all(i in scheduled and i not in used for i in pcs),
            "unrecognized or repeated scalar site")
    targets = {scheduled[i] for i in pcs}
    require(len(targets) == 1, "mixed scalar target")
    used.update(pcs)
    return idx, pcs, targets.pop()


def _locals(head):
    """Extract actual stack offsets, retaining symbolic slots and their alignment."""
    result = {}
    for label, reg, literal, offset in re.findall(
            r"\((\w+) : t\.g\[(\d+)\] = t\.sp \+ (?:(\d+)#64|BitVec\.ofNat 64 (\(8\*k\)|\w+))\)", head):
        off = literal or offset
        require(off in ("a", "b", "(8*k)") or off.isdigit(), "unsupported scalar offset")
        result[int(reg)] = (label, off)
    return result


def _header(head, key, parent, local, buffers):
    marker = "(im : Code E base)"
    require(head.count(marker) == 1, "unknown image argument")
    args = f"{PARAMS}\n    (scope : Scope plan E P s base) (world : BodyEnv plan E P s base) (hsc : sc = world.scalar)"
    for b in buffers:
        if b.reg not in local and not b.writable:
            args += f"\n    (srcSpan : SpanAt P t.g[{b.reg}] {b.size} {b.align})"
    al = "".join(f" (aligned{off} : 8 ∣ {off} := by decide)"
                 for _, off in local.values() if off in ("a", "b"))
    sig, sep, result = head.partition(" :\n    ")
    require(sep, "missing snapshot post")
    return _common(sig.replace("theorem "+key+" ", "theorem recorded_"+key+" ", 1)
                   .replace(marker, args+"\n    "+marker) + al + sep + result, parent)


def _branch(parent, target, idx, pcs, end):
    call = f"pcAt base {idx}"
    after = f"pcAt base {int(idx)+1}" if idx.isdigit() else "pcAt base (i+1)"
    live = f"Standalone.{target}.Live"
    inc = f"Standalone.{parent}.Incoming.{target}"
    split = ""
    if idx == "i":
        split = "    have which : " + " ∨ ".join(f"i = {i}" for i in pcs) + " := by omega\n"
        split += "    rcases which with " + " | ".join("rfl" for _ in pcs) + "\n"
    clears = "".join(f"""    · exact {live}.clearAt (Shared.base Gen.{parent}.listing + Gen.{parent}.listing.entry
        + BitVec.ofNat 64 {4*(i+1)}) (by decide +kernel)
""" for i in pcs)
    # Supply the word and displacement via the linked BL before elaborating the rows.
    proof = "".join(f"""    · have e := world.code.bl {inc}.bl_{i}
      exact ⟨_,_,_,e,scope.rows {i} (by decide),by decide +kernel⟩
""" for i in pcs)
    return f"""  let resumePC := {after}
  have nextEq : {call} + 4#64 = resumePC := (nextPC base {idx}).symm
  have linkedBase : base = Shared.base Gen.{parent}.listing := by
    rw [world.linkedBase]
    same_base
  have scalarBase : sc = Shared.base Gen.{target}.listing := by
    exact hsc.trans (show Shared.base Gen.{program().listing('scalar_base')}.listing = Shared.base Gen.{target}.listing by by_distance)
  have branch : ∃ w imm d, CalleeFrame.BlSite E ({call}) ({live}.loc 0) w imm ∧
      plan ({call}) = some (.bl imm,d) ∧ w.extractLsb' 12 20 ≠ 0xD69F0#20 := by
    have rowsHere := scope.rows
    rw [linkedBase] at rowsHere ⊢
{split}{proof.replace('scope.rows', 'rowsHere')}  obtain ⟨word,imm,align,blSite,blRow,plain⟩ := branch
  have clear : {live}.Clear resumePC := by
    unfold resumePC
    rw [linkedBase]
{split}{clears}  have rows : Standalone.{target}.Placed plan := by
    rw [world.common]
    exact Standalone.{target}.placedIndexed world.placed
  have countOK : {int(idx)+1 if idx.isdigit() else 'i+1'} < Gen.{parent}.count := by
    unfold Gen.{parent}.count
    omega
  have endpoint : CalleeFrame.RetSite E ({live}.loc {end}) resumePC :=
    ⟨{live}.lookup world.code {end} (by decide),im.code.2 _ countOK,im.low _ countOK⟩
  have joined : SnapshotReturn plan E P ({call}) resumePC (Gen.{target}Blocks.pcAt sc 0)
      (Gen.{target}Blocks.pcAt sc {end}) s t := by
    rw [scalarBase]
    refine SnapshotReturn.ofWalk world.k im.good im.det blSite blRow plain nextEq endpoint
      (rows {end} (by decide)) (clear.here 0 (by decide)) (clear.here {end} (by decide)) ?_
    intro actual atActual snap
"""


def _windows(child, head, local):
    framed = bool(child.depth)
    target = "Standalone." + _camel_name(child.spec.symbol)
    stack = "t.sp"
    facts = ["by rw [snap.2.1]; simp [linked,nextEq,z]", "world.memory.walk world.sep snap.1"]
    out = ""
    if local:
        out += "    have locals := " + ("live.stack access" if "(live :" in head else "stack") + "\n"
        out += "    have full := budgetSpan world.stores locals\n"
    if framed:
        # The caller owns a larger frame on some paths. Take its top slice.
        grant = re.search(r"live\.nested access (\d+) (\d+) \(by decide\)", head)
        require(grant and local, "missing nested grant")
        n = int(grant[1])
        depth = child.depth
        require(n >= depth and (n-depth) % 16 == 0, "bad stack slice")
        stack = f"t.sp - {depth}#64"
        out += f"""    have grant := {grant[0]}
    have sub : ByteBudget E s ({stack}) {depth} := by
      have win := grant.slice {(n-depth)//16} {depth} (by decide)
      rw [show {stack} = t.sp - {n}#64 + BitVec.ofNat 64 (16*{(n-depth)//16}) by bv_omega]
      exact win
    have frame := budgetSpan world.stores sub
"""
        facts = [f"by rw [snap.2.2.1]; exact (BitVec.sub_add_cancel t.sp {depth}#64).symm", facts[0],
                 "sub.carry snap.1", "frame", facts[1]]
    values = [stack, "resumePC"]
    for b in child.spec.buffers:
        r = b.reg
        require(r is not None and b.size == 32, "unexpected scalar buffer")
        values.append(f"t.g[{r}]")
        facts.append("by rw [snap.2.1]; simp [linked,z]")
        if r in local:
            eq, off = local[r]
            al = "aligned"+off if off in ("a", "b") else "by exact ⟨k,rfl⟩" if off == "(8*k)" else "by decide"
            out += f"""    have span{r} : SpanAt P t.g[{r}] 32 8 := by
      rw [{eq}]
      exact full.subspan {off} (by omega) rfl (by decide) ({al})
"""
            facts.append(f"span{r}")
            if framed:
                facts.append(f"by change Standalone.Apart ({stack}) {depth} t.g[{r}] 32; rw [{eq}]; "
                             f"exact frameApart frame full {off} (by omega)")
            if b.writable:
                facts.append(f"by change ∀ j m, j+m ≤ 32 → WriteNormalOK E actual (t.g[{r}] + BitVec.ofNat 64 j) m; "
                             f"rw [{eq}]; exact Standalone.slices (locals.carry snap.1) {off} (by omega)")
        elif b.writable:
            require(not framed and b.align == 1 and "dstByte" in head, "unknown byte output")
            out += """    have writes : ∀ j, j < 32 → WriteOK E s (t.g[0] + BitVec.ofNat 64 j) 1 := by
      intro j hj
      rw [dst,BitVec.add_assoc,← BitVec.ofNat_add]
      exact dstByte _ (by omega)
    obtain ⟨spanOut,writeOut⟩ := byteWindow world.stores writes
"""
            facts += ["spanOut", "fun j m h => carryWrite (writeOut j m h) snap.1"]
        else:
            require(not framed, "unbound framed input")
            facts.append("srcSpan")
    values += [f"t.g[{x.reg}]" for x in child.spec.scalars]
    kind = "Ready" if framed else "LeafAccess"
    return out + f"""    let z : {target}.Args := ⟨{','.join(values)}⟩
    have ready : {target}.{kind} E P z actual := by
      refine ⟨{','.join('?_' for _ in facts)}⟩
""" + "".join("      · " + (v[3:] if v.startswith("by ") else "exact "+v) + "\n" for v in facts)


def _walk(child, end):
    name = _camel_name(child.spec.symbol)
    mod = f"Standalone.{name}"
    live = mod + ".Live"
    width = f"Indexed.width{name} i" if any(b.align == 1 for b in child.spec.buffers) else "8"
    out = f"""    have placed : ∀ i < {end}, omitPC plan ({live}.loc {end}) ({live}.loc i) =
        some (Gen.{name}.operands i,{width}) := by
      intro i hi
      have ne := (by by_distance : ∀ j : Fin {end}, {live}.loc j.val ≠ {live}.loc {end}) ⟨i,hi⟩
      exact (omitPC_away plan ne).trans (rows i (Nat.lt_trans hi (by decide)))
"""
    if child.calls:
        terms = ""
        for symbol in sorted({s for _, s in child.calls}):
            dep = _camel_name(symbol)
            out += f"""    have row{dep} : Standalone.{dep}.Placed plan := by
      rw [world.common]
      exact Standalone.{dep}.placedIndexed world.placed
"""
            terms += f"""
      (fun i hi => (omitPC_away plan (({live}.childClear_{dep} {end} (by decide)).here i hi)).trans (row{dep} i hi))"""
        out += f"""    obtain ⟨n,b,run,cur,⟨_,lr⟩,log⟩ := {mod}.Sequence.body
      world.k im.good im.det world.code placed{terms}
      actual atActual ready
"""
        size = "n"
    else:
        method = "leafExact" if child.depth else "leafAccess"
        out += f"""    obtain ⟨b,run,cur,⟨_,lr⟩,log⟩ := {mod}.{method}
      (Shared.base Gen.{name}.listing) im.good im.det ({live}.code world.code)
      placed actual atActual ready
"""
        size = str(end)
    return out + f"""    rintro _ _ rfl
    exact ⟨{size},b,run,cur,lr,log⟩
"""


def _utils(byte, zero):
    text = """
private theorem frameApart {p : BitVec 64} {n d : Nat} {P : BitVec 64 → Prop}
    (left : SpanAt P (p - BitVec.ofNat 64 d) d 16) (right : SpanAt P p n 16)
    (off : Nat) (fit : off+32 ≤ n) :
    Apart (p - BitVec.ofNat 64 d) d (p + BitVec.ofNat 64 off) 32 := by
  left
  have lo := left.low
  have hi := right.low
  have eq : p = p - BitVec.ofNat 64 d + BitVec.ofNat 64 d := (BitVec.sub_add_cancel _ _).symm
  have h := congrArg BitVec.toNat eq
  rw [BitVec.toNat_add,BitVec.toNat_ofNat] at h
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

private theorem cutBudget {s : State} {E : Env} {p : BitVec 64} {n : Nat}
    (lr : BitVec 64) (h : ByteBudget E s p n) : ByteBudget (stopAt E lr) s p n :=
  ⟨stackStop.mpr h.toStackBudget,h.byte⟩
"""
    if zero is not None:
        end, = zero.returns
        # Keep the concrete register vector out of the caller's return projection.
        text += f"""
private theorem zeroBody (a : StateSnap) (good : E.Safe) (det : CodeDet E.code)
    (code : Gen.{program().listing('zero')}Blocks.CodeAt E sc) (r : Reads s a.V a.g[0] x) :
    Contract E (Gen.{program().listing('zero')}Blocks.pcAt sc 0) (Gen.{program().listing('zero')}Blocks.pcAt sc {end})
      (atSnap s a) (holds s (Scalar.ZeroSnap.Post a x)) := by
  have post : Scalar.ZeroSnap.Post a x (Scalar.ZeroSnap.out sc a.g a.sp a.fl a.V x) :=
    ⟨Scalar.ZeroSnap.result sc a.g a.sp a.fl a.V x,Scalar.ZeroSnap.regs sc a.g a.sp a.fl a.V x,
      by simp only [Scalar.ZeroSnap.out,Gen.{program().listing('zero')}Blocks.block0_out],
      by simp only [Scalar.ZeroSnap.out,Gen.{program().listing('zero')}Blocks.block0_out]⟩
  exact establish (Scalar.ZeroSnap.contract sc a.g a.sp a.fl a.V x good det code r.lo r.hi) post
"""
    if byte:
        text += """
private theorem byteWindow {s : State} {E : Env} {p : BitVec 64} {P : BitVec 64 → Prop}
    (stores : StoreCoverage E P s)
    (w : ∀ j, j < 32 → WriteOK E s (p + BitVec.ofNat 64 j) 1) :
    SpanAt P p 32 1 ∧
    ∀ off m, off+m ≤ 32 → WriteNormalOK E s (p + BitVec.ofNat 64 off) m := by
  have low : p.toNat + 32 ≤ 2^55 := by
    have a := (w 0 (by decide)).access.low
    have b := (w 31 (by decide)).access.low
    simp only [BitVec.add_zero] at a
    rw [BitVec.toNat_add,BitVec.toNat_ofNat] at b
    omega
  have whole : WriteOK E s p 32 := by
    refine ⟨StoreAccess.ofBytes low (fun j hj => (w j hj).access),?_⟩
    rintro q ⟨j,hj,alias⟩
    exact (w j hj).inW q ⟨0,by decide,by simpa using alias⟩
  refine ⟨stores.span (d := 1) whole (Nat.mod_one _),?_⟩
  intro off m fit
  apply stores.write
  refine ⟨StoreAccess.ofBytes ?_ ?_,fun q hq => whole.inW q (inFoot_sub_window fit hq)⟩
  · rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · intro i hi
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact (w _ (by omega)).access
"""
    return text


def _cut(source, env_code="codeAt"):
    return (source.replace(" E im.good im.det s sc", " (stopAt E resumePC) im.good im.det s sc")
            .replace("im.good im.det", "(stopAt_safe im.good resumePC) (stopAt_det im.det resumePC)")
            .replace("ar.code.mulCode", env_code).replace("ar.code", env_code)
            .replace("sites.high", env_code))


def _project(key, source):
    """Specialize the pre-return proof. Reuse the tracked projections on the recorded return."""
    if key == "importAt":
        return """  let g := t.g.setIfInBounds 30 (pcAt base i + 4#64)
  have g0 : g[0] = t.sp + BitVec.ofNat 64 (8*k) := by simp [g,dst]
  have g1 : g[1] = t.g[1] := by simp [g]
  have off : t.sp + BitVec.ofNat 64 (8*k) + 16#64 = t.sp + BitVec.ofNat 64 (8*(k+2)) := by
    rw [BitVec.add_assoc,show 8*(k+2) = 8*k+16 by omega,BitVec.ofNat_add]
  have cut := cutBudget resumePC stack
  obtain ⟨out,fl,ov,saved,body⟩ := Scalar.CtScFromBytes.ct_sc_from_bytes_contract
    (stopAt E resumePC) (stopAt_safe im.good resumePC) (stopAt_det im.det resumePC) s sc codeAt
    g t.sp none t.V _ _ bs g0 g1 (by simpa [scalarWord] using (src.pair 0 (by decide)))
    (src.pair 16 (by decide)) (cut.write _ _ (by omega)) (cut.align8_at k)
    (by rw [off]; exact cut.write _ _ (by omega)) (by rw [off]; exact cut.align8_at (k+2))
  refine ⟨⟨out,t.sp,none,_⟩,joined.state body,⟨⟨rfl,?_⟩,rfl,ov⟩⟩
  intro j lo hi
  simpa (disch := omega) [g] using saved j.val j.isLt lo
"""
    if key == "zeroCall":
        pc = re.search(r"let v := linked (\(pcAt base \w+\))", source)[1]
        return f"""  let v := linked {pc} t
  have ptr : v.g[0] = t.g[0] := by simp [v,linked]
  have r : Reads s v.V v.g[0] x := by rw [ptr]; exact rd
  have run := zeroBody v (stopAt_safe im.good resumePC) (stopAt_det im.det resumePC) codeAt r
  refine joined.project run ?_
  intro u h
  refine ⟨⟨h.sp,?_⟩,h.mem,h.value⟩
  intro j lo hi
  simpa (disch := omega) [v,linked] using h.regs j lo
"""
    if key in ("highCall", "negateCall"):
        setup = source.split("  obtain ⟨imm,bl⟩")[0]
        setup = _cut(setup).replace("scalarOutput stack", "scalarOutput (cutBudget resumePC stack)")
        post = source.split("  · intro u h\n")[1].split("\n  · ")[0]
        post = post.replace("(u := u)", "(u := {u with fl := none})")
        return setup + "  refine joined.project run ?_\n  intro u h\n  " + dedent(post).replace("\n", "\n  ") + "\n"
    require("  have run := Scalar.callSnap " in source, "unrecognized snapshot call")
    setup = source[source.index("  let g :="):].split("  have run := Scalar.callSnap ")[0]
    tail = source.split("  have run := Scalar.callSnap ")[1].split("\n", 1)[1]
    if key == "invert":
        setup = setup.split("  have ret :")[0] + "  have frame :=" + setup.split("  have frame :=", 1)[1]
        setup = (setup.split(" ret\n")[0].replace("ct_sc_inv_ret_contract ar.code", "ct_sc_inv_contract codeAt")
                 .replace("stk.toStackBudget wr", "(stackStop.mpr stk.toStackBudget) ⟨wr.access,wr.inW⟩")
                 .replace("output frame", "output (cutBudget resumePC frame)")
                 .replace("scalarOutput frame", "scalarOutput (cutBudget resumePC frame)"))
        post = tail[tail.index("  rw [x0] at hz"):]
        post = post.replace("rw [x0] at hz", "have hz := returned\n  rw [x0] at hz")
        return setup + """
  refine joined.run body ?_
  rintro u b ⟨r,T,saved,untouched,h⟩ rp last
  have returned : atState s r t.sp none (Scalar.CtScMul.patchLimbs4 T g[0] (inverse x)) b :=
    ⟨h.1.trans last.walk,rp.gpr.trans h.2.1,rp.sp.trans h.2.2.1,trivial,by
      intro q hq
      rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset,rp.frame q]
      exact h.2.2.2.2 q hq⟩
""" + post + "\n"
    if key == "multiply":
        setup = (setup.replace("⟨r,saved,body⟩ := ct_sc_mul_ret_contract",
                               "⟨r,fl,saved,body⟩ := Scalar.CtScMul.ct_sc_mul_contract")
                 .replace("_ _ _ _ w x y resume (im.low _ small) x0 x1 x2 lr", "_ _ _ x y x0 x1 x2")
                 .replace("SqrNStackOK E", "SqrNStackOK (stopAt E resumePC)")
                 .replace("exact budget.toStackBudget", "exact stackStop.mpr budget.toStackBudget"))
    else:
        setup = setup.split("  have lr ")[0]
    setup = (_cut(setup).replace("output stack", "output (cutBudget resumePC stack)")
             .replace("scalarOutput stack", "scalarOutput (cutBudget resumePC stack)")
             .replace("exact dstByte _ (by omega)", "have w := dstByte (k+j) (by omega)\n      exact ⟨w.access,w.inW⟩"))
    return setup + "  have run := joined.state body\n" + tail + "\n"


def _code(target, key):
    if key == "invert":
        return f"""  have codeAt : Scalar.{target}.Code (stopAt E resumePC) sc sc sc := by
    rw [scalarBase]
    have code := Standalone.{target}.functionalCode im.good im.det world.code clear
    rw [show Shared.base Gen.{program().listing('multiply')}.listing = Shared.base Gen.{target}.listing by by_distance,
        show Shared.base Gen.{program().listing('square_n')}.listing = Shared.base Gen.{target}.listing by by_distance] at code
    exact code
"""
    if key in ("negateCall", "highCall"):
        return f"""  have codeAt : Scalar.CodeAt (stopAt E resumePC) sc Gen.{target}.listing := by
    rw [scalarBase]
    exact clear.lookup world.code
"""
    return f"""  have codeAt : Gen.{target}Blocks.CodeAt (stopAt E resumePC) sc := by
    rw [scalarBase]
    exact clear.code world.code
"""


def _rule(key, spec, parent, plans, scheduled, used, imports):
    token = "theorem " + key + " "
    src, = [s for s in spec.sources.values() if "\n" + token in s]
    decl = token + src.split("\n" + token, 1)[1].split("\n\n", 1)[0]
    head, sep, body = decl.partition(" := by\n")
    require(sep and "(atSnap s t)" in head, "expected a tracked snapshot")
    idx, pcs, symbol = _sites(head, scheduled, used)
    child = plans[symbol]
    target = _camel_name(symbol)
    end, = child.returns
    imports += [parent + "To" + target, target + "Placed", target + "Clear"]
    imports += [_camel_name(s) + "Placed" for s in sorted({c for _, c in child.calls})]
    local = _locals(head)
    sig = _header(head, key, parent, local, child.spec.buffers)
    text = sig + " := by\n" + _branch(parent, target, idx, pcs, end)
    text += _windows(child, decl, local) + _walk(child, end) + _code(target, key)
    text += _project(key, body)
    require("Scalar.callSnap" not in text and "_ret_contract" not in text,
            "unprojected snapshot")
    return text


def emit_scalar_calls(plan, plans, sources):
    """Every scalar BL is supplied by the corresponding tracked caller projection."""
    spec = sources
    name = _camel_name(plan.spec.symbol)
    scheduled = {i: s for i, s in plan.calls if program().is_scalar(s)}
    require(scheduled and plan.spec.frame == 496, "missing nested scalar frame")
    imports = ["BodyEnv", name + "Scope"]
    used = set()
    rules = [_rule(k, spec, name, plans, scheduled, used, imports) for k in spec.methods]
    require(used == scheduled.keys(), "scalar schedule coverage")
    namespace = program().kernel + "." + spec.owner
    modules = [program().kernel + "." + k for k in spec.sources]
    modules += ["CertiFFI.Card.Entry.SnapshotReturn", program().card+".NestedWindows", program().card+".MappedWalk"]
    modules += [program().card+".Standalone."+k for k in dict.fromkeys(imports)]
    code = "/- SPDX-License-Identifier: Apache-2.0 -/\nmodule\n"
    code += "".join("public import " + m + "\n" for m in modules)
    opens = dict.fromkeys(line for src in spec.sources.values()
                          for line in src.rsplit("\nnamespace "+namespace+"\n", 1)[-1].splitlines()
                          if line.startswith("open ") and not line.endswith(" in"))
    code += f"""
@[expose] public noncomputable section
namespace {namespace}
""" + "\n".join(opens) + f"""
open CertiFFI.Card.Entry CertiFFI.Card.Interrupt CertiFFI.Card.Walk IsaWitness.Release.Export.Walk
open {program().card} {program().card}.Standalone
open Gen.{name}RecordedBlocks (Scope)
open KitMem IsaWitness.Std.UserView
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

variable {{E : Env}} {{s : State}} {{v t : StateSnap}} {{base sc : BitVec 64}} {{x y : Limbs4}}
"""
    code += _utils("outputCall" in spec.methods, plans[program().role("zero")] if "zeroCall" in spec.methods else None)
    for src in spec.sources.values():
        for helper in re.findall(r"(?ms)^private theorem (?:slices|scalarResult|output) .*?(?=\n\n)", src):
            code += "\n" + helper + "\n"
    code += "\n" + "\n".join(rules) + f"\nend {namespace}\nend\n"
    return {"ScalarCalls": code}
