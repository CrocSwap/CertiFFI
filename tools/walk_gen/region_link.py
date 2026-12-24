# SPDX-License-Identifier: Apache-2.0
"""Reuse a serial region's proof as checked source, with recorded edges.

The caller supplies a tracked functional module and a tracked window binding
module. No path is read here. Only the contract proof and its local private
lemmas are reproduced. Every lifted edge must typecheck in Lean against the
original snapshots and the same placement. Unknown shapes are rejected.
"""
from .program import program
import re

from .ct0 import _camel_name
from .encodings import require


def _end(text, start):
    depth = 0
    for i in range(start, len(text)):
        depth += (text[i] == "(") - (text[i] == ")")
        if not depth:
            return i
    raise ValueError("unterminated block application")


def _return_link(source, owner, name, index):
    header, sep, body = source.partition("\ntheorem returns ")
    require(sep and re.findall(r"^namespace ([.\w]+)$", header, re.M) == [owner],
            "unexpected return namespace")
    body = re.split(r"\n(?:theorem |end )", body, maxsplit=1)[0].rstrip()
    args, sep, result = body.partition(" :\n    Contract E ")
    require(sep and " (resume : E.code c.init.g[30] w)" in args and
            not re.search(r"^[^ \n]", body.partition("\n")[2], re.M), "unexpected return signature")
    old = "Contract.seq (contract im hr) (returnThroughLR im.good im.det"
    require(result.count(old) == 1 and not any(x in result for x in ("--", "/-", '"', '`')),
            "expected snapshot return")
    new = f"""RecordedContract.seq (recorded_contract im hr win
    (fun i hi => placed i (Nat.lt_trans hi (by decide))) positive)
    (RecordedContract.returnThroughLR im.good im.det (placed {index} (by decide))"""
    return f"""
theorem recorded_returns {{plan : AccessPlan}} {{P : BitVec 64 → Prop}} {{w : BitVec 32}}
    {args}
    (win : RegionWindows E P c)
    (placed : ∀ i < Gen.{name}.count, plan (pcAt base i) =
      some (Gen.{name}.operands i, width{name} i))
    (positive : ∀ i < Gen.{name}.count, 0 < width{name} i) :
    RecordedContract plan E P {result.replace(old, new)}
"""


def emit_region_link(plan, source, functional, windows, covered, *, returns=None):
    name = _camel_name(plan.spec.symbol)
    require(all(re.fullmatch(r"[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*", mod)
                for mod in (functional, windows)), "invalid module")
    ns = program().function + ".CTKernel"
    header, token, proof = source.partition("\ntheorem contract ")
    require(token and source.count(token) == 1, "one contract expected")
    namespaces = re.findall(r"^namespace ([.\w]+)$", header, re.M)
    require(len(namespaces) == 1 and namespaces[0].startswith(ns + "."), "namespace mismatch")
    owner = namespaces[0]
    proof, sep, tail = proof.partition("\nend " + owner)
    require(sep and tail.strip() == "end" and
            not re.search(r"^[^ \n]", proof.partition("\n")[2], re.M), "unexpected additional declarations")
    head, cut, conclusion = proof.partition(" :\n    Contract E ")
    require(cut and " := by\n" in conclusion, "expected functional proof")
    require(not any(tok in conclusion for tok in ("--", "/-", '"', '`')),
            "unexpected syntax in region proof")
    region = f"Gen.{name}Region.region_contract"
    require(conclusion.count(region) == 1, "expected generated region")
    conclusion = conclusion.replace(region, f"Gen.{name}RecordedRegion.region_contract")
    conclusion = re.sub(r"\b(establish|fromHolds)\b", r"RecordedContract.\1", conclusion)
    expected = set()
    for b in plan.blocks:
        require(b.kind in ("fall", "cbz", "condBranch") and
                b.end - b.start > int(b.kind != "fall"), "unsupported block")
        for suffix in (("",) if b.kind == "fall" else ("_taken", "_fall")):
            expected.add(f"block{b.idx}{suffix}")
    require(set(covered) <= {b.idx for b in plan.blocks}, "unknown coverage")
    calls = list(re.finditer(r"\((block(\d+)(?:_taken|_fall)?) E ", conclusion))
    require(expected and {m[1] for m in calls} == expected, "block inventory mismatch")
    for m in reversed(calls):
        end = _end(conclusion, m.start())
        k = int(m[2])
        binding = f" (by apply win.cover{k} <;> first | assumption | omega)" if k in covered else ""
        conclusion = (conclusion[:m.start()+1] + f"Gen.{name}RecordedBlocks." +
                      conclusion[m.start()+1:end] + f" width{name} placed positive" +
                      binding + conclusion[end:])
    require(not re.search(r"(?<!\.)\bblock\d+\b|\bContract\b", conclusion), "unlifted edge")
    context = "\n".join(line for line in header.splitlines()
                        if line.startswith(("open ", "variable ", "set_option ")))
    local = "\n".join(re.findall(r"^private theorem [^\n]+(?:\n +[^\n]+)*", header, re.M))
    imports = [functional, windows, f"{ns}.Gen.{name}RecordedRegion",
               f"{program().card}.Standalone.{name}IndexedRows"]
    imports.extend(f"{ns}.Gen.{name}RecordedBlock{b.idx}" for b in plan.blocks)
    extra = "" if returns is None else _return_link(returns, owner, name, plan.returns[0])
    return ("/- SPDX-License-Identifier: Apache-2.0 -/\nmodule\n" +
            "".join(f"public import {mod}\n" for mod in imports) + f"""
@[expose] public noncomputable section
namespace {owner}
{context}
open CertiFFI.Card.Entry {program().card}.Standalone.Indexed

{local}

theorem recorded_contract {{plan : AccessPlan}} {{P : BitVec 64 → Prop}}
    {head}
    (win : RegionWindows E P c)
    (placed : ∀ i < {plan.returns[0]}, plan (pcAt base i) =
      some (Gen.{name}.operands i, width{name} i))
    (positive : ∀ i < Gen.{name}.count, 0 < width{name} i) :
    RecordedContract plan E P {conclusion.strip()}
{extra}
end {owner}
end
""")

def emit_placed_region(plan, owner, *, deck, child=None, nested_frame=None, kernel=False):
    """Specialize a snapshot return to the common plan at linked text bases."""
    from .indexed_deck import _header, _end as indexed_end
    from .region_scope import placed_rows
    require(re.fullmatch(r"Indexed[A-Za-z0-9]*Deck", deck) and
            re.fullmatch(r"[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*", owner), "invalid region placement")
    name = _camel_name(plan.spec.symbol)
    listing = f"Gen.{name}.listing"
    placed = _header(program().card + ".Standalone." + name + "Link", program().card + ".Standalone." + deck) + f"""
open CT0Route CertiFFI.Card.Entry Gen.{name}Blocks

theorem placed{name} {{ctx : Context}} (hc : ctx.base = Shared.base) :
    ∀ i < Gen.{name}.count, access ctx (pcAt (Shared.base {listing}) i) =
      some (Gen.{name}.operands i, width{name} i) := by
{placed_rows(name)}

theorem positive{name} : ∀ i < Gen.{name}.count, 0 < width{name} i := by
  have check : (List.range Gen.{name}.count).all
      (fun i => decide (0 < width{name} i)) = true := by decide +kernel
  exact fun i hi => of_decide_eq_true (List.all_eq_true.mp check i (List.mem_range.mpr hi))

"""
    if nested_frame is not None:
        reserve = plan.depth - plan.spec.frame
        require(0 < nested_frame <= reserve and len(plan.returns) == 1 and plan.calls,
                "missing nested frame or return")
        j = plan.returns[0]
        param = " (kernel : OSWitness.Linux.LinuxK)" if kernel else ""
        arg = " kernel" if kernel else ""
        return placed + f"""open {owner} in
theorem returned{name} {{ctx : Context}} {{E : Env}} {{P : BitVec 64 → Prop}}
    {{c : {owner}.Call}} {{w : BitVec 32}} (hc : ctx.base = Shared.base)
    (im : {owner}.Image E (Shared.base {listing}))
    (hr : {owner}.Requirements E (Shared.base {listing}) c)
    (resume : E.code c.init.g[30] w) (low : c.init.g[30].toNat < 2 ^ 55)
    (ret : E.code (pcAt (Shared.base {listing}) {j}) (Gen.{name}.words {j}))
    (code : LinkedCode E) (stores : StoreCoverage E P c.s₀)
    (budget : ByteBudget E c.s₀ (c.sp - {reserve}#64) {nested_frame}) (a : {name}.Args){param} :
    RecordedContract (access ctx) E P (pcAt (Shared.base {listing}) 0) c.init.g[30]
      (fun s => {name}.Ready E P a s ∧ atSnap c.s₀ c.init s) (holds c.s₀ ({owner}.Post c)) := by
  rintro s start ⟨ready,snap⟩
  obtain ⟨_,_,cur⟩ := start.2
  let r : World (access ctx) E P (Shared.base {listing}) c :=
    ⟨⟨stores,placed{name} hc⟩,(by same_base),code,ctx,hc,rfl,a,s,ready,cur.sep,snap,budget⟩
  obtain ⟨n,t,run,exit,⟨v,post,h⟩,log⟩ :=
    recorded_returns r im hr{arg} ret resume low s start ⟨.refl _,snap.2⟩
  exact ⟨n,t,run,exit,⟨v,post,snap.1.trans h.1,h.2⟩,log⟩
""" + indexed_end()
    if child is None:
        witness = "    (win : RegionWindows E P c)"
        term = f"recorded_returns im hr resume low win (placed{name} hc) positive{name}"
    else:
        require({s for _, s in plan.calls} == {child} and len(plan.returns) == 1,
                "expected one child symbol and one return")
        c = _camel_name(child)
        j = plan.returns[0]
        n = plan.depth - plan.spec.frame
        witness = f"""    (ret : E.code (pcAt (Shared.base {listing}) {j}) (Gen.{name}.words {j}))
    (code : LinkedCode E) (stores : StoreCoverage E P c.s₀)
    {{a : {name}.Args}} {{parent : State}} (ready : {name}.Ready E P a parent)
    (snap : atSnap c.s₀ c.init parent)
    (budget : ByteBudget E c.s₀ ({owner}.stack c.init - {n}#64) {n})"""
        term = f"""recorded_returns ⟨⟨stores,placed{name} hc⟩,rfl,code,
    (by rw [show Shared.base Gen.{name}.listing = Shared.base Gen.{c}.listing by same_base]; exact placed{c} hc),
    a,parent,ready,snap,budget⟩ im hr ret resume low"""
    return placed + f"""open {owner} in
theorem returned{name} {{ctx : Context}} {{E : Env}} {{P : BitVec 64 → Prop}}
    {{c : {owner}.Call}} {{w : BitVec 32}} (hc : ctx.base = Shared.base)
    (im : {owner}.Image E (Shared.base {listing}))
    (hr : {owner}.Requirements E (Shared.base {listing}) c)
    (resume : E.code c.init.g[30] w) (low : c.init.g[30].toNat < 2 ^ 55)
{witness} :
    RecordedContract (access ctx) E P (pcAt (Shared.base {listing}) 0) c.init.g[30]
      (atSnap c.s₀ c.init) (holds c.s₀ ({owner}.Post c)) :=
  {term}
""" + indexed_end()
