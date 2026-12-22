# SPDX-License-Identifier: Apache-2.0
"""Discharge a limb induction's reached Children using the linked incoming adapters."""
from .program import program
import re

from .function_entry import _camel_name, require
from .record_limb import _words


# Contract parameters for the EC.MultBudget adapter, keyed by semantic role.
def _contracts():
    table = program().role("table")
    base = f"(Shared.base Gen.{_camel_name(table)}.listing)" if table else None
    return {
        program().role("double"): ("dbl", "(doublePre E)"),
        program().role("add_ge"): ("addGe", "(mixedPre E)"),
        program().role("move"): ("cmov", "(movePre E)"),
        table: ("ts", f"(TableSelectPre E {base} (tableAddress {base}) "
                "ctGTableGeVal 48 (GeCmovPre E 0 (CmovAccess E)))"),
    }


def _interface(plan, rows, plans, limbs):
    """Preserve the field order, including any implicit scalar binders."""
    _, sep, body = limbs.partition("\nstructure Children ")
    header, cut, fields = body.partition(" : Prop where\n")
    require(sep and cut, "missing limb Children")
    fields = fields.partition("\n\n")[0]
    chunks = re.split(r"(?m)^  bl(\d+) ", fields)
    pcs = [pc for pc, _ in plan.calls]
    require(pcs and not chunks[0] and [int(s) for s in chunks[1::2]] == pcs
            and pcs == [i for i, row in enumerate(rows) if row.tag == "bl"],
            "limb call inventory mismatch")
    parent = _camel_name(plan.spec.symbol)
    env = {"plan": "(Indexed.access deck)", "base": f"(Shared.base Gen.{parent}.listing)",
           "E": "E", "data": "data", "s₀": "s₀"}
    for b in plan.spec.buffers:
        if b.reg is not None:
            env[b.name] = f"z.p{b.reg}"
    contracts = _contracts()
    for _, child in plan.calls:
        require(child in plans and child in contracts, "missing limb adapter")
        prefix, pre = contracts[child]
        env[prefix + "Stack"] = str(plans[child].depth)
        env[prefix + "Pre"] = pre
    names = [n for group in re.findall(r"\(([\w ]+) : ", header) for n in group.split()]
    require(names[:5] == ["plan", "E", "data", "s₀", "base"] and all(n in env for n in names),
            "unknown limb parameters")
    return "Children " + " ".join(env[n] for n in names), [_words(s.rstrip(), env) for s in chunks[2::2]]


def _transfers(source):
    """Reuse the pure memory transport lemmas already proved for the induction."""
    out = []
    for name in ("gejMemAt_of_memAgree", "geMemAt_of_memAgree"):
        matches = re.findall(rf"(?ms)^private theorem \w+_{name} (.*?)(?=\n\n)", source)
        require(len(matches) == 1, "missing limb memory lemma")
        out.append(f"private theorem carry_{name} " + matches[0])
    return "\n\n".join(out)


def _bind(field, child, edge, pc):
    # The equality names come from the same helper signatures as the induction.
    regs = re.findall(r"\((\w+) : gprAt s_entry (\d+) = ([^ ]+)", field)
    scalar = {program().role("table"): "idx", program().role("move"): "flag"}.get(child)
    count = len(list(_buffers(child)))
    require([int(i) for _, i, _ in regs] == list(range(count + int(bool(scalar)))),
            "incomplete limb arguments")
    out = ""
    args = ["(by change s_entry.regs.SP_EL0 = _; rw [sp,ready.sp]; bv_omega)"]
    for h, i, addr in regs:
        out += (f"  have x{i} := (gprAt_eq_getElem (s := s_entry) (i := {i}) "
                f"(by decide)).symm.trans {h}\n")
        if int(i) == count:
            args.append(f"(by simpa only [snap,BitVec.extractLsb'_eq_self] using x{i})")
        elif addr.startswith("z."):
            args.append(f"x{i}")
        else:
            args.append(f"(by change s_entry.regs.gpr[{i}] = _; rw [x{i},ready.sp]; bv_omega)")
    if scalar == "idx":
        require("(hidx : idx.toNat < 16)" in field, "missing table domain")
        args.append("hidx")
    suffix = " " + scalar if scalar else ""
    out += f"""  have held := {edge}.bind_{pc} (snap := snap) ready
    (ready.memory.walk sep hW).present{suffix}
    """ + "\n    ".join(args) + """
    s_entry v cur atU bp jump
"""
    for i in range(count):
        out += f"  have d{i} := held.reg{i}.symm.trans (Standalone.arg bp {i} (by decide) x{i})\n"
    return out


def _inputs(child, edge, pc):
    out = ""
    if child in (program().role("move"), program().role("table")):
        extra = " agree" if child == program().role("table") else ""
        out += f"""  have pre := hPre v walked (by
    rw [gprAt_eq_getElem (by decide),Standalone.link bp cur.1]
    exact ⟨_,code _ _ {edge}.continuation_{pc}⟩) bp.sp{extra}
  rw [← d0""" + (",← d1" if not extra else "") + "] at pre\n"
    for i, val, low, kind in _buffers(child):
        if val:
            out += f"""  have m{val} := carry_{kind}MemAt_of_memAgree h{val} agree
    (fun _ h => untagged_of_inRange {low} h)
  rw [← d{i}] at m{val}
"""
    return out


def _buffers(child):
    mixed = child == program().role("add_ge")
    yield 0, "R" if child == program().role("move") else "", "hRLow", "gej"
    if child != program().role("table"):
        yield 1, "A", "haLow" if mixed else "hALow", "gej"
    if mixed:
        yield 2, "B", "hbLow", "ge"


def _invoke(child, edge, pc):
    if child == program().role("table"):
        return f"""Recorded{_camel_name(child)}.sameRun hc linux good det code inside held pre P hP_unt
      (by rw [d0]; exact hP_out) (by rw [bp.sp]; exact hP_scr) atV"""
    move = child == program().role("move")
    laws = "" if move else " compat fermat"
    inputs = "⟨pre,mR,mA⟩" if move else "mA"
    if child == program().role("add_ge"):
        inputs += " mB hCA hCB"
    return f"{edge}.site_{pc} hc{laws} linux good det code rfl held {inputs} atV"


def _protect(child):
    if child == program().role("table"):
        return "    exact (mem q hq).trans (agree q (hP_unt q hq))"
    mixed = child == program().role("add_ge")
    keep = "hq" if mixed else "hq.2"
    low = "hP_unt q hq" if mixed else "hq.1"
    return f"""    have low := {low}
    exact (mem q ⟨low,by rw [d0]; exact hP_r q {keep},
      by rw [bp.sp]; exact hP_scr q {keep}⟩).trans (agree q low)"""


def _site(parent, params, field, child, pc):
    edge = f"Standalone.{parent}.Incoming.{_camel_name(child)}"
    return f"""
private theorem reached_{pc} {params}
    {field} := by
  intro u cur eq
  subst u
  obtain ⟨v,jump,atV,bp,bl⟩ := Recorded.stepBl (P := data) good det
    (code.bl {edge}.bl_{pc}) cur (scope.rows {pc} (by decide)) (by decide)
  let snap : StateSnap := ⟨s_entry.regs.gpr,s_entry.regs.SP_EL0,none,el0ReadByte? (seeReset s_entry)⟩
  have atU : atSnap s₀ snap s_entry := atState_of_walk hW
{_bind(field, child, edge, pc)}  have agree : MemAgreeOn Untagged s_entry v := by
    intro q _
    rw [bp.frame,el0ReadByte_seeReset]
  have walked := hW.trans jump.walk
{_inputs(child, edge, pc)}  obtain ⟨n,t,run,exit,⟨_,value,saved,mem⟩,log⟩ :=
    {_invoke(child, edge, pc)}
  refine ⟨1+n,t,⟨jump.append run,bl.append log⟩,exit,walked.trans run.walk,
    ?_,saved.2.trans bp.sp,?_,?_⟩
  · rw [← d0]
    exact value
  · intro i lo hi
    rw [saved.1 i lo (by omega),gprAt_eq_getElem (by omega),gprAt_eq_getElem (by omega),
        bp.gpr,Vector.getElem_set_ne (by omega)] <;> omega
  · intro q hq
{_protect(child)}
"""


def emit_limb_calls(plan, rows, spec, plans, limbs):
    """Use the parent's actual data predicate and the same indexed plan through return."""
    parent = _camel_name(plan.spec.symbol)
    result, fields = _interface(plan, rows, plans, limbs)
    ns = f"{program().kernel}.EC.Recorded{parent}"
    header = limbs.partition("\nstructure Windows ")[0]
    require(header.count("namespace " + ns + "\n") == 1, "wrong limb parent")
    imports = [parent + "Limbs", parent + "Live"]
    for child in sorted({sym for _, sym in plan.calls}):
        if child == program().role("table"):
            imports.extend([parent + "To" + _camel_name(child), _camel_name(child) + "DirectEntry"])
        else:
            imports.append(parent + "Resume" + _camel_name(child))
    modules = [program().kernel + ".EC.Addresses", program().card + ".MappedWalk"]
    modules.extend(program().card + ".Standalone." + item for item in imports)
    intro = "\n".join("public import " + m for m in modules)
    text = header.partition("public import")[0] + intro + "\n\n@[expose]" + header.split("@[expose]", 1)[1]
    text += f"""open {program().card} {program().card}.Standalone

{_transfers(spec.source)}
"""
    args = f"""{{E : Env}} {{deck : CT0Route.Context}} {{data : VA → Prop}}
    {{s₀ : State}} {{z : Standalone.{parent}.Args}} [FL : FieldLaw Fp]
    (compat : FpCompat FL) (fermat : FermatP) (hc : deck.base = Shared.base)
    (linux : LinuxK) (good : E.Safe) (det : CodeDet E.code) (code : LinkedCode E)
    (inside : ∀ q, E.writes q → data q) (ready : Standalone.{parent}.Ready E data z s₀)"""
    sep = "IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s₀)"
    scope = f"Scope (Indexed.access deck) E data s₀ (Shared.base Gen.{parent}.listing)"
    params = args + f"\n    (sep : {sep})\n    (scope : {scope})"
    terms = []
    for (pc, child), field in zip(plan.calls, fields, strict=True):
        text += _site(parent, params, field, child, pc)
        terms.append(f"reached_{pc} compat fermat hc linux good det code inside ready sep scope")
    text += f"""
theorem childrenIndexed {args}
    (start : At E (Standalone.{parent}.Live.loc 0) s₀) :
    {result} := by
  have sep : {sep} := by
    obtain ⟨_,_,_,cur⟩ := start
    exact cur.sep
  have scope : {scope} :=
    Scope.ofIndexed hc ⟨inside,ready.memory.low,ready.memory.normal⟩ rfl
  exact ⟨""" + ",\n    ".join(terms) + f"""⟩

end {ns}
end
"""
    return {"LimbCalls": text}
