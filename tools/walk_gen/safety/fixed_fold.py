# SPDX-License-Identifier: Apache-2.0
"""Fixed in-place word arrays with a decoded straight-line store footprint."""
from dataclasses import dataclass
from textwrap import indent

from . import fixed_memory
from .compose_listing import emit as listing
from .scalar import operation

from .compose import compose
from .loop_skeleton import Unsupported
from .transfer import memory


@dataclass(frozen=True)
class Fixed:
    target: int
    width: int
    count: int


@dataclass(frozen=True)
class Plan:
    program: object
    interface: Fixed
    # Each final lane records the exact store site and register in memory order.
    stores: tuple


def analyze(p, a):
    if not (0 <= a.target < 8 and a.width in (4, 8) and 0 < a.count):
        raise Unsupported("expected a fixed word array in an argument register")
    if p != compose(p.rows, inputs=p.inputs) or p.skeleton or len(p.paths) != 1:
        raise Unsupported("expected a current straight-line path")
    path, = p.paths
    if not path.returns or path.words != tuple(range(len(p.rows))):
        raise Unsupported("expected the complete path through return")
    if not p.writes <= set(range(18)) - {a.target}:
        raise Unsupported("fixed update needs an unchanged base and preserved registers")
    loaded, stores = set(), {}
    for i, row in enumerate(p.rows):
        transfer = memory(row)
        if transfer is None:
            continue
        rn, width, regs, off, wb = transfer
        if (rn != a.target or width != a.width or off is None or wb is not None or
                off < 0 or off % width or off + width * len(regs) > a.count * width):
            raise Unsupported(f"outside fixed word span at {i}")
        if row.tag not in ("ldrU", "strU", "ldp", "stp") or 31 in regs:
            raise Unsupported(f"unsupported fixed transfer at {i}")
        for k, reg in enumerate(regs):
            lane = off // width + k
            if row.tag.startswith("ld"):
                if stores:
                    raise Unsupported(f"read after store needs a live view at {i}")
                loaded.add(lane)
            else:
                if lane in stores:
                    raise Unsupported(f"duplicate output lane {lane} at {i}")
                stores[lane] = i, reg
    if len(loaded) != a.count or len(stores) != a.count:
        raise Unsupported("incomplete fixed word footprint")
    return Plan(p, a, tuple(stores[k] for k in range(a.count)))


def _body(plan):
    p, a = plan.program, plan.interface
    if a.width != 4 or a.count != 4:
        raise Unsupported("expected four 32-bit words")
    path, = p.paths
    steps = {st.word: st for block in p.blocks for st in block.steps}
    names, args, prev = ["origin"], [], "t"
    proof = ["let t := initial s", "have origin : t.g = s.regs.gpr := rfl",
             "have frameStart : Effect (initial s).V t.V (ptr s) 16 := fun _ _ => rfl"]
    frame = "frameStart"
    model, values, out, stores = [], {}, {}, []
    for j in path.words[:path.before_ret]:
        step, row, nxt = steps[j], p.rows[j], f"v{j}"
        simp = ", ".join(names)
        if step.access:
            facts, data, addr = fixed_memory.transfer(step, prev, simp)
            proof += facts
            args.extend(data)
            _, width, regs, off, _ = step.access
        proof.append(f"let {nxt} := path0.after{j} img t {' '.join(args)}")
        if step.access and data:
            rhs = f"{prev}.g"
            for k, r in enumerate(regs):
                name = data[k]
                model.append(f"let {name} := lane xs {off//width + k}")
                values[r] = f"({name}.setWidth 64)"
                rhs = f"({rhs}.setIfInBounds {r} {values[r]})"
            proof.append(f"have eq{j} : {nxt}.g = {rhs} := rfl")
        elif step.access:
            if any(r not in values for r in regs):
                raise Unsupported(f"missing store data at {j}")
            facts, operands = fixed_memory.store(step, prev, nxt, addr, values, simp, frame)
            proof += facts
            frame = f"frame{j}"
            stores.append((j, off, len(regs)*width))
            for k, expr in enumerate(operands):
                out[off//width + k] = expr
        else:
            if row.tag not in ("addShift", "eorShift", "extr") or len(step.writes) != 1:
                raise Unsupported(f"missing fixed word rule at {j} {row.tag}")
            rd, = step.writes
            if not step.reads <= values.keys():
                raise Unsupported(f"unknown arithmetic input at {j}")
            g = f"{prev}.g"
            # Prove the instruction equation before substituting the path snapshot.
            # Reducing the entire preceding register history here is exponential.
            expr, lemma = operation(j, row, "regs", values)
            raw, _ = operation(j, row, "regs", {r: f"regs[{r}]" for r in step.reads})
            model.append(f"let z{j} : BitVec 64 := {expr}")
            proof.append(model[-1])
            for r in sorted(step.reads):
                proof.append(f"have arg{j}_{r} : {g}[{r}] = {values[r]} := by simp [{simp}]")
            proof += [f"have eq{j} : {nxt}.g = {g}.setIfInBounds {rd} z{j} := by",
                      f"  have localStep := fun (regs : Vector (BitVec 64) 31) =>",
                      f"    Eq.trans ({lemma}) (Eq.refl ({raw}))",
                      f"  have h := localStep {g}"]
            proof += [f"  rw [arg{j}_{r}] at h" for r in sorted(step.reads)]
            proof.append(f"  exact congrArg (fun z => {g}.setIfInBounds {rd} z) h")
            values[rd] = f"z{j}"
        names.append(f"eq{j}")
        prev = nxt
    model.append("[" + ", ".join(out[i] for i in range(a.count)) + "]")
    keep = ", ".join(names + [f"show {r} ≠ j by omega" for r in sorted(p.writes)])
    actual = " ".join(p.arguments(path))
    proof += [f"have saved : Same s {prev}.g := by",
              "  intro j hj high", f"  simp [{keep}]",
              f"have finalWords : Words {prev}.V (ptr s) 4 (model xs) := by",
              "  intro i hi", "  change i < 4 at hi",
              "  have cases4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega",
              "  rcases cases4 with rfl | rfl | rfl | rfl"]
    for k, (site, _) in enumerate(plan.stores):
        term = f"lane{4*k}"
        for later, base, size in stores:
            if later > site:
                term = (f"(Versions.View.carry {term} (effect{later}.1.keep "
                        f"(Versions.Apart.offset (base := ptr s) {base} {size} {4*k} 4 (by decide))))")
        proof.append(f"  · exact {term}")
    proof += [f"refine path0.finish l good det s (scope s) t {actual} (Run.refl E s) ?_ entry",
              "  ⟨.refl _, rfl, rfl, trivial, fun _ _ => rfl⟩ low lr (saved 30 (by decide) (by decide)) ?_",
              "· exact ⟨SysRun.refl E s,fun _ k => ⟨[],[k],[],.nil _ _,rfl,fun _ mem => by cases mem⟩⟩",
              "· intro dst h", f"  exact ⟨{prev}.g,{prev}.V,⟨h.1,h.2.1,h.2.2.1,trivial,h.2.2.2.2⟩,",
              f"    saved,rfl,finalWords,{frame}⟩"]
    return indent("\n".join(model), "  "), indent("\n".join(proof), "  ")


def _proof(plan, image):
    model, proof = _body(plan)
    count = plan.program.paths[0].cost
    return fixed_memory.types(plan.interface) + f"""
theorem rotateLeft32 (x : BitVec 32) (n : Nat) :
    x.rotateLeft n = x.rotateRight (32 - n % 32) := by
  unfold BitVec.rotateLeft BitVec.rotateRight BitVec.rotateLeftAux BitVec.rotateRightAux
  by_cases h : n % 32 = 0
  · simp [h]
    rw [BitVec.ushiftRight_eq_zero (by decide), BitVec.or_zero]
  rw [Nat.mod_eq_of_lt (show 32 - n % 32 < 32 by omega),
      show 32 - (32 - n % 32) = n % 32 by omega, BitVec.or_comm]

def model (xs : Request) : Request :=
{model}

theorem prove (img : {image}) {{plan : AccessPlan}} {{E : Env}} {{s : State}} {{xs : Request}}
    (l : Loaded img plan E) (good : E.Safe) (det : CodeDet E.code) (entry : At E (site img 0) s)
    (inp : Input E s xs) (low : E.ret.toNat < 2^55) (lr : s.regs.gpr[30] = E.ret) :
    ∃ dst, Run E {count} s dst ∧ Recorded plan E (scope s) {count} s dst ∧
      dst.regs._PC = E.ret ∧ Done s (model xs) dst := by
{proof}
"""


def emit(plan, namespace):
    source = listing(plan.program, namespace, finish=True)
    imports = """import CertiFFI.Card.Entry.CallSafety.StoreListWords
import CertiFFI.Card.Entry.CallSafety.LoopScalar
import CertiFFI.Card.Entry.CallSafety.LoopBitfield
import CertiFFI.Card.Rules.Release.Export.KitStpW
"""
    text = _proof(plan, "BitVec 64")
    return imports + source.removesuffix(f"end {namespace}\nend\n") + text + f"end {namespace}\nend\n"


def emit_reduction(plan, lean_abi):
    a = plan.interface
    abi = f"⟨[.rw 32 {a.target} (.fixed 4)], .void, .single, 0⟩"
    if "".join(lean_abi.split()) != "".join(abi.split()):
        raise Unsupported("expected four writable 32-bit words and a void result")
    if plan != analyze(plan.program, a):
        raise Unsupported("stale fixed array plan")
    count = plan.program.paths[0].cost
    return f"""namespace FixedLoop
{_proof(plan, "Image")}
end FixedLoop

def abi : Certify.WriteShape := {abi}

def Spec (img : Image) (shape : Certify.WriteShape) (f : FixedLoop.Request → FixedLoop.Request) : Prop :=
  shape = abi ∧ ∀ (plan : AccessPlan) (E : Env) (s : State) (xs : FixedLoop.Request),
    Loaded img plan E → E.Safe → CodeDet E.code → At E (site img 0) s →
    FixedLoop.Input E s xs → E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret →
    ∃ dst, Run E {count} s dst ∧ Recorded plan E (FixedLoop.scope s) {count} s dst ∧
      dst.regs._PC = E.ret ∧ FixedLoop.Done s (f xs) dst

theorem prove (img : Image) (shape : Certify.WriteShape) (f : FixedLoop.Request → FixedLoop.Request)
    (fit : shape = abi) (value : ∀ xs : FixedLoop.Request, xs.length = 4 → FixedLoop.model xs = f xs) :
    Spec img shape f := by
  refine ⟨fit, ?_⟩
  intro plan E s xs l good det entry inp low lr
  rw [← value xs inp.len]
  exact FixedLoop.prove img l good det entry inp low lr
"""
