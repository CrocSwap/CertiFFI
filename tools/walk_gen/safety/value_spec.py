# SPDX-License-Identifier: Apache-2.0
"""ABI, read grant and reached head for a value-dependent loop."""
from . import typed_spec
from .value_trace import var
from .value_visit import product


class Interface:
    def __init__(self, em):
        self.em = em
        self.binders = " ".join(f"({n} : {t})" for n, t in em.inputs)
        self.args = " ".join(n for n, _ in em.inputs)
        self.values = [f"v{i}" for i in range(len(em.abi.values))]
        self.state = product(self.values)
        self.domain = " → ".join([t for _, t in em.inputs] + ["BitVec 64"])
        self.shape = []
        self.grants = {}
        self.array = None
        self.ptr = None
        self.scope = "(fun _ => False)"
        self.inputs = {}
        for (label, bits, reg, length), (name, _) in zip(em.abi.arguments, em.inputs, strict=True):
            if length is not None:
                self.shape.append(f".ro {bits} {reg} (.length {length})")
                self.array = typed_spec.Interface(reg, em.abi.result, length, width=bits//8)
                self.ptr = f"s.regs.gpr[{reg}]"
                self.scope = f"(dataScope s {name})"
                self.grants["inp"] = f"Input s {name}"
                self.inputs[var(label)] = (64, self.ptr)
                self.inputs[var(label + ".length")] = (64, f"BitVec.ofNat 64 {name}.length")
            else:
                self.shape.append(f".scalar {bits} {reg}")
                self.grants[f"arg{reg}"] = self.rel(f"s.regs.gpr[{reg}]", bits, name)
                self.inputs[var(label)] = (bits, name)
        self.assumptions = " ".join(f"({n} : {t})" for n, t in self.grants.items())

    @staticmethod
    def rel(lhs, bits, rhs):
        return f"{lhs} = {rhs}" if bits == 64 else f"BitVec.setWidth {bits} {lhs} = {rhs}"

    def stable(self, r, g):
        init = self.em.plan.entry.get(r)
        bits, term = self.inputs[init] if init in self.inputs else (64, f"BitVec.ofNat 64 {self.em.term(init)}")
        return self.rel(f"{g}[{r}]", bits, term)

    def emit(self):
        em = self.em
        keep = typed_spec.preserve_from(em.program.rows)
        sk = em.program.skeleton
        regs = [f"g[{r}].toNat = {v}" for r, v in zip(sk.carried, self.values, strict=True)]
        regs.extend(self.stable(r, "g") for r in sk.stable)
        head = " ∧\n    ".join(regs)
        array = typed_spec._array_input(self.array) if self.array else ""
        params = " → ".join([*self.grants.values(), "E.ret.toNat < 2^55"])
        return f"""def abi : Certify.ValueShape := ⟨[{', '.join(self.shape)}], {em.abi.result}, 0⟩

{array}
def Same (s : State) (g : Vector (BitVec 64) 31) : Prop :=
  ∀ j (hj : j < 31), {keep} ≤ j → g[j] = s.regs.gpr[j]

def Head (s : State) {self.binders} (v : Values) (u : State) : Prop :=
  let {self.state} := v
  ∃ g : Vector (BitVec 64) 31, atState s g s.regs.SP_EL0 none (initial s).V u ∧
    Same s g ∧ {head}

def Done (s : State) (y : Nat) (u : State) : Prop :=
  ∃ g : Vector (BitVec 64) 31, atState s g s.regs.SP_EL0 none (initial s).V u ∧
    Same s g ∧ g[{em.abi.result}].toNat = y

def Spec (img : Image) (shape : Certify.ValueShape) (f : {self.domain}) : Prop :=
  shape = abi ∧ ∀ (plan : AccessPlan) (E : Env) (s : State) {self.binders},
    Loaded img plan E → E.Safe → CodeDet E.code → At E (site img 0) s →
    {params} → s.regs.gpr[30] = E.ret →
    ∃ n dst, Run E n s dst ∧ Recorded plan E {self.scope} n s dst ∧
      dst.regs._PC = E.ret ∧ Done s (f {self.args}).toNat dst
"""
