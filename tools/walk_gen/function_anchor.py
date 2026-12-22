# SPDX-License-Identifier: Apache-2.0
"""Carry a stack address first materialized between two recorded calls."""
from dataclasses import dataclass

from .encodings import require


@dataclass(frozen=True)
class Anchor:
    pc: int
    reg: int
    offset: int

    def extend(self, saved):
        return {**saved, self.reg: (self.pc, f"stack + {self.offset}#64")}

    def declare(self):
        return f"""
def extended (a : Args) (i : Nat) : Option VA :=
  if i = {self.reg} then some (a.stack + {self.offset}#64) else anchors a i

abbrev Extended (P : VA → Prop) (a : Args) (s₀ s : State) :=
  Persistent.Live P a s₀ (extended a) s

theorem forget {{s : State}} (l : Extended P a s₀ s) : Held P a s₀ s := by
  refine ⟨l.mem,l.sp,l.walk,l.saved,?_⟩
  intro i hi lo x hx
  by_cases same : i = {self.reg}
  · subst i
    exact nomatch hx
  exact l.regs i hi lo x (by simp only [extended,ite_eq_right same,hx])

theorem reg{self.reg} {{s : State}} (l : Extended P a s₀ s) :
    s.regs.gpr[{self.reg}] = a.stack + {self.offset}#64 :=
  l.regs {self.reg} (by decide) (by decide) _ rfl
"""

    def establish(self, block, rows, saved):
        from .function_resume import _preserve
        k = block.idx
        later = _preserve(rows, self.pc+1, block.end, k, saved, self.reg)
        return f"""    by_cases same : i = {self.reg}
    · subst i
      have eq : a.stack + {self.offset}#64 = x := Option.some.inj hx
      rw [← eq]
{later.replace("    ", "      ")}      unfold b{k}_g_{self.pc+1}
      rw [getElem_setIfInBounds_eq' _ (by decide) (by decide), addImm_sp_val, live.sp, BitVec.add_assoc]
      rfl
    simp only [extended, ite_eq_right same] at hx
"""


def discover(plan, rows, saved):
    """Only a GPR initialized from the stable post-allocation SP may be added."""
    anchor = None
    shift = plan.depth - plan.spec.frame
    for block in plan.blocks[1:-1]:
        for pc in range(block.start, block.end):
            row = rows[pc]
            rd = row.word & 31
            if (row.tag == "addImm" and 19 <= rd < 30 and row.fields[:3] == (1, rd, 31)
                    and row.fields[4] == 0):
                require(anchor is None and rd not in saved, "overlapping late stack anchor")
                anchor = Anchor(pc, rd, shift + row.fields[3])
    return anchor
