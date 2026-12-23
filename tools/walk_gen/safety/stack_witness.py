# SPDX-License-Identifier: Apache-2.0
"""Private scratch for concrete linked scalar and read-only examples."""
from dataclasses import dataclass

from ..encodings import require


_PAGE = 4096


@dataclass(frozen=True)
class Stack:
    """Map the largest frame once, granting only the live suffix per entry."""

    sp: int
    size: int
    data: int
    stop: int

    def _base(self, depth):
        require(type(depth) is int and 0 <= depth <= self.size and depth % 16 == 0,
                "frame must be 16-byte aligned and fit the shared stack")
        return self.sp - depth

    def shared(self):
        """Follow the image payload with the shared map and translation checks."""
        first = self.sp - self.size
        pages = self.sp // _PAGE - first // _PAGE
        separate = ""
        if self.data:
            separate = f"""
theorem separated : ∀ pc ∈ sites, pc + 4 ≤ {self.data} ∨ {self.data} + 8 ≤ pc := by
  have ok : (sites.all fun i => decide (i + 4 ≤ {self.data} ∨ {self.data} + 8 ≤ i)) = true := by
    decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
"""
        return f"""def mapping := Platform.Linked.mappingFor sites {self.data}
  (List.range' {first // _PAGE} {pages})
abbrev stopPC := {self.stop:#x}#64

theorem checked : Platform.Linked.valid mapping page sites stopPC = true := by decide +kernel

theorem stackWritable : mapping.outputOK {first} {self.size} = true := by decide +kernel
{separate}"""

    def env(self, depth):
        """Place before the entry definitions in the function's namespace."""
        base = self._base(depth)
        separate = ""
        if self.data:
            separate = f"""
theorem stackSeparated : {self.data} + 8 ≤ {base} ∨ {self.sp} ≤ {self.data} := by decide
"""
        return f"""abbrev machine := Platform.Linked.outputEnv page sites stopPC {base} {depth}

theorem machineSafe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ {base} ∨ {base} + {depth} ≤ i)) = true := by
    decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok

theorem stopLow : machine.ret.toNat < 2^55 := by decide +kernel
{separate}"""

    def grant(self, pc, depth, array=False):
        """Place after the entry definitions, with SP set to self.sp."""
        base = self._base(depth)
        binder, arg, s = (" (n : Nat)", " n", "(start n)") if array else ("", "", "start")
        return f"""theorem stackEntry{binder} : {depth} ≤ {s}.regs.SP_EL0.toNat ∧
    {s}.regs.SP_EL0.toNat ≤ 2^55 ∧ {s}.regs.SP_EL0.toNat % 16 = 0 := by
  change {depth} ≤ {self.sp} ∧ {self.sp} ≤ 2^55 ∧ {self.sp} % 16 = 0
  decide

theorem stackByteGrant{binder} : ByteBudget machine {s}
    ({s}.regs.SP_EL0 - BitVec.ofNat 64 {depth}) {depth} :=
  Platform.Linked.byteBudget (d := args{arg}) {pc}#64 stackWritable {base} {depth}
    (by decide) (by decide) (by decide +kernel) rfl

theorem stackGrant{binder} : StackBudget machine {s}
    ({s}.regs.SP_EL0 - BitVec.ofNat 64 {depth}) {depth} :=
  (stackByteGrant{arg}).toStackBudget
"""


def place(sites, data, stop, size):
    """Find a consecutive run of low pages outside text, input and return PC."""
    from .witnesses import VA_LIMIT

    require(type(size) is int and size > 0 and size % 16 == 0,
            "shared stack size must be a positive multiple of 16 bytes")
    busy = {pc // _PAGE for pc in sites}
    busy.update((data // _PAGE, (data + 7) // _PAGE, stop // _PAGE))
    pages = (size + _PAGE - 1) // _PAGE
    first = 1
    for page in sorted(busy):
        if first + pages <= page:
            break
        first = max(first, page + 1)
    sp = (first + pages) * _PAGE
    require(sp <= VA_LIMIT, "no private stack span in the 48-bit witness address space")
    return Stack(sp, size, data, stop)
