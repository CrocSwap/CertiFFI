# SPDX-License-Identifier: Apache-2.0
"""Carry the original entry's saved slots through successive child calls."""
from .program import program
from .function_entry import lean_header, _camel_name, active, pointers, require
from .function_spills import schedule


def child_windows(plan, child, regs, slots):
    """All writable operands, then the actual child stack (not the reservation).

    Each window uses an offset in the parent's stack or argument. A candidate
    origin is not evidence: the Lean frame premise is at those exact addresses.
    """
    own = plan.depth - plan.spec.frame
    require(regs.get(31) == (None, own), "child at a different SP")
    require(0 <= child.depth <= own, "child exceeds stack reservation")
    parent = {b.reg: b for b in active(plan.spec) if b.reg is not None}
    windows = []
    for b in active(child.spec):
        if not b.writable:
            continue
        require(b.reg in regs and type(b.size) is int, "unknown writable window")
        src, off = regs[b.reg]
        require(type(off) is int and off >= 0, "invalid writable offset")
        if src is None:
            require(own <= off and off+b.size <= plan.depth, "write outside caller frame")
            require(all(off+b.size <= own+x or own+x+w <= off for x,w in slots),
                    "child write overlaps spill")
        else:
            arg = parent.get(src)
            require(arg and arg.writable and arg.active == "True" and
                    type(arg.size) is int and off+b.size <= arg.size, "unproven parent window")
        windows.append((src, off, b.size))
    return tuple(windows + [(None, own-child.depth, child.depth)])


def emit_persistence(plan, plans, rows, fields):
    """Deduplicate by actual write footprint, retaining one name per decoded BL."""
    name = _camel_name(plan.spec.symbol)
    own = plan.depth - plan.spec.frame
    stores, saves, _, _ = schedule(plan, rows, fields)
    slots = [stores[j] for j in saves]
    groups = {}
    for pc, symbol in plan.calls:
        regs = pointers(plan.spec, rows, pc, plan.depth)
        windows = child_windows(plan, plans[symbol], regs, slots)
        groups.setdefault(windows, []).append(pc)
    require(groups, "expected a caller")
    ns = f"{program().card}.Standalone.{name}.Persistent"
    imports = [f"{program().card}.Standalone.{name}Spills", f"{program().card}.Standalone.{name}Calls",
               f"{program().card}.PlacementFacts"]
    text = lean_header().replace(f"{program().card}.WindowFacts", "\npublic import ".join(imports))
    text += f"""
namespace {ns}
open IsaWitness.Std.Translate CertiFFI.Card.Rules.Release.Export KitMem IsaWitness.Release.Export.KitMem SvebM1b
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

structure Live (P : VA → Prop) (a : Args) (s₀ : State) (anchor : Nat → Option VA)
    (s : State) : Prop where
  mem : Mapped P s
  sp : s.regs.SP_EL0 = a.stack + {own}#64
  walk : Walks (seeReset s₀) (seeReset s)
  saved : Spills.Saved (el0ReadByte? (seeReset s)) (a.stack + {own}#64) s₀.regs.gpr
  regs : ∀ i (hi : i < 30), 19 ≤ i → ∀ x, anchor i = some x → s.regs.gpr[i]'(by omega) = x

variable {{E : Env}} {{P : VA → Prop}} {{a : Args}} {{s₀ u t : State}} {{anchor : Nat → Option VA}}
"""
    text += f"""
theorem Live.evidence (h : Live P a s₀ anchor u) :
    Filled P (el0ReadByte? (seeReset u)) ∧
    Spills.Saved (el0ReadByte? (seeReset u)) (a.stack + {own}#64) s₀.regs.gpr :=
  ⟨h.mem.present,h.saved⟩

theorem Live.ofSnapshot {{r : State}} {{snap : StateSnap}}
    (h : Ready E P a s₀) (known : Mapped P r)
    (walk : Walks (seeReset s₀) (seeReset r)) (atU : atSnap r snap u)
    (filled : Filled P snap.V) (sp : snap.sp = a.stack + {own}#64)
    (saved : Spills.Saved snap.V (a.stack + {own}#64) s₀.regs.gpr)
    (regs : ∀ i (hi : i < 30), 19 ≤ i → ∀ x, anchor i = some x → snap.g[i]'(by omega) = x) :
    Live P a s₀ anchor u := by
  have mem := known.atSnapshot atU filled
  refine ⟨mem,atU.2.2.1.trans sp,walk.trans atU.1,?_,?_⟩
  · constructor
"""
    for j in saves:
        x, w = stores[j]
        text += f"""    · intro i hi
      have slot : SpanAt P (a.stack + {own}#64 + {x}#64) {w} 8 :=
        h.frame.subspan {own+x} (by decide) (by rw [BitVec.add_assoc]; rfl) (by decide) (by decide)
      rw [atU.2.2.2.2 _ (mem.low _ (slot.covers i hi)),saved.slot{j} i hi]
"""
    text += """  · rw [atU.2.1]
    exact regs
"""
    for windows, pcs in groups.items():
        text += f"""
theorem resume_{pcs[0]} {{n : Nat}} (h : Ready E P a s₀) (live : Live P a s₀ anchor u)
    (run : Run E n u t) (mem : Mapped P t) (sp : t.regs.SP_EL0 = u.regs.SP_EL0)
    (regs : ∀ i (hi : i < 30), 19 ≤ i → t.regs.gpr[i]'(by omega) = u.regs.gpr[i]'(by omega))
    (frame : ∀ q, Untagged q →
"""
        spans = ""
        for k,(src,off,size) in enumerate(windows):
            base, span = ("a.stack", "h.frame") if src is None else (f"a.p{src}", f"h.span{src}")
            addr = f"({base} + {off}#64)"
            text += f"      ¬ InFoot {addr} {size} q →\n"
            spans += f"  have win{k} : SpanAt P {addr} {size} 1 := {span}.subspan {off} (by decide) rfl (by decide) (by decide)\n"
        text += """      el0ReadByte? t q = el0ReadByte? u q) :
    Live P a s₀ anchor t := by
  refine ⟨mem,sp.trans live.sp,live.walk.trans run.walk,?_,
    fun i hi lo x hx => (regs i hi lo).trans (live.regs i hi lo x hx)⟩
""" + spans + "  constructor\n"
        for j in saves:
            x, w = stores[j]
            addr = f"(a.stack + {own}#64 + {x}#64)"
            text += f"""  · intro i hi
    have slot : SpanAt P {addr} {w} 8 :=
      h.frame.subspan {own+x} (by decide) (by rw [BitVec.add_assoc]; rfl) (by decide) (by decide)
"""
            for k,(src,off,size) in enumerate(windows):
                if src is None:
                    left = "a.stack"
                    proof = f"Apart.slices h.frame {off} {own+x} (by decide) (by decide)"
                else:
                    left = f"a.p{src}"
                    proof = f"h.apart{src}.swap.subwindows h.span{src} h.frame {off} {own+x} (by decide) (by decide)"
                text += f"""    have sep{k} : Apart ({left} + {off}#64) {size} {addr} {w} := by
      rw [BitVec.add_assoc]
      exact {proof}
"""
            proofs = " ".join(f"(sep{k}.excludes win{k} slot i hi)" for k in range(len(windows)))
            text += f"""    rw [IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset,
      frame _ (mem.low _ (slot.covers i hi)) {proofs},
      ← IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset,live.saved.slot{j} i hi]
"""
        for pc in pcs[1:]:
            text += f"\nabbrev resume_{pc} := @resume_{pcs[0]}\n"
    return text + f"end {ns}\nend\n"
