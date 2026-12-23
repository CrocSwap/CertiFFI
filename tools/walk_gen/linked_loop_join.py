# SPDX-License-Identifier: Apache-2.0
"""Count a fixed-trip conditional loop with one straight-line child."""
from .cli import camel_name
from .encodings import require


def straight_cost(kernel, symbol, seen=()):
    require(symbol not in seen, "recursive child")
    rows = kernel.rows[symbol]
    require(rows[-1].tag == "ret" and all(r.flow == "next" or r.tag == "bl" for r in rows[:-1]),
            "expected a straight-line child")
    return len(rows) + sum(straight_cost(kernel, kernel.edges[symbol, i], (*seen, symbol))
                           for i, r in enumerate(rows) if r.tag == "bl")


def loop_join(program, kernel, symbol):
    rows = kernel.rows[symbol]
    edges = [(i, r.tag) for i, r in enumerate(rows) if r.flow != "next"]
    require([tag for _, tag in edges] == ["bl", "condBranch", "ret"], "expected call, latch, return")
    (call, _), (latch, _), (end, _) = edges
    disp, cond = rows[latch].fields
    head = latch + disp - (1 << 19)
    require(0 < head < call < latch - 1 and latch + 1 < end == len(rows)-1
            and rows[end].fields == (30,), "unexpected loop shape")
    trips, = dict(program.fixed)[symbol]
    require(trips > 0, "expected at least one iteration")
    child = kernel.edges[symbol, call]
    child_cost = straight_cost(kernel, child)
    last = len(kernel.rows[child])-1
    duration = latch + 1 - head + child_cost
    total = head + duration * trips + end - latch
    imm, = rows[call].fields
    name = camel_name(symbol)
    key = name[0].lower() + name[1:]
    ns = f"{program.gen}.Joined.{name}"
    ch = "Joined." + camel_name(child)
    imports = "\n".join(f"public import {program.gen}.{name}Seg{i}" for i in range(4))
    return f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import {program.gen}.Placed.{name}
public import {program.gen}.{ch}
public import CertiFFI.Card.Entry.RecordedCount
{imports}

@[expose] public noncomputable section
namespace {ns}
open {program.card} {program.card}.Symbols
open {program.gen}.{name} {program.gen}.{name}Blocks {program.gen}.{name}Recorded
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Entry CalleeFrame OSWitness.Machine
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open {program.namespace}.{program.recorded_module}
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

abbrev bias := Shared.base listing
abbrev steps : Nat := {total}
abbrev pc := pcAt bias
abbrev env (a : {program.image_args}) := imageEnv KernelImage.layout a KernelImage.image

theorem code (a : {program.image_args}) : ∀ i < count, (env a).code (pc i) (words i) :=
  {key}.code (a := a) {key}Place

theorem call{call} (a : {program.image_args}) : BlSite (env a) (pc {call}) ({ch}.pc 0) (words {call}) {imm} :=
  ⟨code a {call} (by decide),⟨_,{ch}.code a 0 (by decide)⟩,continues_of_ok (by decide +kernel),
    by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem back{call} (a : {program.image_args}) : RetSite (env a) ({ch}.pc {last}) (pc {call+1}) :=
  ⟨{ch}.code a {last} (by decide),⟨_,code a {call+1} (by decide)⟩,by decide +kernel⟩

def test (E : Env) (next : Nat) : WP := fun Q s =>
  ∃ fl V, atState s s.regs.gpr s.regs.SP_EL0 (some fl) V s ∧
    (if condHolds {cond}#4 fl then Table.destination (pc {latch}) {disp}#19
      else pc {latch} + 4#64) = pc next ∧
    ∀ t, At E (pc next) t → atState s s.regs.gpr s.regs.SP_EL0 (some fl) V t → Q t

structure Covers (p : VA → Prop) : Prop where
  here : ∀ i < count, p (pc i)
  viaChild : {ch}.Covers p

abbrev Clear (dst : VA) := Covers (· ≠ dst)

variable {{p : VA → Prop}} {{plan : AccessPlan}}
variable {{a : {program.image_args}}} {{c : PlanContext}} {{P : VA → Prop}}

theorem bound (hc : c.base = Shared.base) (cover : Covers p)
    (same : ∀ q, p q → plan q = Gen.Width.access c q) :
    ∀ i < count, plan (pc i) = some (operands i, Gen.Width.width{name} i) :=
  fun i hi => (same _ (cover.here i hi)).trans ({key}Bound hc i hi)

theorem testSound (w : World (env a) plan P) (hc : c.base = Shared.base)
    (cover : Covers p) (same : ∀ q, p q → plan q = Gen.Width.access c q)
    (next : Nat) (lt : next < count) :
    Sound (env a) plan P 1 (pc {latch}) (pc next) (test (env a) next) := by
  intro Q s start h
  obtain ⟨fl,V,init,eq,k⟩ := h
  have mem := code a {latch} (by decide)
  have low : (Table.destination (pc {latch}) {disp}#19).toNat < 2^55 := by decide +kernel
  obtain ⟨t,_,r,last,post⟩ := stepBcondTimed (fl := fl) (s₀ := s) (g := s.regs.gpr)
    (sp := s.regs.SP_EL0) (V := V) w.good w.det ⟨{disp},{cond}⟩
    mem (code a next lt) (continues_of_ok (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) low eq s start init
  exact ⟨t,r,last,k t last post,Recorded.noData (op := operands {latch})
    r w.det start mem (bound hc cover same {latch} (by decide)) (by decide) (by decide +kernel) rfl⟩

def scan (a : {program.image_args}) (P : VA → Prop) (next : Nat) : WP :=
  seq (pre1 (env a) P bias) (seq (bl {imm}) (seq ({ch}.pre a P (pc {call+1}))
    (seq (pre2 (env a) P bias) (test (env a) next))))

theorem scanSound (dis : {program.image_disjoint} KernelImage.layout a) (hc : c.base = Shared.base)
    (cover : Covers p) (same : ∀ q, p q → plan q = Gen.Width.access c q)
    (P : VA → Prop) (next : Nat) (lt : next < count) :
    Sound (env a) plan P {duration} (pc {head}) (pc next) (scan a P next) := by
  have w : World (env a) plan P := ⟨imageEnv_safe dis,imageEnv_det dis⟩
  exact (blockSound1 w ({key}Code a) (bound hc cover same)).chain
    ((link w (call{call} a) (bound hc cover same {call} (by decide)) (by decide +kernel)).chain
    (({ch}.soundWith dis hc P (back{call} a) cover.viaChild same).chain
    ((blockSound2 w ({key}Code a) (bound hc cover same)).chain (testSound w hc cover same next lt))))

def scans (a : {program.image_args}) (P : VA → Prop) : Nat → WP
  | 0 => scan a P {latch+1}
  | n+1 => seq (scan a P {head}) (scans a P n)

theorem scansSound (dis : {program.image_disjoint} KernelImage.layout a) (hc : c.base = Shared.base)
    (cover : Covers p) (same : ∀ q, p q → plan q = Gen.Width.access c q)
    (P : VA → Prop) (n : Nat) :
    Sound (env a) plan P ((n+1)*{duration}) (pc {head}) (pc {latch+1}) (scans a P n) := by
  induction n with
  | zero => exact scanSound dis hc cover same P {latch+1} (by decide)
  | succ n ih =>
    rw [Nat.succ_mul, Nat.add_comm]
    exact (scanSound dis hc cover same P {head} (by decide)).chain ih

def pre (a : {program.image_args}) (P : VA → Prop) (dst : VA) : WP :=
  seq (pre0 (env a) P bias) (seq (scans a P {trips-1}) (seq (pre3 (env a) P bias) (ret dst)))

theorem soundWith {{dst : VA}} (dis : {program.image_disjoint} KernelImage.layout a) (hc : c.base = Shared.base)
    (cover : Covers p) (same : ∀ q, p q → plan q = Gen.Width.access c q)
    (P : VA → Prop) (site : RetSite (env a) (pc {end}) dst) :
    Sound (env a) plan P {total} (pc 0) dst (pre a P dst) := by
  have w : World (env a) plan P := ⟨imageEnv_safe dis,imageEnv_det dis⟩
  exact (blockSound0 w ({key}Code a) (bound hc cover same)).chain
    ((scansSound dis hc cover same P {trips-1}).chain
    ((blockSound3 w ({key}Code a) (bound hc cover same)).chain
      (returning w site (bound hc cover same {end} (by decide)))))

theorem sound {{dst : VA}} (dis : {program.image_disjoint} KernelImage.layout a) (hc : c.base = Shared.base)
    (P : VA → Prop) (site : RetSite (env a) (pc {end}) dst) :
    Sound (env a) (Gen.Width.access c) P {total} (pc 0) dst (pre a P dst) :=
  soundWith dis hc (p := fun _ => True) ⟨fun _ _ => trivial, {ch}.universal⟩
    (fun _ _ => rfl) P site

theorem counted {{dst : VA}} (dis : {program.image_disjoint} KernelImage.layout a) (hc : c.base = Shared.base)
    (P : VA → Prop) (site : RetSite (env a) (pc {end}) dst) (Q : State → Prop) :
    RecordedContractN (Gen.Width.access c) (env a) P {total} (pc 0) dst (pre a P dst Q) Q :=
  sound dis hc P site Q

end {ns}
end
"""
