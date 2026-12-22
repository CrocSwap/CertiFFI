# SPDX-License-Identifier: Apache-2.0
"""Common entry anchor for pre-return bodies on the ordinary indexed deck."""
from .program import program


def emit_body_env():
    ns = program().kernel + ".ECDSA.Inner"
    return f"""/- SPDX-License-Identifier: Apache-2.0 -/
module
public import {program().card}.Standalone.IndexedLayout
public import {program().card}.LiveMapping
public import {program().card}.LivePlacement
public import {program().card}.MappedWalk
public import {program().card}.EntryPlacement
public import {program().kernel}.ECDSA.Bodies

@[expose] public noncomputable section
namespace {ns}
open CertiFFI.Card.Entry CertiFFI.Card.Interrupt
open CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.Region
open {program().card} {program().card}.Standalone
open OSWitness.Machine OSWitness.Linux IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

/-- Stable data from the caller. Reading a register in a body still requires
a proof about that snapshot, and byte presence follows from its actual walk. -/
structure BodyEnv (plan : AccessPlan) (E : Env) (P : VA → Prop) (s : State) (base : VA) where
  index : CT0Route.Context
  placed : index.base = Shared.base
  common : plan = Indexed.access index
  linkedBase : base = innerBase witnessLayout
  k : LinuxK
  code : LinkedCode E
  memory : Mapped P s
  sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)
  stores : StoreCoverage E P s
  table : SpanAt P (Shared.layout.rodataBase + BitVec.ofNat 64 (Shared.layout.gTableOff + 72)) 1080 8
  sp : VA
  key : VA
  msg : VA
  frame : SpanAt P sp 288 16
  spanKey : SpanAt P key 32 1
  spanMsg : SpanAt P msg 32 1

variable {{plan : AccessPlan}} {{E : Env}} {{P : VA → Prop}} {{s : State}} {{base : VA}}

abbrev BodyEnv.scalar (_ : BodyEnv plan E P s base) := Shared.base Gen.{program().listing('scalar_base')}.listing
abbrev BodyEnv.point (_ : BodyEnv plan E P s base) := Shared.base Gen.{program().listing('point_base')}.listing
abbrev BodyEnv.field (_ : BodyEnv plan E P s base) := Shared.base Gen.{program().listing('field_base')}.listing
theorem BodyEnv.spantblPtr (w : BodyEnv plan E P s base) :
    SpanAt P (Shared.layout.rodataBase + BitVec.ofNat 64 (Shared.layout.gTableOff + 72)) 1080 8 := w.table

theorem BodyEnv.linked (w : BodyEnv plan E P s base) :
    base = Shared.base Gen.{program().listing('sign')}.listing := by
  rw [w.linkedBase]
  decide +kernel

{_alias("A", "Attempt", "Attempted", "nonce")}

{_alias("V", "Verify", "Verified", "sig")}

end {ns}
end
"""


def _alias(unit, prefix, predicate, arg):
    return f"""def {unit}.Recorded{predicate} (plan : AccessPlan) (E : Env) (P : VA → Prop) (base : VA) (c : Call) : Prop :=
  ∀ {arg} v, {prefix}Args c {arg} v → {prefix}Access E c.s₀ v →
    RecordedContract plan E P ({unit}.start base) ({unit}.finish base) (atSnap c.s₀ v)
      (holds c.s₀ (BeforeRet v ({prefix}Post c.es c.a {arg} v)))"""
