/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Actions
public import CertiFFI.Card.Interrupt.SpanAt
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.StorePair

/-! Project a successful aligned translation onto each byte in one
16-byte quantity. The two executions may use different physical spans. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Machine
open IsaWitness.Std (State)
open IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open CertiFFI.Card.Rules.Release.Export
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
set_option autoImplicit false
set_option maxRecDepth 20000

variable {s : State} {v : VA} {c : Cfg} {acc : ArmFull.AccessDescriptor}
  {pa n i al : Nat} {P : VA → Prop}

structure LaneProfile (s : State) (v : VA) (n : Nat) (acc : ArmFull.AccessDescriptor)
    (c : Cfg) : Prop where
  cfg : cfgAt s v = some c
  gpr : acc.acctype = .AccessType_GPR
  width : n ≤ 16
  quantity : inQuantity16 v n

theorem LaneProfile.ofFull
    (h : IsaWitness.Release.Export.TwoRunCallNodes.Profile s v n acc c) :
    LaneProfile s v n acc c :=
  ⟨h.scope.cfg,h.gpr,by have := h.width; omega,h.quantity⟩

theorem SpanAt.lowByte (h : SpanAt P v n al) (hi : i < n) :
    (v + BitVec.ofNat 64 i).getLsbD 55 = false := by
  rw [← BitVec.testBit_toNat,BitVec.toNat_add,BitVec.toNat_ofNat,
    Nat.testBit_eq_decide_div_mod_eq]
  have := h.low
  simp only [decide_eq_false_iff_not]
  omega

theorem laneResult {ac : IsaWitness.Std.Translate.Access}
    (cfg : cfgAt s v = some c) (qty : inQuantity16 v n) (width : n ≤ 16)
    (ok : (okResult (translate c (memOf s) ac v)).map Prod.fst = some pa) (hi : i < n) :
    cfgAt s (v + BitVec.ofNat 64 i) = some c ∧
    ∃ u, okResult (translate c (memOf s) ac (v + BitVec.ofNat 64 i)) = some (pa + i,u) := by
  obtain ⟨⟨p,u⟩,res,eq⟩ := Option.map_eq_some_iff.mp ok
  change p = pa at eq
  subst p
  have bound := inQuantity16_toNat qty (by omega) width
  obtain ⟨a,b⟩ := translateLaneQ s v c ac cfg pa u res i (by omega)
  exact ⟨a,u,b⟩

theorem laneRead (cfg : cfgAt s v = some c) (qty : inQuantity16 v n) (width : n ≤ 16)
    (gpr : acc.acctype = .AccessType_GPR) (load : DataLoadAcc acc)
    (ok : (okResult (translate c (memOf s) (accessOf acc true) v)).map Prod.fst = some pa)
    (hi : i < n) : el0ReadPA? s (v + BitVec.ofNat 64 i) = some (pa + i) := by
  obtain ⟨a,u,b⟩ := laneResult cfg qty width ok hi
  have e : accessOf acc true = ⟨false,true,false,true⟩ := by
    unfold accessOf
    rw [gpr,load.read,load.write]
    rfl
  rw [e] at b
  simp only [el0ReadPA?,a,Option.bind_eq_bind,Option.bind_some,b,pure]

theorem laneWrite (cfg : cfgAt s v = some c) (qty : inQuantity16 v n) (width : n ≤ 16)
    (gpr : acc.acctype = .AccessType_GPR) (store : StoreAcc acc)
    (ok : (okResult (translate c (memOf s) (accessOf acc true) v)).map Prod.fst = some pa)
    (hi : i < n) : IsaWitness.Std.Leak.el0WritePA? s (v + BitVec.ofNat 64 i) = some (pa + i) := by
  obtain ⟨a,u,b⟩ := laneResult cfg qty width ok hi
  have e : accessOf acc true = ⟨false,false,true,true⟩ := by
    unfold accessOf
    rw [gpr,store.read,store.write]
    rfl
  rw [e] at b
  simp only [IsaWitness.Std.Leak.el0WritePA?,el0Write?,a,Option.bind_eq_bind,
    Option.bind_some,b,Option.map_some]

end CertiFFI.Card.Interrupt
end
