/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.OpStep
public import CertiFFI.Card.Walk.ConditionalCompare

/-! Conditional comparisons preserve the GPRs and replace NZCV. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.OpStep
open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk
open CertiFFI.Card.Walk.Region
open KitMem S3Rebuild S3RebuildCfg SvebM1b CycleKeepsUser
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

private theorem compareU_of_atState {imm sub : Bool} {o : Conditional.Operands}
    {pc : BitVec 64} {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : BitVec 4} {V : Bytes} {s : State} (hel : s.regs.PSTATE.EL = 0#2)
    (h : atState s₀ g sp (some fl) V s) :
    compareU imm sub o (projRegs s) = compareU imm sub o (snapRegs pc g sp fl) := by
  have hgv : IsaWitness.Release.Export.KitL1.gprVec (projRegs s) = IsaWitness.Release.Export.KitL1.gprVec (snapRegs pc g sp fl) := by
    ext i hi; simp [IsaWitness.Release.Export.KitL1.gprVec, projRegs, snapRegs, h.2.1]
  have hhd : IsaWitness.Release.Export.KitL1.holdsU o.condition (projRegs s) = IsaWitness.Release.Export.KitL1.holdsU o.condition (snapRegs pc g sp fl) := by
    have hf := h.2.2.2.1
    simp only [flagsMatch] at hf
    simp only [IsaWitness.Release.Export.KitL1.holdsU, projRegs, snapRegs, hel, beq_self_eq_true, ↓reduceIte,
      hf.1, hf.2.1, hf.2.2.1, hf.2.2.2]
  simp only [compareU, hgv, hhd]

theorem stepCcmpRegTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : BitVec 4} {V : Bytes} (x : Conditional.CcmpReg.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Conditional.CcmpReg.form)
    (enc : Conditional.CcmpReg.encode x = w) :
    Timed 1 E pc nextPC (atState s₀ g sp (some fl) V)
      (atState s₀ g sp (some (compareU false true (Conditional.CcmpReg.operands x)
        (snapRegs pc g sp fl))) V) := by
  have discard : g.setIfInBounds 31 0#64 = g := by
    simp [Vector.setIfInBounds, Array.setIfInBounds]
  have step := contractOfRegFlagsTimed (d := 31) (v := 0#64) (s₀ := s₀) (V := V)
    (g := g) (sp := sp) (fl := some fl)
    (fl' := compareU false true (Conditional.CcmpReg.operands x) (snapRegs pc g sp fl))
    good det mem nextMem hw hnext fun s _ cur hSt => by
      obtain ⟨t, hc, hel, post⟩ := compareForm cur.ready (regGuardOf cur hw nr) _
        Conditional.CcmpReg.data rfl x cf enc false true Conditional.CcmpReg.operands rfl
      rw [compareU_of_atState (pc := pc) cur.ready.el hSt] at post
      exact ⟨t, hc, hel, post⟩
  rwa [discard] at step

theorem stepCcmpReg {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : BitVec 4} {V : Bytes} (x : Conditional.CcmpReg.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Conditional.CcmpReg.form)
    (enc : Conditional.CcmpReg.encode x = w) :
    Contract E pc nextPC (atState s₀ g sp (some fl) V)
      (atState s₀ g sp (some (compareU false true (Conditional.CcmpReg.operands x)
        (snapRegs pc g sp fl))) V) :=
  Timed.forget (stepCcmpRegTimed good det x mem nextMem hw nr hnext cf enc)

theorem stepCcmpImmTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : BitVec 4} {V : Bytes} (x : Conditional.CcmpImm.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Conditional.CcmpImm.form)
    (enc : Conditional.CcmpImm.encode x = w) :
    Timed 1 E pc nextPC (atState s₀ g sp (some fl) V)
      (atState s₀ g sp (some (compareU true true (Conditional.CcmpImm.operands x)
        (snapRegs pc g sp fl))) V) := by
  have discard : g.setIfInBounds 31 0#64 = g := by
    simp [Vector.setIfInBounds, Array.setIfInBounds]
  have step := contractOfRegFlagsTimed (d := 31) (v := 0#64) (s₀ := s₀) (V := V)
    (g := g) (sp := sp) (fl := some fl)
    (fl' := compareU true true (Conditional.CcmpImm.operands x) (snapRegs pc g sp fl))
    good det mem nextMem hw hnext fun s _ cur hSt => by
      obtain ⟨t, hc, hel, post⟩ := compareForm cur.ready (regGuardOf cur hw nr) _
        Conditional.CcmpImm.data rfl x cf enc true true Conditional.CcmpImm.operands rfl
      rw [compareU_of_atState (pc := pc) cur.ready.el hSt] at post
      exact ⟨t, hc, hel, post⟩
  rwa [discard] at step

theorem stepCcmpImm {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : BitVec 4} {V : Bytes} (x : Conditional.CcmpImm.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Conditional.CcmpImm.form)
    (enc : Conditional.CcmpImm.encode x = w) :
    Contract E pc nextPC (atState s₀ g sp (some fl) V)
      (atState s₀ g sp (some (compareU true true (Conditional.CcmpImm.operands x)
        (snapRegs pc g sp fl))) V) :=
  Timed.forget (stepCcmpImmTimed good det x mem nextMem hw nr hnext cf enc)

theorem stepCcmnImmTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : BitVec 4} {V : Bytes} (x : Conditional.CcmnImm.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Conditional.CcmnImm.form)
    (enc : Conditional.CcmnImm.encode x = w) :
    Timed 1 E pc nextPC (atState s₀ g sp (some fl) V)
      (atState s₀ g sp (some (compareU true false (Conditional.CcmnImm.operands x)
        (snapRegs pc g sp fl))) V) := by
  have discard : g.setIfInBounds 31 0#64 = g := by
    simp [Vector.setIfInBounds, Array.setIfInBounds]
  have step := contractOfRegFlagsTimed (d := 31) (v := 0#64) (s₀ := s₀) (V := V)
    (g := g) (sp := sp) (fl := some fl)
    (fl' := compareU true false (Conditional.CcmnImm.operands x) (snapRegs pc g sp fl))
    good det mem nextMem hw hnext fun s _ cur hSt => by
      obtain ⟨t, hc, hel, post⟩ := compareForm cur.ready (regGuardOf cur hw nr) _
        Conditional.CcmnImm.data rfl x cf enc true false Conditional.CcmnImm.operands rfl
      rw [compareU_of_atState (pc := pc) cur.ready.el hSt] at post
      exact ⟨t, hc, hel, post⟩
  rwa [discard] at step

theorem stepCcmnImm {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : BitVec 4} {V : Bytes} (x : Conditional.CcmnImm.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some Conditional.CcmnImm.form)
    (enc : Conditional.CcmnImm.encode x = w) :
    Contract E pc nextPC (atState s₀ g sp (some fl) V)
      (atState s₀ g sp (some (compareU true false (Conditional.CcmnImm.operands x)
        (snapRegs pc g sp fl))) V) :=
  Timed.forget (stepCcmnImmTimed good det x mem nextMem hw nr hnext cf enc)

end CertiFFI.Card.Walk.OpStep
end
