/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Calls
public import IsaWitness.ModelIface.Arch.Export.UserReadPlanView

/-! Only successful translations can be compared to the ordinary read view.
Faults retain the flag with which the model performed each translation. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Machine OSWitness.Linux
open IsaWitness.Std (State)
open IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.Forms.Impl.Mem (accGPR0)
open IsaWitness.Release.Export.TwoRunCallNodes IsaWitness.Release.Export.TwoRunCallProfile
open CertiFFI.Card.Rules.Release.Export
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
set_option autoImplicit false
set_option maxRecDepth 20000

variable {P : VA → Prop} {s t : State} {v : VA} {c : Cfg} {acc : ArmFull.AccessDescriptor}
  {n al : Nat} {flag : Bool}

theorem readFlagEq {alt : Alt} {pa : Nat} {attrs : Attrs} {ng gp : Bool}
    (gpr : acc.acctype = .AccessType_GPR)
    (chosen : alt ∈ (translate c (memOf s) (accessOf acc flag) v).alts)
    (ok : alt.outcome = .ok pa attrs ng gp) :
    translate c (memOf s) (accessOf acc flag) v = translate c (memOf s) (accessOf acc true) v := by
  cases flag
  · have h := okOfAlt (by unfold accessOf; rw [gpr]; rfl) chosen ok
    exact (readTranslate_aligned_irrel c (memOf s) (accessOf acc false).fetch
      (accessOf acc false).read (accessOf acc false).write v _ true h).symm
  · rfl

theorem readPostAligned {x : BitVec (n * 8)} (gpr : acc.acctype = .AccessType_GPR)
    (post : ReadPost s (translate c (memOf s) (accessOf acc flag) v) c.ee n x t) :
    ReadPost s (translate c (memOf s) (accessOf acc true) v) c.ee n x t := by
  obtain ⟨alt,chosen,_,_,_,_,ok,_⟩ := id post
  rwa [← readFlagEq gpr chosen ok]

theorem loadLanesAt (cfg : cfgAt s v = some c) (qty : inQuantity16 v n) (width : n ≤ 16)
    (pos : 0 < n) (gpr : acc.acctype = .AccessType_GPR) (load : DataLoadAcc acc)
    (backed : ReadBackedAt s v n) (b : Bool) :
    ∀ alt ∈ (translate c (memOf s) (accessOf acc b) v).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          IsaWitness.Std.Kit.Closure.UserOnly.ReadBacked n pa
            {s with mem := applyUpdate c.ee s.mem alt.update} := by
  intro alt chosen pa attrs ng gp ok
  rw [readFlagEq gpr chosen ok] at chosen
  exact loadLanes cfg qty width pos gpr load backed alt chosen pa attrs ng gp ok

variable [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]

/-- A single load of 4 or 8 bytes inside one 16-byte quantity, at any alignment. -/
theorem CallFacts.loadInside (h : CallFacts P s c) (w : n = 4 ∨ n = 8) (sp : SpanAt P v n al)
    (q : inQuantity16 v n) (tc : Bool) (D : ArmFull.AccessDescriptor) :
    Profile s v n (accGPR0 .MemOp_LOAD false false tc D s.regs) c ∧
      RamRead s c (accGPR0 .MemOp_LOAD false false tc D s.regs) v n := by
  have cfg := h.cfg v (sp.lowBase (by omega))
  exact ⟨profile h.controls cfg (h.walk v (sp.lowBase (by omega))) (by omega) q _ tc D,
    loadLanesAt cfg q (by omega) (by omega) (accGPR0_gpr _ false tc D s.regs)
      (accGPR0_load false tc D s.regs) (h.reads sp) _⟩

end CertiFFI.Card.Interrupt
end
