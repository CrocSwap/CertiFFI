/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.GprReplay
public import CertiFFI.Card.Interrupt.ReplayWrites
public import CertiFFI.Card.Rules.Release.Export.LineCert.SingleMode

@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt.Replay
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl.BtiStep (bumps decodePrefix)
open IsaWitness.Forms.Impl.EodCases (eodW)
open CertiFFI.Card.Rules.Release.Export.LineCert (SingleCase)
set_option autoImplicit false

variable {Rel : State → State → Prop}
  {Stop : State → State → State → exception → State → Prop}
  {R : List Loc} {okCall : {α : Type} → State → Call α → Prop}

/-- The reference registers suffice to locate each memory access. The
decoder changes SEE before entering the execution program. -/
def Ready (Rel : State → State → Prop)
    (Stop : State → State → State → exception → State → Prop)
    (R : List Loc) (okCall : {α : Type} → State → Call α → Prop)
    (r : Regs) (p : Prog) : Prop :=
  p.Writes replayWrites ∧ (p.Reads R → p.FramesOK → p.DrawsSafe →
    Fits Rel Stop okCall (fun s => s.regs = r) p)

theorem Ready.bumpsOf {r : Regs} {p : Prog} (h : Ready Rel Stop R @okCall r p)
    (ks : List Nat) : Ready Rel Stop R @okCall r (bumps ks p) := by
  induction ks with
  | nil => exact h
  | cons k ks ih =>
    refine ⟨.bump ih.1, ?_⟩
    intro rd fr safe
    cases rd with | bump rd =>
    cases fr with | bump fr =>
    exact .bump (fun _ _ _ g occ => (occRegs occ).trans g) (ih.2 rd fr safe)

theorem Ready.single (kit : Kit Rel Stop R replayWrites @okCall)
    {r : Regs} {p q : Prog} {see : Int} {ks : List Nat}
    (bt : r.PSTATE.BTYPE = 0#2) (sc : SingleCase see ks q p)
    (h : Ready Rel Stop R @okCall (Register.SEE.set see r) q) :
    Ready Rel Stop R @okCall r p := by
  obtain ⟨b,rfl⟩ := sc
  have he : Ready Rel Stop R @okCall (Register.SEE.set see r) (eodW b q) := by
    cases b
    · exact h
    · refine ⟨.test (.call fun _ => h.1) h.1, ?_⟩
      intro rd fr safe
      cases rd with | test _ _ rd =>
      cases fr with | test _ fr =>
      refine .test (.unreachable ?_) (.escape ?_)
      · rintro s ⟨eq, fault⟩
        have zero : s.regs.PSTATE.BTYPE = 0#2 := by rw [eq]; exact bt
        simp [btiFault, zero] at fault
      · exact fun s a t g => run kit (h.2 rd fr safe.2) rd fr h.1 s a t g.1
  have hb := he.bumpsOf ks
  refine ⟨.setRegs (by decide +kernel) hb.1, ?_⟩
  intro rd fr safe
  cases rd with | setRegs _ rd =>
  cases fr with | setRegs _ fr =>
  exact .setRegs (fun _ eq => congrArg (Register.SEE.set see) eq) (hb.2 rd fr safe)

open IsaWitness.Forms.Impl.BtiStep (ExecSpec cases)

theorem Ready.atCases {real : Type} [Sail.SailReal real]
    (kit : Kit Rel Stop R replayWrites @okCall)
    {r : Regs} {see : Int} {ks : List Nat} {F : Type}
    {E : ExecSpec F} {x : F} (bt : r.PSTATE.BTYPE = 0#2)
    (h : Ready Rel Stop R @okCall (Register.SEE.set see r) (E.prog x))
    {c : Case F} (hc : c ∈ cases E see ks) :
    Ready Rel Stop R @okCall r (c.prog real x) := by
  apply Ready.single kit bt _ h (ks := ks)
  simp only [cases,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨false,rfl⟩
  · exact ⟨true,rfl⟩

theorem Ready.update {r : Regs} {fp : Footprint} {g : State → Regs → Regs}
    (ok : ∀ l ∈ fp, l ∈ replayWrites) :
    Ready Rel Stop R @okCall r (.setRegs g fp .done) :=
  ⟨.setRegs ok .done,fun _ _ _ => .setRegs (J := fun _ => True) (fun _ _ => trivial) .done⟩

theorem Ready.fault {r : Regs} {e : State → exception} :
    Ready Rel Stop R @okCall r (.raise e) :=
  ⟨.raise,fun _ _ _ => .raise⟩

end CertiFFI.Card.Interrupt.Replay
end
