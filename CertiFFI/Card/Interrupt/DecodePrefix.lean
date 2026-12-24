/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Late
public import IsaWitness.ModelIface.Core.Export.CardProg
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
structure Ready (Rel : State → State → Prop)
    (Stop : State → State → State → exception → State → Prop)
    (R : List Loc) (okCall : {α : Type} → State → Call α → Prop)
    (mem : Memory) (r : Regs) (p : Prog) : Prop where
  writes : p.Writes replayWrites
  fits : HostReads R p → p.FramesOK → p.DrawsSafe →
    Fits Rel Stop okCall (fun s => s.regs = r) p
  late : p.DrawsSafe → Late (fun x => x = r) mem p

variable {mem : Memory}

theorem Ready.bumpsOf {r : Regs} {p : Prog} (h : Ready Rel Stop R @okCall mem r p)
    (ks : List Nat) : Ready Rel Stop R @okCall mem r (bumps ks p) := by
  induction ks with
  | nil => exact h
  | cons k ks ih =>
    refine ⟨.bump ih.writes, ?_, ?_⟩
    case refine_2 =>
      intro safe s t g same run
      change (Prog.bump k (bumps ks p)).run s = _ at run
      rw [IsaWitness.Std.Prog.run_bump] at run
      exact ih.late safe (bumpState k s) t g same run
    intro rd fr safe
    cases rd with | bump rd =>
    cases fr with | bump fr =>
    exact .bump (fun _ _ _ g occ => (occRegs occ).trans g) (ih.fits rd fr safe)

theorem Ready.single (kit : Kit Rel Stop R replayWrites @okCall)
    {r : Regs} {p q : Prog} {see : Int} {ks : List Nat}
    (bt : r.PSTATE.BTYPE = 0#2) (sc : SingleCase see ks q p)
    (h : Ready Rel Stop R @okCall mem (Register.SEE.set see r) q) :
    Ready Rel Stop R @okCall mem r p := by
  obtain ⟨b,rfl⟩ := sc
  have he : Ready Rel Stop R @okCall mem (Register.SEE.set see r) (eodW b q) := by
    cases b
    · exact h
    · refine ⟨.test (.call fun _ => h.writes) h.writes, ?_, ?_⟩
      case refine_2 =>
        intro safe s t g same err
        have zero : s.regs.PSTATE.BTYPE = 0#2 := by rw [g]; exact bt
        change (Prog.test btiFault _ q).run s = _ at err
        rw [IsaWitness.Std.Prog.run_test,ite_eq_right (by simp [btiFault,zero])] at err
        exact h.late safe.2 s t g same err
      intro rd fr safe
      cases rd with | test _ _ rd =>
      cases fr with | test _ fr =>
      refine .test (.unreachable ?_) (.escape ?_)
      · rintro s ⟨eq, fault⟩
        have zero : s.regs.PSTATE.BTYPE = 0#2 := by rw [eq]; exact bt
        simp [btiFault, zero] at fault
      · exact fun s a t g => run kit (h.fits rd fr safe.2) rd fr h.writes s a t g.1
  have hb := he.bumpsOf ks
  refine ⟨.setRegs (by decide +kernel) hb.writes, ?_, ?_⟩
  case refine_2 =>
    intro safe s t eq same err
    unfold decodePrefix at err
    rw [IsaWitness.Std.Prog.run_setRegs] at err
    exact hb.late safe {s with regs := Register.SEE.set see s.regs} t
      (congrArg (Register.SEE.set see) eq) same err
  intro rd fr safe
  cases rd with | setRegs _ rd =>
  cases fr with | setRegs _ fr =>
  exact .setRegs (fun _ eq => congrArg (Register.SEE.set see) eq) (hb.fits rd fr safe)

open IsaWitness.Forms.Impl.BtiStep (ExecSpec cases)

theorem Ready.atCases {real : Type} [Sail.SailReal real]
    (kit : Kit Rel Stop R replayWrites @okCall)
    {r : Regs} {see : Int} {ks : List Nat} {F : Type}
    {E : ExecSpec F} {x : F} (bt : r.PSTATE.BTYPE = 0#2)
    (h : Ready Rel Stop R @okCall mem (Register.SEE.set see r) (E.prog x))
    {c : Case F} (hc : c ∈ cases E see ks) :
    Ready Rel Stop R @okCall mem r (c.prog real x) := by
  apply Ready.single kit bt _ h (ks := ks)
  simp only [cases,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨false,rfl⟩
  · exact ⟨true,rfl⟩

theorem Ready.update {r : Regs} {fp : Footprint} {g : State → Regs → Regs}
    (ok : ∀ l ∈ fp, l ∈ replayWrites) :
    Ready Rel Stop R @okCall mem r (.setRegs g fp .done) :=
  ⟨.setRegs ok .done,fun _ _ _ => .setRegs (J := fun _ => True) (fun _ _ => trivial) .done,
    by
      intro _ s t _ _ err
      rw [IsaWitness.Std.Prog.run_setRegs,IsaWitness.ModelIface.Core.Export.CardProg.run_done] at err
      cases err⟩

theorem Ready.fault {r : Regs} :
    Ready Rel Stop R @okCall mem r (.raise fun _ => .Error_Undefined ()) :=
  ⟨.raise,fun _ _ _ => .raise,by
    intro _ s t _ _ err
    rw [IsaWitness.Std.Prog.run_raise] at err
    cases err⟩

end CertiFFI.Card.Interrupt.Replay
end
