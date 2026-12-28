/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Recorded
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0PlanDomain

/-! Recover the user cycles and the label-plan visit at an actual recorded
position. The cursor and retry evidence justify classifying the raw cycle.
Repeated visits share the static binding, never the dynamic pre-state. -/
open IsaWitness.Release.Export.SveV1Closed (hI0)
open IsaWitness.Release.Export.SveV1Closed (I0 arch_ArchFacts_Exception_RestoreAlg arch_ArchFacts_Exception_RestoreCompose arch_ArchFacts_Exception_RestoreComposeMono arch_S3Fetch arch_S3Interrupt missingSysValid modelFacts_ForArch s3V2Top_Facts s3V2Top_Leaves step_S3SyncEnd)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Recorded
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Entry
open CertiFFI.Card.Rules.Release.Export
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard.SealStep
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CT0Route CT0Decode CT0KernelEnv CT0LabelPlan CT0Plan CT0ScIsZero
set_option autoImplicit false
set_option maxRecDepth 40000

variable {plan : AccessPlan} {E : Env} {P : VA → Prop} {n j : Nat} {a z : State}
  {c : Context} {I : State → Prop} {l : Listing.Text}

section
open IsaWitness.Release.Export.SveV1Closed
open Sail ArmFull ArmFull.Functions
attribute [local instance] missingSysValid s3V2Top_Facts modelFacts_ForArch
attribute [local instance] arch_ArchFacts_Exception_RestoreAlg arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] arch_ArchFacts_Exception_RestoreComposeMono arch_S3Fetch
attribute [local instance] arch_S3Interrupt step_S3SyncEnd s3V2Top_Leaves

theorem retiredCycle {p : RunStep} {op : Listing.Op} {d : Nat}
    (h : Retired E P p op d) (cy : SailCycleV42 Rat p.pre p.post)
    (el : p.post.regs.PSTATE.EL = 0#2) : UserCycle Rat fullInventory p.pre p.post := by
  have r := h.cursor.ready
  obtain ⟨cfg,acc,_,start⟩ := r.start
  have H := start.H
  rw [← IsaWitness.Release.Export.SvebM1b.canon_eq_full I0 hI0] at H
  by_cases nop : op.single = true
  · obtain ⟨_,_,top,outcome,_⟩ := IsaWitness.Std.Cycle.Proof.s3ClassifiedScopedV2_proved
      (canon := IsaWitness.Forms.Export.Inventory.canon I0 hI0)
      Rat fullInventory (seeReset p.pre) cfg acc H start.hcs start.hWR start.hRS
    have run : (ArmFull.Functions.__TopLevel (real := Rat) () : SailM Unit)
        (seeReset p.pre) = .ok () p.post := cy
    rw [run] at top
    cases top
    exact IsaWitness.Release.Export.CardCycle.userCycle_of_el0 run (outcome.resolve_right (h.nr.visit nop _)) el
  have scope : InScope (seeReset p.pre) (seeReset p.pre).regs._PC acc cfg := by
    cases H.tr <;> assumption
  have sc : IsaWitness.ModelIface.Arch.S3Fetch.FetchScopeF (seeReset p.pre) :=
    ⟨H.ready.el0,H.ready.aarch64,H.hnoIllegal,r.aligned,H.ready.cfg.debugOff.mdscr.1,
      ⟨acc,cfg,H.hacc,scope⟩⟩
  obtain ⟨_,_,_,_,eq,code⟩ := r.code
  refine IsaWitness.Release.Export.CardJoinKit.userCycle_of_run I0 hI0 H start.hcs start.hWR start.hRS op.encode
    ?_ sc (h.nr.ordinary nop) cy el
  rw [← eq]
  exact IsaWitness.Release.Export.CodeFetchView.fetchWord_of_code code
end

/-- The path stored by Recorded already witnesses every user cycle. -/
theorem recordedTrace (kernel : LinuxK) (log : Recorded plan E P n a z) : Trace n a z := by
  obtain ⟨xs,ks,os,path,len,each⟩ := log.visits 0 kernel
  rw [← len]
  suffices trace : ∀ {k u : LinuxK} {b t : State} {ys ls ps},
      PathOf (cycleEdge 0) k b ys ls ps u t →
      (∀ p ∈ ys, ∃ op d, Retired E P p op d) → Trace ys.length b t by
    apply trace path
    intro p mem
    obtain ⟨_,_,op,d,_,h⟩ := each p mem
    exact ⟨op,d,h⟩
  intro k u b t ys ls ps run
  induction run with
  | nil => exact fun _ => .zero _
  | cons pre edge _ ih =>
    intro all
    obtain ⟨_,_,h⟩ := all _ List.mem_cons_self
    have cyc := retiredCycle h edge.2.2.2.2.2.1 edge.2.2.2.2.2.2.2
    rw [pre] at cyc
    exact .succ cyc (ih fun _ m => all _ (List.mem_cons_of_mem _ m))

theorem reachedEnd (kernel : LinuxK) (log : Recorded plan E P n a z) {u : State}
    (pre : Trace n a u) : u = z :=
  same_run pre (recordedTrace kernel log)

/-- Supply the existing route interface from the record at elapsed time j.
The route still has to establish the PC and, at conditional branches, agreement
of the flags across the reached states. -/
theorem recordedVisit {L : Labels} {width : Nat → Nat} {k y : Nat}
    (kernel : LinuxK) (clears : E.clears) (det : OpStep.CodeDet E.code) (code : E.code (c.pc l k) (l.words k))
    (bound : BoundAt plan c l width) (hk : k < l.count) (lt : j < n)
    (run : ∀ a, I a → ∃ z, Recorded plan E P n a z)
    (proj : ∀ a, I a → Project plan E P c a n)
    (init : ∀ a, I a → Setup c.r0 (seeReset a))
    (image : ∀ a, I a → ImageAt c.sec (c.pc l) l.count (seeReset a))
    (pc : ∀ u, reached I j u → u.regs._PC = c.pc l k)
    (branch : ∀ u, reached I j u → ∀ x, l.op k = .condBranch x →
      Fixed (L.point (reached I) j k) u) :
    Visit c l k (L.point (reached I) j k) (L.after l (reached I) j k y) := by
  have facts (u : State) (hu : reached I j u) :
      (Region.At E (c.pc l k) u ∧ ∃ v, UserCycle Rat fullInventory u v) ∧
      (ImageAt c.sec (c.pc l) l.count (seeReset u) ∧ Setup c.r0 (seeReset u)) ∧
      (rule (L.point (reached I) j k) (l.op k)).view c E u := by
    have here := pc u hu
    obtain ⟨a,ha,pre⟩ := hu
    obtain ⟨z,log⟩ := run a ha
    obtain ⟨_,_,_,p,_,_,_,op,d,_,_,_,_,rfl,edge,within,walk,hit,h⟩ :=
      log.lookupWithWalk 0 kernel lt pre
    obtain ⟨_,_,_,_,_,clear⟩ := within
    have placed := bound k hk
    rw [← here] at placed
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hit.symm.trans placed))
    have cyc := retiredCycle h edge.2.2.2.2.2.1 edge.2.2.2.2.2.2.2
    have ready := setup kernel clears log (proj a ha) (init a ha) (Nat.le_of_lt lt) pre
    refine ⟨⟨?_,_,cyc⟩,⟨(image a ha).transport walk,ready⟩,?_⟩
    · rw [← here]
      exact ⟨rfl,_,h.code,h.cursor⟩
    exact (proj a ha p _ _ j lt pre hit h cyc ready (clear clears) _ (branch _ ⟨a,ha,pre⟩)).1
  exact visitCursor det code (fun u hu => (facts u hu).1)
    (fun u hu => (facts u hu).2.1) (fun u hu => (facts u hu).2.2)

/-- Each visit starts inside the recorded trace. These three rules follow
the route constructors and do not require unrolling a loop. -/
def InTime {i k : Nat} (path : Path c l i k) :=
  ∀ j x y m, path.visit j x y m → j < path.cycles

theorem InTime.block {i last k : Nat} {cost : Nat → Nat}
    {ok : CT0Route.check l i last k = true} :
    InTime (CT0Plan.block c l cost i last k ok) := by
  rintro _ _ _ _ ⟨a,ha,rfl,_,_,_⟩
  have mono (b : Nat) (lt : a < b) :
      CT0Timed.elapsed (charge l cost) i a < CT0Timed.elapsed (charge l cost) i b := by
    induction b with
    | zero => omega
    | succ b ih =>
      rw [CT0Timed.elapsed]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl|earlier
      · omega
      have := ih earlier
      omega
  exact mono _ (Nat.lt_succ_of_le ha)

theorem InTime.seq {i k r : Nat} {left : Path c l i k} {right : Path c l k r}
    (hl : InTime left) (hr : InTime right) : InTime (left.seq right) := by
  rintro j x y m (v|⟨d,v,rfl⟩)
  · exact Nat.lt_of_lt_of_le (hl j x y m v) (Nat.le_add_right _ _)
  exact Nat.add_lt_add_left (hr d x y m v) _

theorem InTime.loop {i count : Nat} {body : Path c l i i}
    (h : InTime body) : InTime (body.loop count) := by
  rintro _ x y m ⟨d,b,hd,v,rfl⟩
  have bound := Nat.mul_le_mul_right body.cycles (Nat.succ_le_of_lt hd)
  rw [Nat.succ_mul] at bound
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (h b x y m v) _) bound

/-- Assemble all local visits for a path with a known duration. Neither
register recovery nor a child certificate is inferred from a memory record. -/
theorem recordedVisits {L : Labels} {width : Nat → Nat} {payload : Payload}
    {path : Path c l 0 l.count}
    (kernel : LinuxK) (clears : E.clears) (events : CT0Decode.Events) (det : OpStep.CodeDet E.code)
    (code : ∀ k < l.count, E.code (c.pc l k) (l.words k))
    (bound : BoundAt plan c l width)
    (run : ∀ a, I a → ∃ z, Recorded plan E P path.cycles a z ∧ z.regs._PC = c.ret)
    (proj : ∀ a, I a → Project plan E P c a path.cycles)
    (init : ∀ a, I a → Setup c.r0 (seeReset a))
    (image : ∀ a, I a → ImageAt c.sec (c.pc l) l.count (seeReset a))
    (recover : payload.holds L path = reached I)
    (time : InTime path)
    (pc : ∀ j k y m, path.visit j k y m → ∀ u, reached I j u → u.regs._PC = c.pc l k)
    (flagsAt : ∀ j k y m, path.visit j k y m → ∀ x, l.op k = .condBranch x →
      ∀ u v, reached I j u → reached I j v → flags u.regs = flags v.regs) :
    Visits L path payload where
  events := events
  dest := by
    rw [recover,Context.pc,ite_eq_left rfl]
    rintro u ⟨a,ha,pre⟩
    obtain ⟨z,log,stop⟩ := run a ha
    rw [reachedEnd kernel log pre]
    exact stop
  visit := by
    rw [recover]
    intro j k y m vis
    have hk := (path.edge j k y m vis).1
    refine recordedVisit kernel clears det (code k hk) bound hk (time j k y m vis) ?_
      proj init image (pc j k y m vis) ?_
    · intro a ha
      obtain ⟨z,log,_⟩ := run a ha
      exact ⟨z,log⟩
    intro u hu x op
    exact ⟨⟨u,hu⟩,fun v hv => flagsAt j k y m vis x op u v hu hv⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Recorded
end
