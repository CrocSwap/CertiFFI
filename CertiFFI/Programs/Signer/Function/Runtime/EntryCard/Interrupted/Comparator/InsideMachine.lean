/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Comparator.InsideRun
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Filled
public import CertiFFI.Card.Interrupt.Counted

/-! The comparator, interrupted after its first instruction, given a return to that place. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.InsideMachine
open CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Interrupt.Entry.Interrupted
open CertiFFI.Card.Interrupt.Entry.Interrupted.AfterReturn CertiFFI.Card.Interrupt
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.InsideRun
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Repeated
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard OSWitness.Standard.SealStep OSWitness.Deploy.MemLink
open OSWitness.Standard.SealHardware
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
open CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Comparator (Running)
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Runtime (LaunchRecord SignerFootprint)
open CertiFFI.Programs.Signer.Runtime.Seal CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open CertiFFI.Programs.Signer.Runtime.Seal.Evidence CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open IsaWitness.Std (State)
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open SveV1Closed
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 1000000

attribute [local instance] missingSysValid s3V2Top_Facts
attribute [local instance] modelFacts_ForArch modelFacts_Kit_Memory_Security
attribute [local instance] arch_ArchFacts_Translate arch_ArchFacts_Translate_PropsWalk
attribute [local instance] arch_ArchFacts_Fetch_FetchWord step_S3ExecSet
attribute [local instance] step_S3ExecChain step_S3MemHelpers
attribute [local instance] arch_S3Fetch modelFacts_Add_PairReads
attribute [local instance] arch_ArchFacts_Translate_L2_TopAddr arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] arch_ArchFacts_Translate_L2_TopFrame arch_ArchFacts_Translate_WpDet
attribute [local instance] arch_ArchFacts_Translate_L2_Loop arch_ArchFacts_Translate_L2_Pre
attribute [local instance] arch_ArchFacts_Translate_L2_AFDB arch_ArchFacts_Translate_L2_Igp
attribute [local instance] arch_ArchFacts_Translate_L2_S1Top arch_ArchFacts_Translate_L2_Tail
attribute [local instance] arch_ArchFacts_Fetch_FetchTransport arch_ArchFacts_Fetch_FetchControl
attribute [local instance] s3V2Top_Leaves arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] arch_ArchFacts_Exception_RestoreCompose arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] modelFacts_Model_EndOfDecode arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] step_UserEndFrame modelFacts_Model_LocFrame_Restore
attribute [local instance] step_S3Undef arch_S3ProfileOff
attribute [local instance] arch_S3Interrupt step_S3SyncEnd
attribute [local instance] step_StepFacts arch_ArchFacts_Debug_Config
attribute [local instance] arch_ArchFacts_Exception_AbortHandoff_Part1 arch_ArchFacts_Exception_EntryCatchRuns
attribute [local instance] arch_ArchFacts_Exception_EntryIesbObserved arch_ArchFacts_Exception_EntryInterruptRoutes
attribute [local instance] arch_ArchFacts_Exception_IntHookEl0 arch_Fetch_Receipt_Lo32_Open
attribute [local instance] modelFacts_Model_Regime modelFacts_Model_SimdAccess
attribute [local instance] arch_ArchFacts_Open_Translate_IgpCongr

/-- The state after the first instruction, with the rest of the uninterrupted run. -/
structure Halfway (r : LaunchRecord) (e : LArgs) (k : LinuxK) (s v : State)
    (a0 a1 a2 a3 b0 b1 b2 b3 : VA) (g : Rs) : Prop where
  link : g.x30 = e.ret
  outside : ¬ InLine (ltbImg.start r.base) 35 g.x30
  low : g.x30.toNat < 2 ^ 55
  ready : NoResidual.AtFetch s
  notYet : ¬ CardReturned g.x30 s
  edge : ∀ atomic : Edge, ∃ c st, st.pre = s ∧ st.post = v ∧
    (recordedSys r.main atomic).step k st (some c, .user) k
  config : entryConfig r (SignerFootprint r) (MachineProfile s) k v
  pc : v.regs._PC = ltbImg.start r.base + BitVec.ofNat 64 (4 * 1)
  line : Running (ltbImg.start r.base) a0 a1 a2 a3 b0 b1 b2 b3 g 1 v
  start : Running (ltbImg.start r.base) a0 a1 a2 a3 b0 b1 b2 b3 g 0 s
  cycle : UserCycle Rat Words.invNoLs64 s v
  quiet : QuietPend v.regs
  rest : ∃ ps ks os z, PathOf (user r.main) k v ps ks os k z ∧ CardReturned g.x30 z ∧
    (∀ p ∈ ps, ¬ CardReturned g.x30 p.pre) ∧
    Supported (SignerFootprint r) (entryConfig r (SignerFootprint r) (MachineProfile s)) k ps

theorem halfway {r : LaunchRecord} {e : LArgs} {k : LinuxK} {s : State}
    (init : ComparatorReady r e k s) :
    ∃ v g, Halfway r e k s v e.a.w0.toBitVec e.a.w1.toBitVec e.a.w2.toBitVec e.a.w3.toBitVec
      e.b.w0.toBitVec e.b.w1.toBitVec e.b.w2.toBitVec e.b.w3.toBitVec g := by
  obtain ⟨x, core, access⟩ := init
  obtain ⟨xs, ks, os, t, path, _, done, first, _, _⟩ := lessThanBit r e k s x
  obtain ⟨i, chip⟩ := id core
  have initial := x.initial chip access
  have all := (coverage_iff_supported path done first).mp initial.2
  obtain ⟨a, b, pa, pb, ret⟩ := e
  obtain ⟨env, _, _, _, al, _, entry, sys, _⟩ := x
  have lr : (track s.regs.gpr).x30 = ret := entry.x30
  subst lr
  have pc : s.regs._PC = ltbImg.start r.base :=
    (SvebAbiView.abiView_pc s env.level).symm.trans entry.pc
  have hyp := Comparator.hyp_of_pre (lb := r.base) (img := ltbImg) (pa := pa) (pb := pb)
    (a0 := a.w0.toBitVec) (a1 := a.w1.toBitVec) (a2 := a.w2.toBitVec) (a3 := a.w3.toBitVec)
    (b0 := b.w0.toBitVec) (b1 := b.w1.toBitVec) (b2 := b.w2.toBitVec) (b3 := b.w3.toBitVec)
    ⟨entry, sys, al⟩ pc env.pending
  have line := Comparator.running_start hyp
  have pc0 : s.regs._PC = ltbImg.start r.base + BitVec.ofNat 64 (4 * 0) := by simpa using pc
  have outside := hyp.2.1.1.retLine
  have low := hyp.2.1.1.retLow
  obtain ⟨w, cyc⟩ := steps outside (by decide) pc0 line env.pending
  have out : ¬ CardReturned (track s.regs.gpr).x30 s := fun h => entry.retOut (h.2.symm.trans pc)
  cases path with
  | nil => exact absurd done out
  | @cons _ _ _ _ _ p _ rest ks _ eq step tail =>
    subst eq
    have whole := step
    obtain ⟨rfl, _, _, _, rfl, cy, el, last⟩ := step
    have eqw : w = p.post := by
      have one : SailCycleV42 Rat p.pre w := cyc.1
      have two := cy
      unfold SailCycleV42 at one two
      rw [two] at one
      cases one; rfl
    subst eqw
    have self : Same (SignerFootprint r) k p.pre k p.pre := ⟨rfl, fun _ _ => rfl⟩
    have supply := all p (.head _)
    have cfg := (supply.cycle initial.1 k p initial.1 (.inl rfl) self.near cy el last).2.2
    have off := supply.fetch initial.1 k p initial.1 (.inl rfl) self.near el
    obtain ⟨next, line'⟩ := (Comparator.line_step outside low (by decide) pc0 line cyc).1 (by decide)
    refine ⟨p.post, _, ⟨rfl, outside, low, atFetch line, out,
      fun atomic => ?_, cfg, next, line', line, cyc, Comparator.quiet_step (by decide) line cyc env.pending,
      _, _, _, _, tail, done, fun q h => first q (.tail _ h), fun q h => all q (.tail _ h)⟩⟩
    obtain ⟨c, edge⟩ := recordedStep (atomic := atomic) core whole initial.1 off
    exact ⟨c, p, rfl, rfl, edge⟩

/-- A real return to `v`, ending in `t`. -/
structure Return (v t : State) : Prop where
  resume : ∃ u, Resume Rat u t
  back : Returned v t
  idle : ArmFull.Register.__GIC_Pending.get t.regs = none
  keys : pacKeysOf t = pacKeysOf state
  unmasked : t.regs.PSTATE.I = 0#1

theorem Return.again {v t : State} (h : Return v t) : Return t t :=
  { h with back := ⟨rfl, rfl, rfl,
      fun _ _ => IsaWitness.Std.UserView.LocAlg.copy_self _ _, rfl,
      h.back.notReset, h.back.next, h.back.spe⟩ }

/-- What holds each time the comparator is about to go on. -/
structure Here (e : LArgs) (s v : State) (a0 a1 a2 a3 b0 b1 b2 b3 : VA) (g : Rs) (u : State) :
    Prop where
  config : entryConfig record (SignerFootprint record) (MachineProfile s) kernel u
  same : Same (SignerFootprint record) kernel v kernel u
  pc : u.regs._PC = ltbImg.start record.base + BitVec.ofNat 64 (4 * 1)
  line : Running (ltbImg.start record.base) a0 a1 a2 a3 b0 b1 b2 b3 g 1 u
  quiet : QuietPend u.regs
  «open» : Open u

variable {e : LArgs} {s v u t : State} {a0 a1 a2 a3 b0 b1 b2 b3 : VA} {g : Rs}

theorem Here.profile (h : Here e s v a0 a1 a2 a3 b0 b1 b2 b3 g u) : MachineProfile s u := by
  have c := h.config
  unfold entryConfig EntryY.Config at c
  rw [ite_eq_left (level h.line)] at c
  exact c.1.2

theorem Here.again (h : Here e s v a0 a1 a2 a3 b0 b1 b2 b3 g u) (b : Return u t) :
    Here e s v a0 a1 a2 a3 b0 b1 b2 b3 g t := by
  have side := b.back.side
  have el := level h.line
  have p := b.back.profile h.profile
  have elt := b.back.el.trans el
  refine ⟨b.back.config el h.config, ⟨h.same.regs.trans b.back.user.symm, fun w hw => ?_⟩,
    (same_pc b.back.user.symm el elt).trans h.pc,
    Comparator.Running.returned h.line (by decide) h.pc b.back p, ⟨b.idle, .inl p.early.tge⟩,
    ⟨b.unmasked, (congrArg UserSide.map side).trans h.open.map, fun i hi =>
      (congrFun (congrArg UserSide.mem side) _).trans (h.open.zero i hi)⟩⟩
  refine (h.same.bytes w hw).trans ?_
  change (userMem u w <|> OSWitness.Linux.space.stored kernel w) =
    (userMem t w <|> OSWitness.Linux.space.stored kernel w)
  rw [show userMem t = userMem u from congrArg UserSide.mem side]

/-- One interruption after the first instruction. -/
theorem one (D : DeploymentConstraints record.os) (init : ComparatorReady record e kernel s)
    (h : Here e s v a0 a1 a2 a3 b0 b1 b2 b3 g u) (b : Return u t) :
    ∃ x, Round record D (SignerFootprint record) (entryControls (MachineProfile s))
      (Here e s v a0 a1 a2 a3 b0 b1 b2 b3 g) kernel u t (arrival u) (handled u t) x := by
  have again := h.again b
  have el := level h.line
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, aligned, _, _, bt⟩ := h.line.1.2
  have pc0 := pc init
  refine filled D h.config el bt h.open.unmasked aligned ?_ (atFetch h.line) h.open.map h.open.zero
    b.back.side b.keys again.config (level again.line) b.resume again
  intro i hi
  rw [h.pc]
  have f := init.1.footprint (record.base + CertiFFI.Programs.Signer.Runtime.ltbOff +
    BitVec.ofNat 64 (4 + i)) (.inl ⟨4 + i, by omega, rfl⟩)
  have q : ltbImg.start record.base + BitVec.ofNat 64 (4 * 1) + BitVec.ofNat 64 i =
      record.base + CertiFFI.Programs.Signer.Runtime.ltbOff + BitVec.ofNat 64 (4 + i) := by
    change record.base + CertiFFI.Programs.Signer.Runtime.ltbOff + _ + _ = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [q]; exact f

/-- The kernel steps of `n` rounds. -/
theorem sources {r : LaunchRecord} {D : DeploymentConstraints r.os} {P : VA → Prop}
    {controls Ready : State → Prop} {k : LinuxK} {n : Nat} {s t : State}
    {steps : List (RunStep × V1ProcessFrame.Source)} (h : Rounds r D P controls Ready k n s steps t) :
    ∃ es : List State, es.length = n ∧
      steps.map (·.2) = es.flatMap fun e => [.environment, .entry e] :=
  Repeated.sources h

/-- After each entry step of the rounds the processor is back at EL0. -/
theorem levels {D : DeploymentConstraints record.os} {n : Nat} {p q : State}
    {steps : List (RunStep × V1ProcessFrame.Source)}
    (h : Rounds record D (SignerFootprint record) (entryControls (MachineProfile s))
    (Here e s v a0 a1 a2 a3 b0 b1 b2 b3 g) kernel n p steps q) :
    ∀ a ∈ steps, ∀ x, a.2 = .entry x → a.1.post.regs.PSTATE.EL = 0#2 := by
  induction h with
  | done => simp
  | @round _ _ _ _ _ _ _ _ one _ ih =>
    intro a mem x eq
    rcases List.mem_cons.mp mem with rfl | mem
    · cases eq
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (congrArg (fun z : State => z.regs.PSTATE.EL) one.stop).trans (level one.again.line)
    · exact ih a mem x eq

/-- One machine, on which the comparator is interrupted `n` times after its first instruction, for
every `n`, given one return `t` to that place. The first step ends in `v`, and every interrupt step
ends in `t`. -/
theorem oneMachine (D : DeploymentConstraints record.os) (C : ChipMemConfig)
    (init : ComparatorReady record e kernel s)
    (half : Halfway record e kernel s v a0 a1 a2 a3 b0 b1 b2 b3 g) (o : Open v)
    (b : Return v t) :
    ∃ M : RealSys, Physical record D M C s ∧ ∀ n,
      ∃ xs ks ls u, RealPath M kernel s xs ks ls kernel u ∧ Fetches xs ls ∧
        arrivals xs (ls.map Prod.snd) = n ∧
        (∃ us : List V1ProcessFrame.Source, (∀ o ∈ us, o = .user) ∧
          Interrupts n [.user] us xs (ls.map Prod.snd)) ∧
        CardReturned e.ret u ∧
        (∃ st, xs[0]? = some st ∧ st.pre = s ∧ st.post = v) ∧
        (∀ a ∈ xs.zip (ls.map Prod.snd), ∀ x, a.2 = .entry x → a.1.post = t) ∧
        (∀ st ∈ xs, ¬ CardReturned e.ret st.pre) ∧ Observed xs ls ∧
        resultFrame record kernel s (SignerFootprint record) 0
          (fun w => w = (e.a.lessThanBit e.b).toBitVec) kernel u ∧
        noDelta xs (ls.map Prod.snd) := by
  have h0 : Here e s v a0 a1 a2 a3 b0 b1 b2 b3 g v :=
    ⟨half.config, ⟨rfl, fun _ _ => rfl⟩, half.pc, half.line, half.quiet, o⟩
  have h1 := h0.again b
  obtain ⟨x, round⟩ := one D init h0 b
  obtain ⟨y, more⟩ := one D init h1 b.again
  let edges : List (RunStep × V1ProcessFrame.Source) := [(arrival v, .environment), (handled v t, .entry x),
    (arrival t, .environment), (handled t t, .entry y)]
  let Ready := Here e s v a0 a1 a2 a3 b0 b1 b2 b3 g
  have stay : ∀ n, ∃ steps, (∀ a ∈ steps, a ∈ edges) ∧
      Rounds record D (SignerFootprint record) (entryControls (MachineProfile s)) Ready kernel
        n t steps t := by
    intro n
    induction n with
    | zero => exact ⟨[], by simp, .done t⟩
    | succ n ih =>
      obtain ⟨steps, sub, rs⟩ := ih
      refine ⟨_, ?_, .round more rs⟩
      intro a mem
      rcases List.mem_cons.mp mem with rfl | mem
      · simp [edges]
      rcases List.mem_cons.mp mem with rfl | mem
      · simp [edges]
      · exact sub a mem
  have any : ∀ n, ∃ w steps, (∀ a ∈ steps, a ∈ edges) ∧
      Rounds record D (SignerFootprint record) (entryControls (MachineProfile s)) Ready kernel
        n v steps w := by
    intro n
    cases n with
    | zero => exact ⟨v, [], by simp, .done v⟩
    | succ n =>
      obtain ⟨steps, sub, rs⟩ := stay n
      refine ⟨t, _, ?_, .round round rs⟩
      intro a mem
      rcases List.mem_cons.mp mem with rfl | mem
      · simp [edges]
      rcases List.mem_cons.mp mem with rfl | mem
      · simp [edges]
      · exact sub a mem
  have phys : Physical record D (recordedSys record.main (edgesOf kernel edges)) C s := by
    apply recordedPhysical D C
    rintro a st src c ⟨rfl, rfl, mem⟩
    simp only [edges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
    rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact round.arrived
    · exact round.handled
    · exact more.arrived
    · exact more.handled
  refine ⟨_, phys, fun n => ?_⟩
  obtain ⟨w, steps, sub, rounds⟩ := any n
  have hw : Ready w := rounds.ready h0
  obtain ⟨ps, _, _, z, ref, done, first, all⟩ := half.rest
  obtain ⟨ys, qs, ms, u, path, users, cleans, ret, before⟩ :=
    goesOn (atomic := edgesOf kernel edges) half.outside half.low init.2.1 ref done first all
      half.config hw.config hw.same (.inr ⟨1, by decide, hw.pc, hw.line, hw.quiet⟩)
  obtain ⟨ks, middle⟩ := rounds.before (M := recordedSys record.main (edgesOf kernel edges))
    (fun a mem => .inr ⟨rfl, rfl, rfl, sub a mem⟩) path
  obtain ⟨c, st, pre, post, edge⟩ := half.edge (edgesOf kernel edges)
  rw [← post] at middle
  have whole := PathOf.cons pre edge middle
  have out : ∀ q, Ready q → q.regs._PC ≠ g.x30 := fun q hq eq =>
    half.outside ⟨1, by decide, eq.symm.trans hq.pc⟩
  rw [half.link] at out ret before
  have notYet := half.notYet
  rw [half.link] at notYet
  have early : ∀ q ∈ st :: (steps.map (·.1) ++ ys), ¬ CardReturned e.ret q.pre := by
    intro q mem
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [pre]; exact notYet
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨a, at_, rfl⟩ := List.mem_map.mp mem
      exact rounds.waiting out h0 a at_
    · exact before q mem
  have fetch : Fetches (st :: (steps.map (·.1) ++ ys))
      ((some c, .user) :: (steps.map (fun a => (none, a.2)) ++ ms)) := by
    intro i q label pos obs
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at pos
      subst pos
      intro _
      rw [pre]; exact half.ready
    | succ i =>
      simp only [List.getElem?_cons_succ] at pos obs
      by_cases lt : i < steps.length
      · rw [List.getElem?_append_left (by simpa using lt)] at pos obs
        simp only [List.getElem?_map, List.getElem?_eq_getElem lt, Option.map_some,
          Option.some.injEq] at pos obs
        subst pos obs
        exact rounds.fetches _ (List.getElem_mem lt)
      · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_lt lt)] at pos
        exact fun _ => cleans q (List.mem_of_getElem? pos)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, results⟩ :=
    ((comparatorResult record kernel s e ⟨init.1, init.2.1⟩ init.2.2).actual _ D C phys).1
  obtain ⟨seen, _, _, result, still⟩ := results _ _ _ _ _ whole fetch ret early
  have plain : ∀ o ∈ ms.map Prod.snd, o = .user := by
    intro o mem
    obtain ⟨a, at_, rfl⟩ := List.mem_map.mp mem
    exact users a at_
  have labels : ((some c, V1ProcessFrame.Source.user) :: (steps.map (fun a => ((none : Option CycleObs), a.2)) ++
      ms)).map Prod.snd = .user :: (steps.map (·.2) ++ ms.map Prod.snd) := by simp
  refine ⟨_, _, _, u, whole, fetch, ?_, ⟨ms.map Prod.snd, plain, ?_⟩, ret, ⟨st, rfl, pre, post⟩, ?_,
    early, seen, result, still⟩
  · rw [labels]
    have count := rounds.count ys _ plain
    unfold arrivals at count ⊢
    simpa using count
  · rw [labels]
    obtain ⟨es, len, eq⟩ := InsideMachine.sources rounds
    refine ⟨⟨es, len, by simp [eq]⟩, ?_⟩
    intro a mem x' eq'
    simp only [List.zip_cons_cons, List.mem_cons] at mem
    rcases mem with rfl | mem
    · cases eq'
    rw [List.zip_append (by simp), List.zip_map', List.map_id'] at mem
    rcases List.mem_append.mp mem with mem | mem
    · exact InsideMachine.levels rounds a mem x' eq'
    · have := plain a.2 (List.of_mem_zip mem).2
      rw [this] at eq'; cases eq'
  · rw [labels]
    intro a mem x' eq'
    simp only [List.zip_cons_cons, List.mem_cons] at mem
    rcases mem with rfl | mem
    · cases eq'
    rw [List.zip_append (by simp), List.zip_map', List.map_id'] at mem
    rcases List.mem_append.mp mem with mem | mem
    · have at_ := sub a mem
      simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at at_
      rcases at_ with rfl | rfl | rfl | rfl
      · cases eq'
      · rfl
      · cases eq'
      · rfl
    · have := plain a.2 (List.of_mem_zip mem).2
      rw [this] at eq'; cases eq'

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.InsideMachine
end
