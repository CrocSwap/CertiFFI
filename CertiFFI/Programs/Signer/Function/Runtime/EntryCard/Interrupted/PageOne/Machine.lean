/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.AfterMove
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.Listing
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.Return
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Filled
public import CertiFFI.Card.Interrupt.Counted
public import CertiFFI.Programs.Signer.Function.Card.EntryInterrupted

/-! One machine and, for every `n`, a run with `n` interrupts between the two instructions. -/

@[expose] public noncomputable section
open CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Interrupt.Entry.Interrupted

open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open Sail ArmFull ArmFull.Functions
open IsaWitness.Forms.Impl
open IsaWitness.Release.Export.FormInventory (fullInventory)
open OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 300000
open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
attribute [local instance] SveV1Closed.missingSysValid SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
local notation "I₀" => (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))

attribute [local instance] SveV1Closed.s3V2Top_Facts
attribute [local instance] SveV1Closed.modelFacts_ForArch
attribute [local instance] SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] SveV1Closed.step_S3ExecSet
attribute [local instance] SveV1Closed.step_S3ExecChain
attribute [local instance] SveV1Closed.step_S3MemHelpers
attribute [local instance] SveV1Closed.arch_S3Fetch
attribute [local instance] SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] SveV1Closed.s3V2Top_Leaves
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] SveV1Closed.modelFacts_Model_EndOfDecode
attribute [local instance] SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] SveV1Closed.step_UserEndFrame
attribute [local instance] SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] SveV1Closed.step_S3Undef
attribute [local instance] SveV1Closed.arch_S3ProfileOff
attribute [local instance] SveV1Closed.arch_S3Interrupt
attribute [local instance] SveV1Closed.step_S3SyncEnd
attribute [local instance] SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr
open IsaWitness.Release.Export.CodeFetchView (codeWord)
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open S3Rebuild S3RebuildCfg.CfgCarry

local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  IsaWitness.Release.s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl
open Forms.LogicalShift S3RebuildStart CycleKeepsUserOk
open IsaWitness.Release.Export.CodeFetchView (CodeAtPC)

namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne
open CertiFFI.Programs.Signer.Runtime.Seal
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Walk CertiFFI.Card.Interrupt
open OSWitness.Standard OSWitness.Linux
open IsaWitness.Std (State)
open IsaWitness.Chip
open IsaWitness.Forms.Impl.Forms
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)

open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
open IsaWitness.Cycle.Proof.User.Translation (ReadDescDisjoint)

open CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join (kernel record)
open CertiFFI.Programs.Signer.Runtime (SignerFootprint)
open IsaWitness.Std.Regime CertiFFI.Card.Execution.Assumptions

open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard OSWitness.Deploy
open OSWitness.Standard.SealStep OSWitness.Deploy.MemLink OSWitness.Standard.SealHardware
open IsaWitness.Std.MemModel CertiFFI.Card.Interrupt
open CertiFFI.Programs.Signer.Runtime.Seal.Evidence
open CertiFFI.Programs.Signer.Function.Card.LessThanBit (CardReturned)

abbrev P : VA → Prop := SignerFootprint record
abbrev controls : State → Prop := entryControls (MachineProfile sB)
/-- The thread stands before `ret`, with the result already in X0. -/
structure Ready1 (s : State) : Prop where
  stand : At P sB s kernel (pcA + 4#64) retWord
  link : s.regs.gpr[30] = entry
  value : s.regs.gpr[0] = 42#64

/-- What an interrupt needs of the state it arrives in. -/
structure Open (s : State) : Prop where
  ready : Ready1 s
  unmasked : s.regs.PSTATE.I = 0#1
  map : userMap s = userMap state
  zero : ∀ i < 8, userMem s (ProcessChecks.base + 8 + BitVec.ofNat 64 i) = some 0

/-- THE OPEN INPUT: what the return from the kernel leaves in `t`, for the interrupted `s`. -/
structure Back (s t : State) : Prop where
  resume : ∃ u, Resume Rat u t
  view : userSide t = userSide s
  keys : pacKeysOf t = pacKeysOf state
  unmasked : t.regs.PSTATE.I = 0#1
  stand : At P sB t kernel (pcA + 4#64) retWord

theorem configOf {s : State} {pc : BitVec 64} {w : BitVec 32} (h : At P sB s kernel pc w) :
    entryConfig record P (MachineProfile sB) kernel s := by
  unfold entryConfig EntryY.Config
  rw [ite_eq_left h.ready.el]
  exact ⟨⟨h.el0,h.profile⟩,h.access⟩

theorem gprOf {s t : State} (es : s.regs.PSTATE.EL = 0#2) (et : t.regs.PSTATE.EL = 0#2)
    (view : userSide t = userSide s) : t.regs.gpr = s.regs.gpr := by
  have h := congrArg (fun x : UserSide => x.regs.gpr) view
  simp only [userSide,OSWitness.Machine.userRegs,es,et,beq_self_eq_true,↓reduceIte] at h
  apply Vector.ext
  intro i hi
  have g := congrFun h ⟨i,hi⟩
  simpa [projRegs] using g

theorem Open.back {s t : State} (h : Open s) (b : Back s t) : Open t where
  ready := by
    have g := gprOf h.ready.stand.ready.el b.stand.ready.el b.view
    exact ⟨b.stand, by simp only [g]; exact h.ready.link, by simp only [g]; exact h.ready.value⟩
  unmasked := b.unmasked
  map := (congrArg UserSide.map b.view).trans h.map
  zero i hi := (congrFun (congrArg UserSide.mem b.view) _).trans (h.zero i hi)

theorem Back.same {s t : State} (b : Back s t) : Back t t := { b with view := rfl }

theorem one {s t : State} (D : DeploymentConstraints record.os) (o : Open s) (b : Back s t) :
    ∃ x, Round record D P controls Ready1 kernel s t (arrival s) (handled s t) x := by
  have pc := o.ready.stand.ready.atPC
  refine filled D (configOf o.ready.stand) o.ready.stand.ready.el o.ready.stand.bt o.unmasked ?_ ?_
    (atFetch o.ready.stand.ready) o.map o.zero b.view b.keys (configOf b.stand) b.stand.ready.el
    b.resume (o.back b).ready
  · rw [pc]; decide +kernel
  · intro i hi
    rw [pc]
    have h := covers (4 + i) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h; exact h

/-- The start state has the mapping and the zero bytes of the signer witness. -/
theorem sB_zero : ∀ i < 8, userMem sB (ProcessChecks.base + 8 + BitVec.ofNat 64 i) = some 0 := by
  intro i hi
  have num : ∀ j : Fin 8, let v := ProcessChecks.base + 8 + BitVec.ofNat 64 j.val
      (pageClass (page v)).isSome = true ∧ virtualByte v = 0 ∧ untag v < 2^31 ∧
        vpn v * 4096 = page v ∧
      0x400510804 ≤ physAt v ∧ isMMIO (physAt v) = false := by decide +kernel
  obtain ⟨cls, val, low, pg, far, io⟩ := num ⟨i,hi⟩
  generalize ProcessChecks.base + 8 + BitVec.ofNat 64 i = v at cls val low pg far io ⊢
  have pa : el0ReadPA? s0 v = some (physAt v) := by
    have eq : el0ReadPA? s0 v = el0ReadPA? state v := by simp only [el0ReadPA?, cfgEq, memEq]
    rw [eq]
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp cls
    exact (views (bt := .seal) low (by rw [pg]; exact hc)).1
  obtain ⟨new, old⟩ := same.byte pa io
  have base : el0ReadByte? s0 v = some 0 := by
    have r := (readback.mem cls).trans (congrArg some val)
    have eq := (viewsEq (s := state) (t := s0) s0_mem cfgEq v).2
    exact eq.trans r
  change el0ReadByte? sB v = some 0
  rw [new, sB_mem, patch_other _ _ (.inr far), ← old]
  exact base
theorem sB_map : userMap sB = userMap state := funext fun v =>
  (same.map v).trans (viewsEq (s := state) (t := s0) s0_mem cfgEq v).1

theorem openMov {s1 : State} (a : After s1) : Open s1 where
  ready := ⟨a.at1, (result42 a).2, (result42 a).1⟩
  unmasked := a.irqOpen
  map := a.map.trans sB_map
  zero i hi := (congrFun a.bytes _).trans (sB_zero i hi)

/-- One instruction as a step of the recorded machine. -/
def step (s u : State) : RunStep := ⟨record.main,false,.cycle,s,u⟩
theorem edge {atomic : Edge} {s u : State} {pc : BitVec 64} {w : BitVec 32}
    (h : At P sB s kernel pc w)
    (cyc : SailCycleV42 Rat s u) (el : u.regs.PSTATE.EL = 0#2)
    (bytes : ∀ v, userMem s v = userMem u v)
    (nr : CardNoRetry.NonRaiserWord w = true) (plain : w.extractLsb' 12 20 ≠ 0xD69F0#20)
    (low : pc.toNat + 4 ≤ 2^55) (cov : ∀ i < 4, P (pc + BitVec.ofNat 64 i))
    (row : RowEvidence P (step s u) w → FullResidue sB P (step s u) w) :
    ∃ c, (recordedSys record.main atomic).step kernel (step s u) (some c,.user) kernel := by
  have e : cycleEdge record.main kernel (step s u) .user kernel :=
    ⟨rfl,rfl,rfl,rfl,rfl,cyc,h.ready.el,el⟩
  have ref : Reference P (step s u) w := Reference.ofReady h.ready e low cov
  have ev : RowEvidence P (step s u) w :=
    RowEvidence.ofReady ref h.ready (fun j _ => bytes _) h.bt (.inl nr) plain
  have form := liveForm (tid := record.tidOf record.main) (k := kernel) (entry :=
    sB) ev (row ev) startCore
  have cfg := configOf h
  have off := (form cfg kernel s cfg (.inl rfl) ⟨rfl, fun _ _ => .inl rfl⟩ h.ready.el).1
  exact recordedStep (P := P) ⟨_,startCore⟩ e cfg off

theorem movEdge {atomic : Edge} {s1 : State} (mov : SailCycleV42 Rat sB s1) (a : After s1) :
    ∃ c, (recordedSys record.main atomic).step kernel (step sB s1) (some c,.user) kernel :=
  edge startAt mov a.at1.ready.el (fun v => (congrFun a.bytes v).symm) movNR (by decide +kernel)
    (by decide +kernel) (fun i hi => covers i (by omega)) fun _ => by
      have site : SiteProof P (step sB s1) movWord := by
        intro m a _ _ _ _ g _
        exact (movSite g.kit g.reads g.bt).atInput g.kit a
      exact .inl (.inl site.residue)

/-- The return of the function from any state that stands before `ret`. -/
theorem retEdge {atomic : Edge} {s : State} (h : Ready1 s) :
    ∃ u c, (recordedSys record.main atomic).step kernel (step s u) (some c,.user) kernel ∧
      CardReturned entry u ∧ u.regs.gpr[0] = 42#64 := by
  have cov : ∀ j < 4, P (pcA + 4#64 + BitVec.ofNat 64 j) := by
    intro i hi
    have h := covers (4 + i) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h; exact h
  obtain ⟨u, cyc, el, pc, gpr, _, _, post⟩ := retCycle (tid := 0) h.stand startCore cov h.link
  have row : BranchWord retWord := .ret (by decide +kernel)
  obtain ⟨c, st⟩ := edge (atomic := atomic) h.stand cyc el
    (fun v => ((post.frame v).trans (byteReset s v)).symm) retNR (by decide +kernel)
      (by decide +kernel) cov
    fun _ => .inl (.inl row.residue)
  exact ⟨u, c, st, ⟨el,pc⟩, by simp only [gpr]; exact h.value⟩

theorem away {pc : BitVec 64} {w : BitVec 32} {s : State} (h : At P sB s kernel pc w)
    (ne : pc ≠ entry) :
    s.regs._PC ≠ entry := by rw [h.ready.atPC]; exact ne

open CertiFFI.Card.Interrupt (Interrupts)

theorem sources {n : Nat} {D : DeploymentConstraints record.os} {s t : State}
    {steps : List (RunStep × V1ProcessFrame.Source)}
    (h : Rounds record D P controls Ready1 kernel n s steps t) :
    ∃ es : List State, es.length = n ∧
      steps.map (·.2) = es.flatMap (fun e => [.environment, .entry e]) := by
  induction h with
  | done => exact ⟨[], rfl, rfl⟩
  | @round _ _ _ _ _ _ e _ _ _ ih =>
    obtain ⟨es, len, eq⟩ := ih
    exact ⟨e :: es, by simp [len], by simp [eq]⟩

theorem landings {n : Nat} {D : DeploymentConstraints record.os} {s t : State}
    {steps : List (RunStep × V1ProcessFrame.Source)}
    (h : Rounds record D P controls Ready1 kernel n s steps t) :
    ∀ a ∈ steps, ∀ e, a.2 = .entry e → a.1.post.regs.PSTATE.EL = 0#2 := by
  induction h with
  | done => intro a mem; cases mem
  | round one _ ih =>
    intro a mem e src
    rcases List.mem_cons.mp mem with rfl | mem
    · cases src
    rcases List.mem_cons.mp mem with rfl | mem
    · change (_ : RunStep).post.regs.PSTATE.EL = 0#2
      rw [one.stop]; exact one.again.stand.ready.el
    · exact ih a mem e src

/-- The first step after the rounds' start begins in their start state. -/
theorem begins {n : Nat} {D : DeploymentConstraints record.os} {s t : State}
    {steps : List (RunStep × V1ProcessFrame.Source)}
    (h : Rounds record D P controls Ready1 kernel n s steps t) (u : State) :
    (steps.map (·.1) ++ [step t u])[0]?.map RunStep.pre = some s := by
  cases h with
  | done => rfl
  | round one _ => exact congrArg some one.start

/-- A run of the pair with `n` interrupts between the two instructions. -/
theorem onMachine {n : Nat} {s1 t w : State} {D : DeploymentConstraints record.os}
    {steps : List (RunStep × V1ProcessFrame.Source)} (atomic : Edge)
    (mov : SailCycleV42 Rat sB s1) (inside : ∀ a ∈ steps, atomic kernel a.1 a.2 kernel)
    (rounds : Rounds record D P controls Ready1 kernel n s1 steps t)
    (ends : ∀ a ∈ steps, ∀ e, a.2 = .entry e → a.1.post = w) :
    ∃ xs ks ls u, RealPath (recordedSys record.main atomic) kernel sB xs ks ls kernel u ∧
      Fetches xs ls ∧ arrivals xs (ls.map Prod.snd) = n ∧
        Interrupts n [.user] [.user] xs (ls.map Prod.snd) ∧ CardReturned entry u ∧
      (∀ st ∈ xs, ¬ CardReturned entry st.pre) ∧ u.regs.gpr[0] = 42#64 ∧
        xs[1]?.map RunStep.pre = some s1 ∧
        ∀ a ∈ List.zip xs (ls.map Prod.snd), ∀ e, a.2 = .entry e → a.1.post = w := by
  have a := afterMov.2 s1 mov
  have init := (openMov a).ready
  have last := rounds.ready init
  obtain ⟨c, first⟩ := movEdge (atomic := atomic) mov a
  obtain ⟨u, d, ret, done, value⟩ := retEdge (atomic := atomic) last
  obtain ⟨ks, mid⟩ := rounds.before (M := recordedSys record.main atomic)
    (fun x mem => .inr ⟨rfl,inside x mem⟩)
    (.cons (st := step t u) rfl ret (.nil kernel u))
  have whole := OSWitness.Standard.SealStep.PathOf.cons (st := step sB s1) rfl first mid
  have out : ∀ v, Ready1 v → v.regs._PC ≠ entry := fun v h => away h.stand (by decide +kernel)
  refine ⟨_,_,_,u,whole,?_,?_,?_,done,?_,value,begins rounds u,?_⟩
  · intro i st label pos obs
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at pos
      subst pos
      exact fun _ => atFetch startAt.ready
    | succ i =>
      simp only [List.getElem?_cons_succ] at pos obs
      by_cases lt : i < steps.length
      · rw [List.getElem?_append_left (by simpa using lt)] at pos obs
        simp only [List.getElem?_map, List.getElem?_eq_getElem lt, Option.map_some,
          Option.some.injEq] at pos obs
        subst pos obs
        exact rounds.fetches _ (List.getElem_mem lt)
      · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_lt lt)] at pos
        have mem := List.mem_of_getElem? pos
        simp only [List.mem_singleton] at mem
        subst mem
        exact fun _ => atFetch last.stand.ready
  · have labels : (((some c : Option CycleObs),V1ProcessFrame.Source.user) ::
        (steps.map (fun a =>
          ((none : Option CycleObs),a.2)) ++ [(some d,V1ProcessFrame.Source.user)])).map Prod.snd =
        V1ProcessFrame.Source.user :: (steps.map (·.2) ++ [V1ProcessFrame.Source.user]) := by simp
    rw [labels]
    have count := rounds.count [step t u] [V1ProcessFrame.Source.user] (by simp)
    unfold arrivals at count ⊢
    simpa using count
  · obtain ⟨es, len, eq⟩ := sources rounds
    refine ⟨⟨es, len, by simp [← eq, Function.comp_def]⟩, ?_⟩
    have z : ∀ l : List (RunStep × V1ProcessFrame.Source),
      List.zip (l.map (·.1)) (l.map (·.2)) = l := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih => simp only [List.map_cons, List.zip_cons_cons, ih]
    have labels : (((some c : Option CycleObs),V1ProcessFrame.Source.user) ::
        (steps.map (fun a =>
          ((none : Option CycleObs),a.2)) ++ [(some d,V1ProcessFrame.Source.user)])).map Prod.snd =
        V1ProcessFrame.Source.user :: (steps.map (·.2) ++ [V1ProcessFrame.Source.user]) := by simp
    rw [labels, List.zip_cons_cons, List.zip_append (by simp), z]
    intro x mem e src
    rcases List.mem_cons.mp mem with rfl | mem
    · cases src
    rcases List.mem_append.mp mem with mem | mem
    · exact landings rounds x mem e src
    · simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at mem
      subst mem; cases src
  · intro st mem back
    rcases List.mem_cons.mp mem with rfl | mem
    · exact away startAt (by decide +kernel) back.2
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨x,at_,rfl⟩ := List.mem_map.mp mem
      exact rounds.waiting out init x at_ back
    · simp only [List.mem_singleton] at mem
      subst mem
      exact out _ last back.2
  · have z : ∀ l : List (RunStep × V1ProcessFrame.Source),
    List.zip (l.map (·.1)) (l.map (·.2)) = l := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih => simp only [List.map_cons, List.zip_cons_cons, ih]
    have labels : (((some c : Option CycleObs),V1ProcessFrame.Source.user) ::
        (steps.map (fun a =>
          ((none : Option CycleObs),a.2)) ++ [(some d,V1ProcessFrame.Source.user)])).map Prod.snd =
        V1ProcessFrame.Source.user :: (steps.map (·.2) ++ [V1ProcessFrame.Source.user]) := by simp
    rw [labels, List.zip_cons_cons, List.zip_append (by simp), z]
    intro x mem e src
    rcases List.mem_cons.mp mem with rfl | mem
    · cases src
    rcases List.mem_append.mp mem with mem | mem
    · exact ends x mem e src
    · simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at mem
      subst mem; cases src

/-- ONE machine, on which the pair is interrupted any number of times and returns. -/
theorem joint {s1 t : State} (D : DeploymentConstraints record.os) (C : ChipMemConfig)
    (mov : SailCycleV42 Rat sB s1) (b : Back s1 t) :
    ∃ M : RealSys, Machine record D P controls M C ∧ ∀ n,
      ∃ xs ks ls u, RealPath M kernel sB xs ks ls kernel u ∧ Fetches xs ls ∧
        arrivals xs (ls.map Prod.snd) = n ∧ Interrupts n [.user] [.user] xs (ls.map Prod.snd) ∧
          CardReturned entry u ∧
        (∀ st ∈ xs, ¬ CardReturned entry st.pre) ∧ u.regs.gpr[0] = 42#64 ∧
        xs[1]?.map RunStep.pre = some s1 ∧
        ∀ a ∈ List.zip xs (ls.map Prod.snd), ∀ e, a.2 = .entry e → a.1.post = t := by
  have o := openMov (afterMov.2 s1 mov)
  obtain ⟨x,first⟩ := one D o b
  obtain ⟨y,next⟩ := one D (o.back b) b.same
  let edges : List (RunStep × V1ProcessFrame.Source) :=
    [(arrival s1,.environment),(handled s1 t,.entry x),
    (arrival t,.environment),(handled t t,.entry y)]
  have stay : ∀ n, ∃ steps, (∀ a ∈ steps, a ∈ edges) ∧
      Rounds record D P controls Ready1 kernel n t steps t := by
    intro n
    induction n with
    | zero => exact ⟨[],by simp,.done t⟩
    | succ n ih =>
      obtain ⟨steps,sub,rs⟩ := ih
      refine ⟨_,?_,.round next rs⟩
      intro a mem
      rcases List.mem_cons.mp mem with rfl | mem
      · simp [edges]
      rcases List.mem_cons.mp mem with rfl | mem
      · simp [edges]
      · exact sub a mem
  have phys : Machine record D P controls (recordedSys record.main (edgesOf kernel edges)) C := by
    apply recordedMachine C
    rintro a st src c ⟨rfl,rfl,mem⟩
    simp only [edges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact first.arrived
    · exact first.handled
    · exact next.arrived
    · exact next.handled
  have ends : ∀ a ∈ edges, ∀ e, a.2 = .entry e → a.1.post = t := by
    intro a mem e src
    simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · cases src
    · rfl
    · cases src
    · rfl
  refine ⟨_,phys,fun n => ?_⟩
  cases n with
  | zero => exact onMachine (D := D) _ mov (steps := []) (by simp) (.done s1) (by simp)
  | succ n =>
    obtain ⟨steps,sub,rs⟩ := stay n
    have sub' : ∀ a ∈ (arrival s1,V1ProcessFrame.Source.environment) ::
      (handled s1 t,.entry x) :: steps,
        a ∈ edges := by
      intro a mem
      rcases List.mem_cons.mp mem with rfl | mem
      · simp [edges]
      rcases List.mem_cons.mp mem with rfl | mem
      · simp [edges]
      · exact sub a mem
    exact onMachine _ mov (fun a mem => ⟨rfl,rfl,sub' a mem⟩) (.round first rs) (fun a mem => ends a
      (sub' a mem))
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne
