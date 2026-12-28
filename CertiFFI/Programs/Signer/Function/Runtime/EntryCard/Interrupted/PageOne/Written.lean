/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.Theorem
public import CertiFFI.Card.Entry.InterruptedShared
public import CertiFFI.Card.Interrupt.Entry.Interrupted.OthersWrite
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.AfterMove
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.Listing
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.Return
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Filled
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.RoundMachine
public import CertiFFI.Card.Interrupt.Counted
public import CertiFFI.Programs.Signer.Function.Card.EntryInterrupted

/-! As Theorem.lean, and others write one byte outside the declared memory before the return instruction runs. -/

open IsaWitness.Release.Export.S3Rebuild (NextWordFacts)
open IsaWitness.Release.Export.S3RebuildCfg (cfgCarry_of_agree cfgCarry_of_hyp rebuildLocs)
open IsaWitness.Release.Export.SvebM1b (fetchScopeAt)
open IsaWitness.Release.Export.CycleKeepsUserOk (userP_det)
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
open S3RebuildMem CycleKeepsUser IsaWitness.Release.Export.Assumptions
open IsaWitness.Std.Cycle.InstrFrame IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Release IsaWitness.Release.Export IsaWitness.Std.Regime
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Interrupt (Interrupts)
open CertiFFI.Card.Entry.Interrupted
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne.Written
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
local notation "I₀" => (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Facts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecSet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecChain
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Fetch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_EndOfDecode
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_UserEndFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3Undef
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3ProfileOff
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Interrupt
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3SyncEnd
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr
open IsaWitness.Release.Export.CodeFetchView (codeWord)
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open S3Rebuild IsaWitness.Release.Export.S3RebuildCfg.CfgCarry

local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  IsaWitness.Release.s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl
open Forms.LogicalShift S3RebuildStart CycleKeepsUserOk
open IsaWitness.Release.Export.CodeFetchView (CodeAtPC)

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
open IsaWitness.Std.Regime IsaWitness.Release.Export.Assumptions

open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard OSWitness.Deploy
open OSWitness.Standard.SealStep OSWitness.Deploy.MemLink OSWitness.Standard.SealHardware
open IsaWitness.Std.MemModel CertiFFI.Card.Interrupt
open CertiFFI.Programs.Signer.Runtime.Seal.Evidence

/-- The declared memory of this example: the eight bytes of the two instructions, and nothing else. -/
abbrev P : VA → Prop := fun v => ∃ i < 8, v = pcA + BitVec.ofNat 64 i
theorem inside : ∀ j < 8, P (pcA + BitVec.ofNat 64 j) := fun j hj => ⟨j, hj, rfl⟩
theorem insideRet : ∀ j < 4, P (pcA + 4#64 + BitVec.ofNat 64 j) := by
  intro i hi
  have h := inside (4 + i) (by omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h; exact h
theorem smaller : ∀ v, P v → SignerFootprint record v := by
  rintro _ ⟨i, hi, rfl⟩; exact covers i hi

theorem closedMono {F G : VA → Prop} (sub : ∀ v, F v → G v) {v : VA} (h : TagClosed F v) : TagClosed G v := by
  obtain ⟨y, hy, eq⟩ := h; exact ⟨y, sub y hy, eq⟩
theorem accessMono {F G : VA → Prop} {k : LinuxK} {s : State} (sub : ∀ v, F v → G v)
    (a : EntryY.AccessOK G k s) : EntryY.AccessOK F k s where
  read v p h := a.read v p (sub v h)
  fetch v p h := a.fetch v p (sub v h)
  write v p h := a.write v p (sub v h)
  ram v p h := a.ram v p (sub v h)
  aliases v w p h := a.aliases v w p (h.imp (sub v) (sub w))
  tags v w p q h := a.tags v w p q (sub v h)
  tables := a.tables
theorem atMono {F G : VA → Prop} {e s : State} {k : LinuxK} {pc : BitVec 64} {w : BitVec 32}
    (sub : ∀ v, F v → G v) (h : At G e s k pc w) : At F e s k pc w :=
  ⟨h.ready, h.small, h.sep, h.bt, h.el0, h.profile, accessMono (fun _ => closedMono sub) h.access⟩

/-- A state before an instruction stays one when others write a byte that is in no page table and not in the declared
memory. -/
theorem atWritten {F : VA → Prop} {e s : State} {k : LinuxK} {pc : BitVec 64} {w : BitVec 32} {q : Nat} {b : BitVec 8}
    (h : At F e s k pc w) (static : LineCert.WordStatic w) (code : ∀ i < 4, F (pc + BitVec.ofNat 64 i))
    (free : NoTable s q) (apart : ∀ v, TagClosed F v → ¬ EntryY.translated s v q) :
    At F e (written s q b) k pc w := by
  obtain ⟨c, a, f, B⟩ := h.ready.start
  have profile : MachineProfile e (written s q b) := written_profile free h.profile
  obtain ⟨access, same⟩ := written_access (b := b) free (fun _ _ => h.profile.replay.2.2.1.low) apart h.access
  have reset : seeReset (written s q b) = written (seeReset s) q b := rfl
  have fr := WalkFrame.reset s
  have free' : NoTable (seeReset s) q := by
    intro y c hc a d hd i hi
    have hc := (fr.cfg y).symm.trans hc
    have hd : d ∈ (translate c (memOf (resetSeeV42 s)) a y).reads := hd
    rw [fr.reads y c hc a] at hd
    exact free y c hc a d hd i hi
  have wf : WalkFrame (seeReset s) (seeReset (written s q b)) := reset ▸ written_frame (b := b) free'
  have ag : Agree rebuildLocs (seeReset s).regs (seeReset (written s q b)).regs := fun l _ =>
    IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_refl
      (l := l) (r := (seeReset s).regs) l (List.mem_singleton_self l)
  have bytes : ∀ i < 4, el0ReadByte? (seeReset (written s q b)) (pc + BitVec.ofNat 64 i) =
      el0ReadByte? (seeReset s) (pc + BitVec.ofNat 64 i) := by
    intro i hi
    rw [byteReset, byteReset]
    exact same _ (KitMem.le_tagClosed (code i hi))
  have rdy := profile.early.ready
  have at' : (seeReset (written s q b)).regs._PC = pc := h.ready.atPC
  have hc := cfgCarry_of_agree ag (cfgCarry_of_hyp B.H)
  have hin : InScope (seeReset s) (seeReset s).regs._PC a c := by cases B.H.tr <;> assumption
  have cfg' : cfgAt (seeReset (written s q b)) (seeReset (written s q b)).regs._PC = some c :=
    (wf.cfg _).trans hin.cfg
  have small : Small (written s q b) := by
    intro d hd
    have hd' : cfgAt (seeReset (written s q b)) (seeReset (written s q b)).regs._PC = some d := hd
    rw [cfg'] at hd'
    cases hd'
    exact h.small c hin.cfg
  obtain ⟨b0, b1, b2, b3, word, coded⟩ := h.ready.code
  have code' : CodeAtPC (seeReset (written s q b)) pc b0 b1 b2 b3 := by
    have e0 := bytes 0 (by decide)
    have e1 := bytes 1 (by decide)
    have e2 := bytes 2 (by decide)
    have e3 := bytes 3 (by decide)
    simp only [BitVec.add_zero] at e0 e1 e2 e3
    simpa only [CodeAtPC, BitVec.ofNat_eq_ofNat, e0, e1, e2, e3, wf.fetch] using coded
  have back : ∀ i < 4, IsaWitness.Release.Export.CodeFetchView.FetchBacked (seeReset (written s q b)) (pc + BitVec.ofNat 64 i) := by
    intro i hi c hc
    have hc := (wf.cfg _).symm.trans hc
    rw [reset, written_walk free' hc]
    exact fun a ha j hj => ⟨written_present (h.ready.backed i hi c hc a ha j hj).1, (h.ready.backed i hi c hc a ha j hj).2⟩
  obtain ⟨sc, emu⟩ := scope_agree ag B.hK
  have ce : CycleExecReady (seeReset (written s q b)) :=
    ⟨⟨rdy.cfg.debugOff,
      ⟨rdy.el0, rdy.aarch64, rdy.noAArch32Above, rdy.securityEncoding, rdy.aa64el0,
       rdy.census.pmuCounters⟩, rdy.cfg.cycleReady, profile.early.noReset⟩, hc.nonSecure⟩
  have back0 := back 0 (by decide)
  simp only [BitVec.add_zero] at back0
  obtain ⟨acc, ha, scope⟩ := fetchScopeAt ce cfg' (by rw [at'] at cfg' ⊢; exact back0 c cfg')
  have st := static
  rw [← word] at st
  obtain ⟨cls, l, i, e', k', retry, _, _⟩ := st
  have N : NextWordFacts fullInventory (seeReset (written s q b)) b0 b1 b2 b3 :=
    ⟨⟨c, acc, ha, scope, h.small c hin.cfg⟩, by rw [at']; exact h.ready.aligned,
      by rw [at']; exact code', cls, l, i, e', k', retry⟩
  have hS : Agree IsaWitness.Release.Export.CycleKeepsUser.keepLocs (seeReset s).regs
      (seeReset (written s q b)).regs :=
    fun l hl => ag l (IsaWitness.Release.Export.S3RebuildCfg.keepLocs_sub l hl)
  have start := S3RebuildStart.start_of_entry (real := Rat) (s := written s q b)
    ⟨rdy.aa64el0, rdy.noAArch32Above, rdy.implementationParameters,
      rdy.securityEncoding, rdy.census, hc.intCfg, hc.nonSecure, hc.gcsEnRes0,
      hc.ls64Dep, hc.noMteStoreOnly, hc.mte4PAuth2, ⟨hc.esm, hc.pien⟩⟩
    ⟨rdy.cfg.software, rdy.cfg.debugOff, rdy.cfg.catchQuiet,
      rdy.cfg.cycleReady, hc.syncCfg, profile.memory, hc.pmuUserOff,
      profile.early.noStep, profile.backing⟩
    ⟨rdy.el0, rdy.aarch64, rdy.seeClean, rdy.noTx, profile.early.noReset, profile.early.legal⟩
    sc emu (userP_det _ _ hS B.hP) N B.H.ls64Out B.H.invCanon
  rw [word] at start
  have sep : ReadDescDisjoint (seeReset (written s q b)) := by
    intro x y c pa hc hx
    have hc := (wf.cfg _).symm.trans hc
    rw [wf.read] at hx
    rw [reset, written_walk free' hc]
    exact h.sep x y c pa hc hx
  exact ⟨⟨at', rdy.el0, h.ready.quiet, h.ready.next, h.ready.aligned, ⟨b0, b1, b2, b3, word, code'⟩, back, start⟩,
    small, sep, h.bt, h.el0, profile, access⟩

theorem startHere : At P sB sB kernel pcA movWord := atMono smaller startAt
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

/-- What the return from the kernel leaves in `t`, for the interrupted `s`. `backOf` proves it for the
example. -/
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
    have h := inside (4 + i) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h; exact h

theorem openMov {s1 : State} (a : After s1) (a1 : At P sB s1 kernel (pcA + 4#64) retWord) : Open s1 where
  ready := ⟨a1, (result42 a).2, (result42 a).1⟩
  unmasked := a.irqOpen
  map := a.map.trans sB_map
  zero i hi := (congrFun a.bytes _).trans (sB_zero i hi)

/-- One instruction as a step of the recorded machine. -/
def step (s u : State) : RunStep := ⟨record.main,false,.cycle,s,u⟩
theorem edge {atomic : Edge} {s u : State} {pc : BitVec 64} {w : BitVec 32}
    (h : At P sB s kernel pc w)
    (cyc : SailCycleV42 Rat s u) (el : u.regs.PSTATE.EL = 0#2)
    (bytes : ∀ v, userMem s v = userMem u v)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (plain : w.extractLsb' 12 20 ≠ 0xD69F0#20)
    (low : pc.toNat + 4 ≤ 2^55) (cov : ∀ i < 4, P (pc + BitVec.ofNat 64 i))
    (row : RowEvidence P (step s u) w → FullResidue sB P (step s u) w) :
    ∃ c, (recordedSys record.main atomic).step kernel (step s u) (some c,.user) kernel := by
  have e : cycleEdge record.main kernel (step s u) .user kernel :=
    ⟨rfl,rfl,rfl,rfl,rfl,cyc,h.ready.el,el⟩
  have ref : Reference P (step s u) w := Reference.ofReady h.ready e low cov
  have ev : RowEvidence P (step s u) w :=
    RowEvidence.ofReady ref h.ready (fun j _ => bytes _) h.bt (.inl nr) plain
  have form := liveForm (tid := record.tidOf record.main) (k := kernel) (entry :=
    sB) ev (row ev) startFacts
  have cfg := configOf h
  have off := (form cfg kernel s cfg (.inl rfl) ⟨rfl, fun _ _ => .inl rfl⟩ h.ready.el).1
  exact recordedStep (P := P) startFacts e cfg off

theorem movEdge {atomic : Edge} {s1 : State} (mov : SailCycleV42 Rat sB s1) (a : After s1) :
    ∃ c, (recordedSys record.main atomic).step kernel (step sB s1) (some c,.user) kernel :=
  edge startHere mov a.at1.ready.el (fun v => (congrFun a.bytes v).symm) movNR (by decide +kernel)
    (by decide +kernel) (fun i hi => inside i (by omega)) fun _ => by
      have site : SiteProof P (step sB s1) movWord := by
        intro m a _ _ _ _ g _
        exact movSite g.kit g.reads g.ref g.act
      exact .inl (.inl site.residue)

/-- The return of the function from any state that stands before `ret`. -/
theorem retEdge {atomic : Edge} {s : State} (h : Ready1 s) :
    ∃ u c, (recordedSys record.main atomic).step kernel (step s u) (some c,.user) kernel ∧
      CardReturned entry u ∧ u.regs.gpr[0] = 42#64 := by
  have cov : ∀ j < 4, P (pcA + 4#64 + BitVec.ofNat 64 j) := by
    intro i hi
    have h := inside (4 + i) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h; exact h
  obtain ⟨u, cyc, el, pc, gpr, _, _, post⟩ := retCycle (tid := 0) h.stand startFacts cov h.link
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



/-- The byte that others write: the first one of a page of data that the program can read and write. -/
def spot : VA := 0x30000000#64
theorem spotOut : ¬ TagClosed P spot := by
  rintro ⟨_, ⟨i, hi, rfl⟩, eq⟩
  have none : (List.range 8).all (fun i => decide (IsaWitness.Release.Export.KitMem.untag spot ≠ IsaWitness.Release.Export.KitMem.untag (pcA + BitVec.ofNat 64 i))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp none i (List.mem_range.mpr hi)) eq
theorem spotStart : Leak.el0WritePA? sB spot = some (physAt spot) ∧ el0ReadPA? sB spot = some (physAt spot) ∧
    isMMIO (physAt spot) = false := by
  have cls : pageClass (vpn spot * 4096) = some (true, false) := by decide +kernel
  have low : ArchWitness.untag spot < 2^31 := by decide +kernel
  obtain ⟨rd, wr, _⟩ := views (bt := .seal) low cls
  have w0 : el0Write? s0 spot = el0Write? state spot := by simp only [el0Write?, cfgEq, memEq]
  have r0 : el0ReadPA? s0 spot = el0ReadPA? state spot := by simp only [el0ReadPA?, cfgEq, memEq]
  refine ⟨?_, (same.readPA _).trans (r0.trans rd), by decide +kernel⟩
  rw [same.writePA]
  unfold Leak.el0WritePA?
  rw [w0, wr]; rfl

/-- States with the memory and the translation of the start. -/
structure Still (s : State) : Prop where
  mem : s.mem = sB.mem
  cfg : ∀ v, cfgAt s v = cfgAt sB v
theorem Still.spot {s : State} (h : Still s) : Leak.el0WritePA? s spot = some (physAt spot) ∧
    el0ReadPA? s spot = some (physAt spot) := by
  have m : memOf s = memOf sB := by unfold memOf; rw [h.mem]
  constructor
  · rw [← spotStart.1]; unfold Leak.el0WritePA? el0Write?; rw [h.cfg, m]
  · rw [← spotStart.2.1]; unfold el0ReadPA?; rw [h.cfg, m]

/-- After the write by others the thread still stands before `ret`. -/
theorem readyWritten {s : State} (h : Ready1 s) (still : Still s) (b : BitVec 8) :
    Ready1 (written s (physAt spot) b) := by
  have can := still.spot.1
  have low : spot.getLsbD 55 = false := by decide +kernel
  refine ⟨atWritten h.stand retStatic insideRet
    (fun y c hc a d hd i hi => h.stand.access.tables spot _ low (.inr (.inl can)) y c hc a d hd i hi) ?_, h.link, h.value⟩
  intro v hv got
  have lo : v.getLsbD 55 = false := h.stand.profile.replay.2.2.1.low got
  exact spotOut (closedAlias hv (h.stand.access.aliases spot v _ (.inr hv) can lo got).symm)

abbrev Conf : LinuxK → State → Prop := entryConfig record P (MachineProfile sB)

/-- ONE machine. On it, for every `n` and every byte `b`: `mov x0, x1`, then `n` interrupts, then others write `b` at `spot`,
then `ret` on the changed memory. -/
theorem jointWritten {s1 t : State} (D : DeploymentConstraints record.os) (C : ChipMemConfig)
    (mov : SailCycleV42 Rat sB s1) (b : Back s1 t) (a1 : At P sB s1 kernel (pcA + 4#64) retWord)
    (stillS : Still s1) (stillT : Still t) :
    ∃ M : RealSys, Machine record D P controls M C ∧ ∀ (n : Nat) (v : BitVec 8),
      ∃ front st last ks ls u, RealPath (WithOthers M P Conf) kernel sB (front ++ [st, last]) ks ls kernel u ∧
        front ≠ [] ∧ Fetches (front ++ [st, last]) ls ∧ (∃ qs os rest, RealPath M kernel sB front qs os kernel st.pre ∧ arrivals front (os.map Prod.snd) = n ∧ ls = os ++ rest) ∧
        CardReturned entry u ∧ (∀ x ∈ front ++ [st, last], ¬ CardReturned entry x.pre) ∧ u.regs.gpr[0] = 42#64 ∧
        Others P Conf kernel st .environment kernel ∧ userMem st.post spot = some v ∧ last.pre = st.post := by
  have a := afterMov.2 s1 mov
  have o := openMov a a1
  obtain ⟨x,first⟩ := one D o b
  obtain ⟨y,next⟩ := one D (o.back b) b.same
  obtain ⟨atomic,machine,all⟩ := RoundMachine.machine first next
  refine ⟨_,machine C,fun n v => ?_⟩
  obtain ⟨steps,w,rounds,which,edges,_⟩ := all n
  have last := rounds.ready o.ready
  have still : Still w := by rw [which]; split <;> assumption
  have changed := readyWritten last still v
  obtain ⟨c,start⟩ := movEdge (atomic := atomic) mov a
  obtain ⟨u,d,ret,done,value⟩ := retEdge (atomic := atomic) changed
  let st : RunStep := ⟨record.main,true,.cycle,w,written w (physAt spot) v⟩
  obtain ⟨other, reads⟩ := others_write (r := record) (P := P) (entry := sB) (k := kernel) (st := st) (x := spot)
    (b := v) last.stand.ready.el (configOf last.stand) spotOut (by decide +kernel) still.spot.1 rfl
  have out : ∀ v, Ready1 v → v.regs._PC ≠ entry := fun v h => away h.stand (by decide +kernel)
  have front : RoundMachine.Part (recordedSys record.main atomic) kernel entry sB [step sB s1]
      [(some c,.user)] s1 := by
    refine ⟨⟨_,.cons rfl start (.nil _ _)⟩,by simp,fun st mem => ?_,fun st mem => ?_⟩ <;>
      cases List.mem_singleton.mp mem
    · exact atFetch startHere.ready
    · exact fun back => away startHere (by decide +kernel) back.2
  obtain ⟨zs,os,eq,_,⟨_,whole⟩,fetch,count,_,_,early⟩ :=
    RoundMachine.assembly front rounds edges o.ready (fun _ h => h.stand.ready.el) out RoundMachine.Part.nil
  have tail : RealPath (WithOthers (recordedSys record.main atomic) P Conf) kernel w [st, step st.post u]
      [kernel, kernel, kernel] [(none,.environment),(some d,.user)] kernel u :=
    .cons rfl (.inr ⟨rfl,other⟩) (.cons rfl (.inl ret) (.nil _ _))
  obtain ⟨ks,path⟩ := RoundMachine.append (alone (P := P) (Config := Conf) whole) tail
  have len := RoundMachine.lengths whole
  refine ⟨zs, st, step st.post u, ks, _, u, path, by rw [eq]; simp, ?_, ?_, done, ?_, value, other,
    reads still.spot.2 spotStart.2.2, rfl⟩
  · refine RoundMachine.fetches len fetch ?_
    intro i x label pos obs
    have mem := List.mem_of_getElem? pos
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact fun _ => atFetch last.stand.ready
    · exact fun _ => atFetch changed.stand.ready
  · exact ⟨_, os, _, whole, count, rfl⟩
  · intro x mem
    rcases List.mem_append.mp mem with mem | mem
    · exact early x mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact fun back => out _ last back.2
    · exact fun back => out _ changed back.2

theorem entryHere : Interrupted.Entry P kernel sB :=
  ⟨entryHolds.core, entryHolds.chip, entryHolds.os, entryHolds.run, entryHolds.host, sB_access⟩
theorem declaredHere : ∀ p w, Pair.env.code p w → ∀ i < 4, P (p + BitVec.ofNat 64 i) := by
  rintro p w (⟨rfl, _⟩ | ⟨rfl, _⟩) i hi
  · exact inside i (by omega)
  · exact insideRet i hi

/-- **A whole interrupted run in which others write, with all conditions met.** The declared memory `P` is the code of
`mov x0, x1; ret`. There is one machine that meets `Physical`. On it, for every `n` and every byte `v`: the function does its
`mov`, is interrupted `n` times (up to here the run is one of the machine without others, so its `n` steps from outside are
interrupts), then others write `v` at `spot`, a byte outside `P` that the program can read and write, and
then `ret` runs on the changed memory. What `Going` says holds for this run, and X0 is the X1 of the call.

Artificial, as in `interrupted`: the four added bytes of the kernel's return, no interrupt handler, a chosen moment, and the
deployment `D₀` that admits every run. The write is one step that changes one byte. `Physical.single` holds because the recorded
machine says of itself that it has one thread (`recordedSys`): so the condition can hold, and nothing is said about whether real
executions meet it. `arrivals` counts every step from outside, also a write by others. So it is used here only for the part
before the write. -/
theorem interruptedWritten :
    Interrupted.Entry P kernel sB ∧ ¬ TagClosed P spot ∧
    ∃ M : RealSys, Interrupted.Physical record P D₀ M IsaWitness.Chip.GB10.MemModel.gb10MemConfig sB ∧
    ∃ dst : State, CertiFFI.Card.Walk.Region.Run Pair.env 2 sB dst ∧ dst.regs._PC = Pair.env.ret ∧
      Going record P kernel Pair.env.ret Pair.env.writes 2 sB dst ∧ ∀ (n : Nat) (v : BitVec 8),
      ∃ front st last ks ls u, RealPath (WithOthers M P Conf) kernel sB (front ++ [st, last]) ks ls kernel u ∧
        front ≠ [] ∧ Fetches (front ++ [st, last]) ls ∧ (∃ qs os rest, RealPath M kernel sB front qs os kernel st.pre ∧ arrivals front (os.map Prod.snd) = n ∧ ls = os ++ rest) ∧
        Others P Conf kernel st .environment kernel ∧ userMem st.post spot = some v ∧ last.pre = st.post ∧
        CardReturned entry u ∧ (∀ x ∈ front ++ [st, last], ¬ CardReturned entry x.pre) ∧
        u.regs.gpr[0] = sB.regs.gpr[1] ∧ CertiFFI.Card.Interrupt.Entry.Same P kernel dst kernel u ∧
        attempts (fun _ => Pair.env.writes) (front ++ [st, last]) (ls.map Prod.snd) := by
  obtain ⟨s1, mov⟩ := afterMov.1
  have a := afterMov.2 s1 mov
  obtain ⟨t, e⟩ := pageOneReturns mov
  have big := PageOne.backOf mov e
  have back : Back s1 t := ⟨big.resume, big.view, big.keys, big.unmasked, atMono smaller big.stand⟩
  have stillT : Still t := by
    refine ⟨e.mem, fun v => ?_⟩
    obtain ⟨elr, spsr, sp, regs⟩ := e.regs
    obtain ⟨h, _⟩ := AfterReturn.Returned.ofList (e.mem.trans a.mem.symm) (Subsingleton.elim _ _) (baseMov s1 mov) regs
    exact (h.cfg v).trans (a.cfg v)
  obtain ⟨M, m, runs⟩ := jointWritten D₀ IsaWitness.Chip.GB10.MemModel.gb10MemConfig mov back (atMono smaller a.at1)
    ⟨a.mem, a.cfg⟩ stillT
  obtain ⟨dst, ran, log, ret, _⟩ := Pair.recorded
  have all := going (r := record) (P := P) Pair.safe trivial Pair.atStart declaredHere (fun _ h => h.elim) Pair.retries
    entryHere log ret
  have phys : Interrupted.Physical record P D₀ M IsaWitness.Chip.GB10.MemModel.gb10MemConfig sB :=
    ⟨m.shape, m.isa, m.labels, m.c2, m.single, m.y⟩
  refine ⟨entryHere, spotOut, M, phys, dst, ran, ret, all, fun n v => ?_⟩
  obtain ⟨front, st, last, ks, ls, u, path, some, fetch, count, done, early, value, other, reads, joined⟩ := runs n v
  obtain ⟨_, wrote, _, same⟩ := all D₀ M _ phys _ ks ls kernel u path fetch early
  exact ⟨front, st, last, ks, ls, u, path, some, fetch, count, other, reads, joined, done, early, value.trans startX1.symm,
    same done, wrote⟩
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne.Written
