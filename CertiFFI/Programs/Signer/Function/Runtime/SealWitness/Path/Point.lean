/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.CallFrames
public import CertiFFI.Card.Walk.Table
import CertiFFI.Card.Bridge.Release.Export.UserSveReached
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.Track
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Sites2
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Store
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Load
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.PairCycle
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStp
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild

open IsaWitness.Release.Export.SvebM1b (ExtraKept extraKept_trans formAvoidsOkPL_append_left next_btype_s3)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.SealWitness.Path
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
set_option maxHeartbeats 3500000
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
open KitL1

/-- Each boundary names the register values used to prove the following
instructions. A missing flag or vector value cannot be used by a consumer. -/
structure Point where
  pc : BitVec 64
  word : BitVec 32
  gpr : Vector (BitVec 64) 31
  sp : BitVec 64
  flags : Option (BitVec 4)
  q0 : Option (BitVec 128)
  q1 : Option (BitVec 128)
  clear : Bool

def FlagsAt (r : Regs) (f : BitVec 4) : Prop :=
  r.PSTATE.N = Sail.BitVec.extractLsb f 3 3 ∧ r.PSTATE.Z = Sail.BitVec.extractLsb f 2 2 ∧
  r.PSTATE.C = Sail.BitVec.extractLsb f 1 1 ∧ r.PSTATE.V = Sail.BitVec.extractLsb f 0 0

def VecAt (r : Regs) (p : Point) : Prop :=
  (∀ x, p.q0 = some x → (r._Z[0]).extractLsb' 0 128 = x) ∧
  (∀ y, p.q1 = some y → (r._Z[1]).extractLsb' 0 128 = y)

structure Visit (L : Layout) (o : State) (p : Point) (m : Bytes) (s : State) : Prop where
  track : Track L o s p.pc p.word
  gpr : s.regs.gpr = p.gpr
  sp : s.regs.SP_EL0 = p.sp
  flags : ∀ f, p.flags = some f → FlagsAt s.regs f
  vec : VecAt s.regs p
  bt : p.clear → s.regs.PSTATE.BTYPE = 0#2
  extra : ExtraKept o.regs s.regs
  content : Contents L s m
  fp : ∀ i : ArmFull.Bank_BitVec_64, Loc.bBitVec_64 i ∈ fpLocs →
      s.regs.bank_BitVec_64 i = o.regs.bank_BitVec_64 i

def Segment (L : Layout) (o : State) (p q : Point) (m m' : Bytes) (n : Nat) : Prop :=
  ∀ (s : State), Visit L o p m s →
    ∃ xs t, Steps s xs t ∧ xs.length = n ∧ (∀ u ∈ xs, u.regs._PC ≠ L.goal) ∧ Visit L o q m' t

variable {L : Layout} {o s t : State} {p q r : Point} {m m' m'' : Bytes}

theorem Segment.append {i j : Nat} (a : Segment L o p q m m' i)
    (b : Segment L o q r m' m'' j) : Segment L o p r m m'' (i+j) := by
  intro s h
  obtain ⟨xs, t, steps, n, miss, mid⟩ := a s h
  obtain ⟨ys, u, rest, k, more, last⟩ := b t mid
  refine ⟨_, u, steps.append rest, by rw [List.length_append,n,k], ?_, last⟩
  intro x hx
  exact (List.mem_append.mp hx).elim (miss x) (more x)

structure Edge (L : Layout) (p q : Point) : Prop where
  before : p.pc ≠ L.goal
  half : q.pc.getLsbD 55 = p.pc.getLsbD 55
  next : L.code q.pc q.word

structure Ordinary (L : Layout) (p q : Point) : Prop extends Edge L p q where
  cont : Continues p.word
  nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord p.word = true
  clear : p.clear = true
  fpSafe : KeepsFP p.word

theorem Visit.fpNext (h : Visit L o p m s) (fpSafe : KeepsFP p.word)
    (cyc : UserCycle Rat fullInventory s t) :
    ∀ i : ArmFull.Bank_BitVec_64, Loc.bBitVec_64 i ∈ fpLocs →
      t.regs.bank_BitVec_64 i = o.regs.bank_BitVec_64 i := by
  obtain ⟨_,_,_,B⟩ := h.track.ready.start
  have ag := IsaWitness.Release.Export.TwoRunCycleKeep.cycle_keeps_outside (ls := fpLocs) (by decide +kernel)
    (by decide +kernel) B (fun _ e => List.mem_append_left _ (List.mem_append_left _ e))
    (fun _ e => List.mem_append_right _ e) fpSafe cyc
  intro i hi
  exact (IsaWitness.Release.Export.TwoRunRegAgree.agree_bank64 ag (reg := i) hi).symm.trans (h.fp i hi)

theorem Visit.guard (h : Visit L o p m s) (e : Ordinary L p q) : RegGuard s p.word :=
  ⟨h.track.small, e.nr, formAvoidsOkPL_append_left e.cont.av, h.bt e.clear, h.track.sep⟩

theorem Visit.vector (h : Visit L o p m s) (eq0 : q.q0 = p.q0) (eq1 : q.q1 = p.q1)
    (hv : ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) :
    VecAt t.regs q :=
  ⟨fun x hx => (hv 0).trans (h.vec.1 x (eq0 ▸ hx)), fun y hy => (hv 1).trans (h.vec.2 y (eq1 ▸ hy))⟩

theorem Visit.preserveFlags (h : Visit L o p m s) (eq : q.flags = p.flags)
    (hf : t.regs.PSTATE.N = s.regs.PSTATE.N ∧ t.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
      t.regs.PSTATE.C = s.regs.PSTATE.C ∧ t.regs.PSTATE.V = s.regs.PSTATE.V) :
    ∀ f, q.flags = some f → FlagsAt t.regs f := by
  intro f he
  obtain ⟨n,z,c,v⟩ := h.flags f (eq ▸ he)
  exact ⟨hf.1.trans n,hf.2.1.trans z,hf.2.2.1.trans c,hf.2.2.2.trans v⟩

theorem Visit.advance (h : Visit L o p m s) (e : Ordinary L p q)
    (cyc : UserCycle Rat fullInventory s t) (pc : t.regs._PC = q.pc)
    (gpr : t.regs.gpr = q.gpr) (sp : t.regs.SP_EL0 = q.sp)
    (flags : ∀ f, q.flags = some f → FlagsAt t.regs f)
    (vec : VecAt t.regs q) (extra : ExtraKept s.regs t.regs)
    (fr : TextFrame L s t) (mem : Contents L t m') : Visit L o q m' t := by
  obtain ⟨_, _, _, B⟩ := h.track.ready.start
  have ag := h.track.agree (formAvoidsOkPL_append_left e.cont.av) cyc
  exact ⟨h.track.advance cyc ag pc e.half e.next fr, gpr, sp, flags, vec,
    fun _ => (next_btype_s3 B e.cont.av e.cont.ne cyc).trans h.track.ready.next,
    extraKept_trans h.extra extra, mem,h.fpNext e.fpSafe cyc⟩

theorem Segment.one (e : Edge L p q) (run : ∀ s, Visit L o p m s →
    ∃ t, UserCycle Rat fullInventory s t ∧ Visit L o q m' t) :
    Segment L o p q m m' 1 := by
  intro s h
  obtain ⟨t,c,post⟩ := run s h
  refine ⟨[s], t, .prepend c (.nil t), rfl, ?_, post⟩
  intro u hu
  obtain rfl := List.mem_singleton.mp hu
  rw [h.track.ready.atPC]
  exact e.before

end CertiFFI.Programs.Signer.Runtime.SealWitness.Path
end
