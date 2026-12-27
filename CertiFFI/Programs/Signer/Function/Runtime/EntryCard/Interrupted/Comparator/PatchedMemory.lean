/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Entry.LiveForm
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Initial
public import CertiFFI.Card.Interrupt.Entry.RegisterSites
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryPlatformAlignment
public import CertiFFI.Card.Rules.Release.Export.CT0Frame
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed
public import CertiFFI.Card.Bridge.Release.Export.SveV1.Step
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Witness
public import CertiFFI.Card.Rules.Release.Export.SveV1.V.Cycle
public import CertiFFI.Card.Rules.Release.Export.TwoRunCycleKeep

/-! The start state over a memory with four more bytes maps and reads as before. -/

@[expose] public noncomputable section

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
open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness CertiFFI.Programs.Signer.Runtime.SealWitness.Path
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted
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

open CertiFFI.Card.Interrupt.Entry
open CertiFFI.Programs.Signer.Runtime.Seal
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Walk CertiFFI.Card.Interrupt
open OSWitness.Standard OSWitness.Linux
open IsaWitness.Std (State)
open IsaWitness.Chip
open IsaWitness.Forms.Impl.Forms
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)

open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
open IsaWitness.Cycle.Proof.User.Translation (ReadDescDisjoint)

/-- `t` has the registers of `s`, translates alike and still holds every byte `s` holds. -/
structure Same (s t : State) : Prop where
  regs : t.regs = s.regs
  tr : ∀ v c a, cfgAt s v = some c → translate c (memOf t) a v = translate c (memOf s) a v
  present : ∀ p, (s.mem.get? p).isSome → (t.mem.get? p).isSome
  quiet : ∀ v c p u, cfgAt s v = some c → okResult (translate c (memOf s) ⟨false,true,false,true⟩ v) = some (p,u) → u = none
  readable : ∀ v p, EntryY.translated s v p → el0ReadPA? s v = some p

namespace Same
variable {s t : State} (h : Same s t)
include h
theorem cfg (v : BitVec 64) : cfgAt t v = cfgAt s v := IsaWitness.Release.TwoRun.cfgAt_sameRegs h.regs v
theorem readPA (v : BitVec 64) : el0ReadPA? t v = el0ReadPA? s v := by
  unfold el0ReadPA?
  rw [h.cfg]
  cases e : cfgAt s v with
  | none => simp only [Option.bind_eq_bind, Option.bind_none]
  | some c => simp only [Option.bind_eq_bind, Option.bind_some, h.tr v c _ e]
theorem fetchPA (v : BitVec 64) : el0FetchPA? t v = el0FetchPA? s v := by
  unfold el0FetchPA?
  rw [h.cfg]
  cases e : cfgAt s v with
  | none => simp only [Option.bind_eq_bind, Option.bind_none]
  | some c => simp only [Option.bind_eq_bind, Option.bind_some, h.tr v c _ e]
theorem write (v : BitVec 64) : el0Write? t v = el0Write? s v := by
  unfold el0Write?
  rw [h.cfg]
  cases e : cfgAt s v with
  | none => simp only [Option.bind_eq_bind, Option.bind_none]
  | some c => simp only [Option.bind_eq_bind, Option.bind_some, h.tr v c _ e]
theorem writePA (v : BitVec 64) : Leak.el0WritePA? t v = Leak.el0WritePA? s v := by
  unfold Leak.el0WritePA?; rw [h.write]
theorem map (v : BitVec 64) : userMap t v = userMap s v := by
  have r : readTranslation t v = readTranslation s v := by
    unfold readTranslation UserTranslation.readTranslation
    rw [h.cfg]
    cases e : cfgAt s v with
    | none => simp only [Option.map_none, Option.bind_eq_bind, Option.bind_none]
    | some c => simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, h.tr v c _ e]
  have f : fetchTranslation t v = fetchTranslation s v := by
    unfold fetchTranslation UserTranslation.fetchTranslation
    rw [h.cfg]
    cases e : cfgAt s v with
    | none => simp only [Option.map_none, Option.bind_eq_bind, Option.bind_none]
    | some c => simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, h.tr v c _ e]
  unfold userMap
  rw [r, f, h.readPA, h.fetchPA, h.write]
theorem translated {v : VA} {p : Nat} : EntryY.translated t v p ↔ EntryY.translated s v p := by
  unfold EntryY.translated; rw [h.readPA, h.fetchPA, h.writePA]
theorem backed {p : Nat} (b : BackedRam s p) : BackedRam t p := ⟨h.present p b.1, b.2⟩
theorem byte {v : BitVec 64} {p : Nat} (r : el0ReadPA? s v = some p) (io : isMMIO p = false) :
    el0ReadByte? t v = t.mem.get? p ∧ el0ReadByte? s v = s.mem.get? p := by
  unfold el0ReadPA? at r
  unfold el0ReadByte?
  rw [h.cfg]
  cases e : cfgAt s v with
  | none => rw [e] at r; cases r
  | some c =>
    rw [e] at r
    simp only [Option.bind_eq_bind, Option.bind_some] at r ⊢
    rw [h.tr v c _ e]
    cases o : okResult (translate c (memOf s) ⟨false,true,false,true⟩ v) with
    | none => rw [o] at r; cases r
    | some q =>
      obtain ⟨q, u⟩ := q
      have n := h.quiet v c q u e o
      subst n
      rw [o] at r
      have eq : q = p := by simpa using r
      subst eq
      simp only [Option.bind_some, io]
      exact ⟨rfl, rfl⟩
theorem little (el : IsaWitness.Std.LdstKit.BigEnd.bigEndPre s.regs) (k : ∀ k : AccessType, runVal (BigEndian k) s = some false) :
    ∀ k : AccessType, runVal (BigEndian k) t = some false := by
  haveI := IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
  haveI := SveV1.stepSupplier
  exact S3RebuildMem.littleEndian_of_agree (by rw [h.regs]; exact fun l _ => LocAlg.copy_self l _) el (by rw [h.regs]; exact el) k
theorem data (el : IsaWitness.Std.LdstKit.BigEnd.bigEndPre s.regs) (d : DataMemoryBacked s) : DataMemoryBacked t := by
  refine ⟨fun v => ?_, ?_, ?_, ?_, h.little el d.littleEndian⟩
  · rw [h.cfg]; exact d.cfg v
  · intro v c hc a ha
    rw [h.cfg] at hc
    rw [h.tr v c a hc]
    exact fun x hx i hi => h.backed (d.walkBacked v c hc a ha x hx i hi)
  · intro v c hc a ha
    rw [h.cfg] at hc
    rw [h.tr v c a hc]
    intro alt halt pa attrs ng gp out
    obtain ⟨x, y⟩ := d.pageBacked v c hc a ha alt halt pa attrs ng gp out
    exact ⟨x, fun i hi => h.backed (y i hi)⟩
  · intro v c hc a ha wr
    rw [h.cfg] at hc
    rw [h.tr v c a hc]
    intro alt halt pa attrs ng gp out v' c' hc' a'
    rw [h.cfg] at hc'
    rw [h.tr v' c' a' hc']
    exact d.tablesProtected v c hc a ha wr alt halt pa attrs ng gp out v' c' hc' a'
theorem sep (d : ReadDescDisjoint s) : ReadDescDisjoint t := by
  intro x y c pa hc hx
  rw [h.cfg] at hc
  rw [h.readPA] at hx
  rw [h.tr y c _ hc]
  exact d x y c pa hc hx
theorem fetchBacked {v : BitVec 64} (d : IsaWitness.Release.Export.CodeFetchView.FetchBacked s v) : IsaWitness.Release.Export.CodeFetchView.FetchBacked t v := by
  intro c hc
  rw [h.cfg] at hc
  rw [h.tr v c _ hc]
  exact fun a ha i hi => ⟨h.present _ (d c hc a ha i hi).1, (d c hc a ha i hi).2⟩
theorem access {F : VA → Prop} {k : LinuxK} (a : EntryY.AccessOK F k s) : EntryY.AccessOK F k t := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v p hv r
    rw [h.readPA] at r
    exact ⟨(a.read v p hv r).1, (h.byte r (a.ram v p hv (.inl r)).1.2).1⟩
  · intro v p hv r
    rw [h.fetchPA] at r
    exact a.fetch v p hv r
  · intro v p hv r
    rw [h.writePA] at r
    exact a.write v p hv r
  · intro v p hv tr
    have old := h.translated.mp tr
    obtain ⟨b, _, m, mm, rest⟩ := a.ram v p hv old
    have r := h.readable v p old
    have b' := h.backed b
    refine ⟨b', ?_, m, (h.map v).trans mm, rest⟩
    have here : userMem t v = t.mem.get? p := (h.byte r b.2).1
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp b'.1
    change (userMem t v <|> OSWitness.Linux.space.stored k v) = t.mem.get? p
    rw [here, hx]; rfl
  · intro v w p hv wr low tr
    rw [h.writePA] at wr
    exact a.aliases v w p hv wr low (h.translated.mp tr)
  · intro v w p q hv al x y
    exact a.tags v w p q hv al (h.translated.mp x) (h.translated.mp y)
  · intro v p low tr y c hc acc
    rw [h.cfg] at hc
    rw [h.tr y c acc hc]
    exact a.tables v p low (h.translated.mp tr) y c hc acc
end Same

def patch (m : ArchWitness.Memory) : ArchWitness.Memory :=
  (((m.insert 0x400510800 0xe0#8).insert 0x400510801 0x03#8).insert 0x400510802 0x9f#8).insert 0x400510803 0xd6#8
theorem patch_other (m : ArchWitness.Memory) (p : Nat) (h : p < 0x400510800 ∨ 0x400510804 ≤ p) : (patch m).get? p = m.get? p := by
  unfold patch
  simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
  repeat rw [ite_eq_right (by simp; omega)]
theorem patch_present (m : ArchWitness.Memory) (p : Nat) (h : (m.get? p).isSome) : ((patch m).get? p).isSome := by
  unfold patch
  simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert] at h ⊢
  repeat' split
  all_goals first | rfl | exact h

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted
