/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Caller.Start
public import CertiFFI.Card.Walk.ByteBudget

/-! The premises of the generated theorem at the start state: both listings are loaded, the 32 stack
bytes below SP may be written, and the return address lies outside the code. -/

@[expose] public noncomputable section
open CertiFFI.Card.Interrupt.Entry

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
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Caller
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

open PageOne (Same patch patch_other patch_present edit_with_mem edit_with_regs initial_with)
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Walk.Region
open CertiFFI.Card.Rules.Release.Export

/-- The lowest of the 32 stack bytes that `pick` uses; SP is 0x7000f000. -/
def low : VA := 0x7000efe0#64
theorem sC_sp : sC.regs.SP_EL0 = 0x7000f000#64 := by
  rw [sC_regs]; have h : s0.regs.SP_EL0 = 0x7000f000#64 := by decide +kernel
  exact h
theorem sC_bottom : sC.regs.SP_EL0 - BitVec.ofNat 64 32 = low := by rw [sC_sp]; decide +kernel

/-! ## Memory permissions of the start state -/
theorem readC (v : VA) : el0ReadPA? sC v = el0ReadPA? state v :=
  (same.readPA v).trans (by simp only [el0ReadPA?, cfgEq, memEq])
theorem cfgC (v : VA) : cfgAt sC v = cfgAt state v := (same.cfg v).trans (cfgEq v)
theorem walkC {v : VA} {c : Cfg} (a : Access) (h : cfgAt state v = some c) :
    translate c (memOf sC) a v = translate c (memOf state) a v := by
  rw [same.tr v c a ((cfgEq v).trans h), memEq]
theorem leafC {v : VA} (h : mapped v) : NormalLeaf (seeReset sC) v := by
  have old := normalMapped (bt := .seal) h
  rw [resetState] at old
  rw [sC_reset]
  intro c hc l a d t eq
  rw [cfgC] at hc
  rw [walkC _ hc] at eq
  exact old c hc l a d t eq
theorem aliasC (v : VA) (n : Nat) : IsaWitness.Release.Export.KitMem.WriteNoAlias (seeReset sC) v n := by
  have old := wna (bt := .seal) v n
  rw [resetState] at old
  rw [sC_reset]
  refine ⟨fun x hx j hj p h k => old.1 x hx j hj p ((readC _).symm.trans h) ((readC _).symm.trans k),
    fun j hj p h y c a hc => ?_, fun x p hx h j hj c a hc => ?_⟩
  · have hc' := (cfgC y).symm.trans hc
    rw [walkC a hc']; exact old.2.1 j hj p ((readC _).symm.trans h) y c a hc'
  · have hc' := (cfgC _).symm.trans hc
    rw [walkC a hc']; exact old.2.2 x p hx ((readC _).symm.trans h) j hj c a hc'
theorem writeC {v : VA} (h : mapped v) (w : wr v = true) : (el0Write? (seeReset sC) v).isSome := by
  have old := writeMapped (bt := .seal) h w
  rw [resetState] at old
  rw [sC_reset, same.write]
  have e : el0Write? s0 v = el0Write? state v := by simp only [el0Write?, cfgEq, memEq]
  rw [e]; exact old
theorem stackPage : ∀ i : Fin 32, mapped (low + BitVec.ofNat 64 i.val) ∧
    wr (low + BitVec.ofNat 64 i.val) = true := by
  have h : ∀ i : Fin 32, (pageClass (page (low + BitVec.ofNat 64 i.val))).isSome = true ∧
    wr (low + BitVec.ofNat 64 i.val) = true := by decide +kernel
  exact h
theorem storeC (off n : Nat) (fit : off + n ≤ 32) : StoreAccess sC (low + BitVec.ofNat 64 off) n := by
  refine ⟨aliasC _ _, fun j hj => ?_, ?_⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact writeC (stackPage ⟨off + j, by omega⟩).1 (stackPage ⟨off + j, by omega⟩).2
  · have l : low.toNat = 0x7000efe0 := by decide +kernel
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, l]; omega

/-! ## The environment of the run -/
/-- Both functions, writes only to the 32 bytes, return to the caller's address. -/
def env : Region.Env where
  code p w := ∃ i : Fin 15, i.val ≠ 11 ∧ p = pcC + BitVec.ofNat 64 (4 * i.val) ∧ w = wordsC.getD i.val 0
  region p := ∃ i : Fin 15, i.val ≠ 11 ∧ p = pcC + BitVec.ofNat 64 (4 * i.val)
  writes := IsaWitness.Release.Export.KitMem.InFootX low 32
  ret := entry

theorem det : OpStep.CodeDet env.code := by
  rintro p v w ⟨i, _, a, rfl⟩ ⟨j, _, b, rfl⟩
  have inj : ∀ i j : Fin 15, pcC + BitVec.ofNat 64 (4 * i.val) = pcC + BitVec.ofNat 64 (4*j.val) → i = j := by
    decide +kernel
  rw [inj i j (a.symm.trans b)]
theorem safe : env.Safe where
  region := by rintro p w ⟨i, n, a, _⟩; exact ⟨i, n, a⟩
  miss := by
    rintro p w ⟨i, _, rfl, _⟩
    have h : ∀ i : Fin 15, pcC + BitVec.ofNat 64 (4 * i.val) ≠ entry := by decide +kernel
    exact h i
  low := by
    rintro p w ⟨i, _, rfl, _⟩
    have h : ∀ i : Fin 15, (pcC + BitVec.ofNat 64 (4 * i.val)).toNat + 4 ≤ 2^55 := by decide +kernel
    exact h i
  clear := by
    rintro p w ⟨i, _, rfl, _⟩ j hj ⟨y, ⟨k, hk, rfl⟩, tag⟩
    have h : ∀ (i : Fin 15) (j : Fin 4) (k : Fin 32),
        IsaWitness.Release.Export.KitMem.untag (pcC + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) ≠
          IsaWitness.Release.Export.KitMem.untag (low + BitVec.ofNat 64 k.val) := by decide +kernel
    exact h i ⟨j, hj⟩ ⟨k, hk⟩ tag
theorem atStart : Region.At env pcC sC := by
  refine ⟨sC_pc, wordsC.getD 0 0, ⟨0, by decide, by simp, rfl⟩, sC_ready, sC_small, .inl sC_bt, sC_sep, ?_⟩
  rintro p v ⟨i, n, rfl, rfl⟩
  exact fetchAt i.val i.isLt n
theorem budget : ByteBudget env sC low 32 where
  alignBot := by decide +kernel
  alignBits k hk := by
    have h : ∀ k : Fin 3, (low + BitVec.ofNat 64 (16 * k.val) !=
      ArmFull.Functions.Align_bits (low + BitVec.ofNat 64 (16 * k.val)) 16) = false := by decide +kernel
    exact h ⟨k, by omega⟩
  normal j hj := leafC (stackPage ⟨j, hj⟩).1
  w16 k hk := storeC (16*k) 16 hk
  low := by decide +kernel
  inW q := by rintro ⟨j, hj, tag⟩; exact ⟨_, ⟨j, hj, rfl⟩, tag⟩
  byte j hj := storeC j 1 (by omega)
theorem retLow : env.ret.toNat < 2^55 := by decide +kernel
theorem link : sC.regs.gpr[30] = env.ret := by
  have h := s0_x30
  simp only [sC_regs]; exact h
theorem spRange : 32 ≤ sC.regs.SP_EL0.toNat ∧ sC.regs.SP_EL0.toNat ≤ 2^55 ∧ sC.regs.SP_EL0.toNat % 16 = 0 := by
  rw [sC_sp]; decide +kernel
/-- The declared memory: the 60 bytes from the start of `pick` to the end of `scale` (56 bytes of code and a
gap of 4 bytes between the two) and the 32 stack bytes. -/
def Declared (v : VA) : Prop := IsaWitness.Release.Export.KitMem.InFootX pcC 60 v ∨ IsaWitness.Release.Export.KitMem.InFootX low 32 v
theorem codeDeclared : ∀ p w, env.code p w → ∀ i < 4, Declared (p + BitVec.ofNat 64 i) := by
  rintro p w ⟨i, _, rfl, _⟩ j hj
  exact .inl ⟨4 * i.val+j, by omega, by rw [BitVec.add_assoc, ← BitVec.ofNat_add]⟩
theorem entryC : CertiFFI.Card.Entry.Interrupted.Entry Declared kernel sC := entryHolds _
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Caller
