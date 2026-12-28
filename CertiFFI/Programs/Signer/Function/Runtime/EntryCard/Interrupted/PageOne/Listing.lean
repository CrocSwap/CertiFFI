/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.EntryConditions
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Walk.Region

/-! The pair as a listing: its instructions, its addresses and the loaded words. -/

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
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne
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

open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk.Listing
namespace Pair

def ops : Nat → Op
  | 0 => .orr movX
  | _ => .ret ⟨30#5⟩
def width (_ : Nat) : Nat := 1
/-- The listing as the generator writes it. -/
def listing : Listing.Text where
  entry := 0
  count := 2
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

theorem words0 : listing.words 0 = movWord := by decide +kernel
theorem words1 : listing.words 1 = retWord := by decide +kernel

/-- Exactly the two instructions, no write allowed, return to the caller's address. -/
def env : Region.Env where
  code p w := (p = pcA ∧ w = movWord) ∨ (p = pcA + 4#64 ∧ w = retWord)
  region p := p = pcA ∨ p = pcA + 4#64
  writes _ := False
  ret := entry

theorem pc0 : Layout.pc pcA listing 0 = pcA := by decide +kernel
theorem pc1 : Layout.pc pcA listing 1 = pcA + 4#64 := by decide +kernel

abbrev accessPlan : AccessPlan := Layout.plan (fun _ => pcA) (fun _ => width) [listing]

theorem loaded : Layout.Placed accessPlan env pcA listing width :=
  Layout.placed (base := fun _ => pcA) (width := fun _ => width) (ts := [listing])
    (by decide +kernel) (by simp)
    (fun i hi => by
      match i, hi with
      | 0, _ => exact .inl ⟨pc0, words0⟩
      | 1, _ => exact .inr ⟨pc1, words1⟩
      | _ + 2, h => exact absurd h (by simp [listing]))
    (by decide +kernel)

theorem det : OpStep.CodeDet env.code := by
  rintro p v w (⟨a, b⟩ | ⟨a, b⟩) (⟨c, d⟩ | ⟨c, d⟩)
  · rw [b, d]
  · exact absurd (a.symm.trans c) (by decide +kernel)
  · exact absurd (c.symm.trans a) (by decide +kernel)
  · rw [b, d]

theorem safe : env.Safe where
  region := by
    rintro p w (⟨a, _⟩ | ⟨a, _⟩)
    · exact .inl a
    · exact .inr a
  miss := by rintro p w (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> exact (by decide +kernel)
  low := by rintro p w (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> exact (by decide +kernel)
  clear := by rintro p w _ j _ ⟨_, h, _⟩; exact h

/-- The start state is at the first instruction, and the real memory, with the four added
bytes, holds both instructions at their addresses. -/
theorem atStart : Region.At env pcA sB := by
  refine ⟨sB_pc, movWord, .inl ⟨rfl, rfl⟩, sB_ready, sB_small, sB_bt, sB_sep, ?_⟩
  rintro p v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact sB_mov
  · exact sB_ret

theorem retLow : env.ret.toNat < 2^55 := by decide +kernel
theorem link : sB.regs.gpr[30] = env.ret := by
  have h := s0_x30
  simp only [sB_regs]; exact h
theorem declared : ∀ p w, env.code p w → ∀ i < 4, SignerFootprint record (p + BitVec.ofNat 64 i) :=
    by
  rintro p w (⟨rfl, _⟩ | ⟨rfl, _⟩) i hi
  · exact covers i (by omega)
  · have h := covers (4 + i) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h; exact h
end Pair
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne
