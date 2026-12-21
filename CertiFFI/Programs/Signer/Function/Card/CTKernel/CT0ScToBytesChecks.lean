/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ByteLeaf
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScToBytesCT1
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScToBytesBlocks


/-! Static decode and register checks for the ScToBytes leaf. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScToBytes
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk.CT0Step (CT0FnCert)
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Std.Cycle (RunG)
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.ScalarStore
open CertiFFI.Card.Rules.Release.TwoRun.StoreFrame
open CT0KernelEnv CT0ScIsZero
open CertiFFI.Card.Walk.Listing
open IsaWitness.Forms.Impl IsaWitness.Release.TwoRun
open CT0LdpCard CT0HundCard
open IsaWitness.Forms.Impl.Forms.LoadStore
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 7000000
attribute [local instance] SveV1Closed.missingSysValid SveV1Closed.step_StepFacts
attribute [local instance] SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
attribute [local instance] SveV1Closed.modelFacts_ForArch SveV1Closed.arch_ArchFacts_Debug_Config




open CtScToBytes CT0ByteLeaf
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0CenLocs
open CycleKeepsUserOk CycleKeepsUserSplitPT CycleKeepsUserSplitPL S3RebuildCfg S3Rebuild SvebM1b
open IsaWitness.Std.Cycle.InstrFrame

def mask (i : Nat) := i != 0 && i != 1 && i != 30
def load (k : Nat) := k = 1 ∨ k = 16
def store (k : Nat) := k = 33 ∨ k = 36 ∨ k = 39 ∨ k = 41 ∨ k = 43 ∨ k = 46 ∨ k = 48 ∨ k = 50 ∨ k = 51 ∨ k = 53 ∨ k = 55 ∨ k = 58 ∨ k = 60 ∨ k = 62 ∨ k = 64 ∨ k = 66 ∨ k = 68 ∨ k = 70 ∨ k = 72 ∨ k = 74 ∨ k = 76 ∨ k = 78 ∨ k = 80 ∨ k = 82 ∨ k = 83 ∨ k = 84 ∨ k = 85 ∨ k = 86 ∨ k = 87 ∨ k = 88 ∨ k = 89 ∨ k = 90
def leaf : Shape := ⟨listing,91,mask,load,store⟩

theorem checked : leaf.Checked := by
  constructor
  · rfl
  · rfl
  · simp [leaf,load]
  · simp [leaf,store]
  · intro i h
    simp [leaf,mask,callerGpr,scIsZeroSecGpr] at *
    omega
  · intro i h
    simp [leaf,mask,scIsZeroSecGpr] at *
    omega
  · intro k h
    rcases h with rfl|rfl <;> decide +kernel
  · intro k h
    rcases h with rfl|rfl <;> decide +kernel
  · intro k h
    rcases h with rfl|rfl <;> decide +kernel
  · intro k h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · intro k hk hl hs
    change k < 91 at hk
    change ¬ load k at hl
    change ¬ store k at hs
    unfold load at hl
    unfold store at hs
    have h : k = 0 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 ∨ k = 32 ∨ k = 34 ∨ k = 35 ∨ k = 37 ∨ k = 38 ∨ k = 40 ∨ k = 42 ∨ k = 44 ∨ k = 45 ∨ k = 47 ∨ k = 49 ∨ k = 52 ∨ k = 54 ∨ k = 56 ∨ k = 57 ∨ k = 59 ∨ k = 61 ∨ k = 63 ∨ k = 65 ∨ k = 67 ∨ k = 69 ∨ k = 71 ∨ k = 73 ∨ k = 75 ∨ k = 77 ∨ k = 79 ∨ k = 81 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private def memClear (k : Nat) : Prop :=
  FormAvoidsOkPL @scallPT userPcall fullInventory (rebuildAvoid ++ walkLocs) (words k)
private def regClear (k : Nat) : Prop :=
  FormAvoidsOkPL @scallPT userPcall fullInventory (rebuildAvoid ++ (walkLocs ++ g4Locs)) (words k)

private theorem clear1 : memClear 1 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem clear16 : memClear 16 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem clear33 : memClear 33 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem clear36 : memClear 36 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem clear39 : memClear 39 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem clear41 : memClear 41 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem clear43 : memClear 43 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem clear46 : memClear 46 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem clear48 : memClear 48 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem clear50 : memClear 50 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem clear51 : memClear 51 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem clear53 : memClear 53 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem clear55 : memClear 55 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem clear58 : memClear 58 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem clear60 : memClear 60 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem clear62 : memClear 62 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem clear64 : memClear 64 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem clear66 : memClear 66 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem clear68 : memClear 68 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem clear70 : memClear 70 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem clear72 : memClear 72 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem clear74 : memClear 74 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem clear76 : memClear 76 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem clear78 : memClear 78 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem clear80 : memClear 80 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem clear82 : memClear 82 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem clear83 : memClear 83 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem clear84 : memClear 84 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem clear85 : memClear 85 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem clear86 : memClear 86 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem clear87 : memClear 87 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem clear88 : memClear 88 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem clear89 : memClear 89 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem clear90 : memClear 90 :=
  formAvoidsOkPL_mem (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem clear0 : regClear 0 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear2 : regClear 2 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear3 : regClear 3 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear4 : regClear 4 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear5 : regClear 5 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear6 : regClear 6 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear7 : regClear 7 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear8 : regClear 8 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear9 : regClear 9 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear10 : regClear 10 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear11 : regClear 11 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear12 : regClear 12 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear13 : regClear 13 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear14 : regClear 14 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear15 : regClear 15 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear17 : regClear 17 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear18 : regClear 18 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear19 : regClear 19 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear20 : regClear 20 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear21 : regClear 21 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear22 : regClear 22 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear23 : regClear 23 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear24 : regClear 24 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear25 : regClear 25 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear26 : regClear 26 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear27 : regClear 27 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear28 : regClear 28 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear29 : regClear 29 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear30 : regClear 30 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear31 : regClear 31 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear32 : regClear 32 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear34 : regClear 34 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear35 : regClear 35 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear37 : regClear 37 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear38 : regClear 38 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear40 : regClear 40 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear42 : regClear 42 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear44 : regClear 44 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear45 : regClear 45 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear47 : regClear 47 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear49 : regClear 49 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear52 : regClear 52 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear54 : regClear 54 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear56 : regClear 56 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear57 : regClear 57 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear59 : regClear 59 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear61 : regClear 61 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear63 : regClear 63 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear65 : regClear 65 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear67 : regClear 67 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear69 : regClear 69 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear71 : regClear 71 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear73 : regClear 73 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear75 : regClear 75 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear77 : regClear 77 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear79 : regClear 79 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

private theorem clear81 : regClear 81 :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))

theorem safe : leaf.Safe := by
  constructor
  · intro k h
    rcases h with (rfl|rfl) | (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
    · exact clear1
    · exact clear16
    · exact clear33
    · exact clear36
    · exact clear39
    · exact clear41
    · exact clear43
    · exact clear46
    · exact clear48
    · exact clear50
    · exact clear51
    · exact clear53
    · exact clear55
    · exact clear58
    · exact clear60
    · exact clear62
    · exact clear64
    · exact clear66
    · exact clear68
    · exact clear70
    · exact clear72
    · exact clear74
    · exact clear76
    · exact clear78
    · exact clear80
    · exact clear82
    · exact clear83
    · exact clear84
    · exact clear85
    · exact clear86
    · exact clear87
    · exact clear88
    · exact clear89
    · exact clear90
  · intro k hk hl hs
    change k < 91 at hk
    change ¬ load k at hl
    change ¬ store k at hs
    unfold load at hl
    unfold store at hs
    have h : k = 0 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 ∨ k = 32 ∨ k = 34 ∨ k = 35 ∨ k = 37 ∨ k = 38 ∨ k = 40 ∨ k = 42 ∨ k = 44 ∨ k = 45 ∨ k = 47 ∨ k = 49 ∨ k = 52 ∨ k = 54 ∨ k = 56 ∨ k = 57 ∨ k = 59 ∨ k = 61 ∨ k = 63 ∨ k = 65 ∨ k = 67 ∨ k = 69 ∨ k = 71 ∨ k = 73 ∨ k = 75 ∨ k = 77 ∨ k = 79 ∨ k = 81 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact clear0
    · exact clear2
    · exact clear3
    · exact clear4
    · exact clear5
    · exact clear6
    · exact clear7
    · exact clear8
    · exact clear9
    · exact clear10
    · exact clear11
    · exact clear12
    · exact clear13
    · exact clear14
    · exact clear15
    · exact clear17
    · exact clear18
    · exact clear19
    · exact clear20
    · exact clear21
    · exact clear22
    · exact clear23
    · exact clear24
    · exact clear25
    · exact clear26
    · exact clear27
    · exact clear28
    · exact clear29
    · exact clear30
    · exact clear31
    · exact clear32
    · exact clear34
    · exact clear35
    · exact clear37
    · exact clear38
    · exact clear40
    · exact clear42
    · exact clear44
    · exact clear45
    · exact clear47
    · exact clear49
    · exact clear52
    · exact clear54
    · exact clear56
    · exact clear57
    · exact clear59
    · exact clear61
    · exact clear63
    · exact clear65
    · exact clear67
    · exact clear69
    · exact clear71
    · exact clear73
    · exact clear75
    · exact clear77
    · exact clear79
    · exact clear81
  · intro k h
    rcases h with rfl|rfl <;> decide +kernel
  · intro k h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScToBytes
end
