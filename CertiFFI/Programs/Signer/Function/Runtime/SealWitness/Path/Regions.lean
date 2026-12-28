/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.WriteKeep
import CertiFFI.Card.Bridge.Release.Export.UserSveReached
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.Cursor
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Sites2
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Store
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.Load
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.PairCycle
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CycleHop
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStp
public import CertiFFI.Card.Rules.Release.Export.LineCert.Rebuild

open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
open IsaWitness.Release.Export.KitMem (InFoot TagEq WriteNoAlias)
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
open KitMem
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step (el0ReadByte_seeReset)
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)

/-- Static ranges of the path. Code addresses are below all store destinations. -/
structure Layout where
  goal : BitVec 64
  code : Text
  low : ∀ p w, code p w → p.toNat + 4 ≤ 0x20000000
  mapped : BitVec 64 → Bool
  bound : ∀ p, mapped p → p.toNat < 2^55
  writable : BitVec 64 → Bool

abbrev Bytes := BitVec 64 → BitVec 8

structure RegionView (L : Layout) (s : State) : Prop where
  write : ∀ q, L.writable q → (el0Write? s q).isSome
  normal : ∀ q, L.mapped q → NormalLeaf s q
  alias : ∀ va n, WriteNoAlias s va n

theorem RegionView.hop {L : Layout} {s t : State} (h : RegionView L s)
    (k : Step.Hop s t) : RegionView L t :=
  ⟨fun q hq => k.writable (h.write q hq),
    fun q hq => IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_of_taken k.1 k.2 (h.normal q hq),
    fun va n => k.wna (h.alias va n)⟩

theorem RegionView.carry {L : Layout} {s t : State} (h : RegionView L s)
    (k : Walks s t) : RegionView L t := by
  induction k with
  | refl => exact h
  | snoc _ e ih => exact ih.hop e

def Contents (L : Layout) (s : State) (m : Bytes) : Prop :=
  ∀ q, L.mapped q → el0ReadByte? (seeReset s) q = some (m q)

def patch (m : Bytes) (va : BitVec 64) (n : Nat) (d : BitVec (n*8)) : Bytes :=
  fun q => if va.toNat ≤ q.toNat ∧ q.toNat < va.toNat + n then
    d.extractLsb' (8 * (q.toNat - va.toNat)) 8 else m q

private theorem noBit {x i : Nat} (h : x < 2 ^ i) : x.testBit i = false := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]

theorem lowBit {q : BitVec 64} (h : q.toNat < 2^55) : q.getLsbD 55 = false := by
  rw [BitVec.getLsbD, noBit h]

theorem tagLow {q : BitVec 64} (h : q.toNat < 2^55) : IsaWitness.Release.Export.KitMem.untag q = q := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold IsaWitness.Release.Export.KitMem.untag
  rw [BitVec.getLsbD_and]
  by_cases e : i < 56
  · have ho : (0x00ffffffffffffff#64).getLsbD i = true := by
      have a : (0x00ffffffffffffff#64) = (BitVec.allOnes 56).setWidth 64 := by decide
      rw [a, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
      simp [hi, e]
    rw [ho, Bool.and_true]
  · have lt : q.toNat < 2 ^ i := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))
    rw [BitVec.getLsbD, noBit lt, Bool.false_and]

theorem outside {va q : BitVec 64} {n : Nat} (low : va.toNat + n ≤ 2^55)
    (hq : q.toNat < 2^55) (out : ¬(va.toNat ≤ q.toNat ∧ q.toNat < va.toNat + n)) :
    ¬ InFoot va n q := by
  rintro ⟨j, hj, eq⟩
  have sum : (va + BitVec.ofNat 64 j).toNat = va.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  unfold TagEq at eq
  rw [tagLow hq, tagLow (by omega : (va + BitVec.ofNat 64 j).toNat < 2^55)] at eq
  subst q
  omega

theorem Contents.store {L : Layout} {s t : State} {m : Bytes}
    (h : Contents L s m) (va : BitVec 64) (n : Nat) (d : BitVec (n*8))
    (low : va.toNat + n ≤ 2^55)
    (frame : ∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot va n q →
      el0ReadByte? t q = el0ReadByte? (seeReset s) q)
    (bytes : ∀ j < n, el0ReadByte? t (va + BitVec.ofNat 64 j) = some (d.extractLsb' (8*j) 8)) :
    Contents L t (patch m va n d) := by
  intro q hq
  rw [el0ReadByte_seeReset, patch]
  split
  · rename_i eq
    have he : va + BitVec.ofNat 64 (q.toNat - va.toNat) = q := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hb := bytes (q.toNat - va.toNat) (by omega)
    rwa [he] at hb
  · rename_i no
    have lo := L.bound q hq
    rw [frame q (lowBit lo) (outside low lo no)]
    exact h q hq

theorem Contents.same {L : Layout} {s t : State} {m : Bytes}
    (h : Contents L s m) (frame : ∀ q : BitVec 64, q.getLsbD 55 = false →
      el0ReadByte? t q = el0ReadByte? (seeReset s) q) :
    Contents L t m := by
  intro q hq
  rw [el0ReadByte_seeReset, frame q (lowBit (L.bound q hq))]
  exact h q hq

def TextFrame (L : Layout) (s t : State) :=
  ∀ q b, L.code q b → ∀ i < 4,
    el0ReadByte? t (q + BitVec.ofNat 64 i) = el0ReadByte? (seeReset s) (q + BitVec.ofNat 64 i)

theorem textLow {L : Layout} {q : BitVec 64} {w : BitVec 32}
    (h : L.code q w) {i : Nat} (hi : i < 4) :
    (q + BitVec.ofNat 64 i).toNat < 0x20000000 := by
  have := L.low q w h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem TextFrame.store {L : Layout} {s t : State} {va : BitVec 64} {n : Nat}
    (lo : 0x20000000 ≤ va.toNat) (hi : va.toNat + n ≤ 2^55)
    (frame : ∀ q : BitVec 64, q.getLsbD 55 = false → ¬ InFoot va n q →
      el0ReadByte? t q = el0ReadByte? (seeReset s) q) : TextFrame L s t := by
  intro q b h i hi'
  have p := textLow h hi'
  exact frame _ (lowBit (by omega)) (outside hi (by omega) (by omega))

theorem TextFrame.same {L : Layout} {s t : State}
    (frame : ∀ q : BitVec 64, q.getLsbD 55 = false →
      el0ReadByte? t q = el0ReadByte? (seeReset s) q) : TextFrame L s t := by
  intro q b h i hi
  have p := textLow h hi
  exact frame _ (lowBit (by omega))

theorem Contents.view {L : Layout} {s : State} {m : Bytes}
    (h : Contents L s m) {va : BitVec 64} {n : Nat} {d : BitVec (n*8)}
    (check : (List.range n).all (fun j => L.mapped (va + BitVec.ofNat 64 j) &&
      m (va + BitVec.ofNat 64 j) == d.extractLsb' (8*j) 8) = true) :
    ∀ j < n, el0ReadByte? (seeReset s) (va + BitVec.ofNat 64 j) =
      some (d.extractLsb' (8*j) 8) := by
  intro j hj
  have e := List.all_eq_true.mp check j (List.mem_range.mpr hj)
  rw [Bool.and_eq_true] at e
  obtain ⟨hm, eq⟩ := e
  rw [h _ hm, beq_iff_eq.mp eq]

end CertiFFI.Programs.Signer.Runtime.SealWitness.Path
end
