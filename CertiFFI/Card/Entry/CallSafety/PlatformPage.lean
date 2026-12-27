/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.PlatformDefs
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CodeImageDefs
import CertiFFI.Card.Rules.Release.Export.SveV1Closed

/-! Walk the unchanged descriptor pages, then obtain bytes from the
initialized physical page. The checker never evaluates the input bytes. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Platform
open CertiFFI.Card.Tests.State
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export.SynCore
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.ModelIface.Model
open IsaWitness.Release.Instruction.Translation IsaWitness.Std.Leak IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Chain IsaWitness.Std.Cycle IsaWitness.Std.UserView
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def okByte (i : Nat) : Option Cfg → Bool
  | none => false
  | some c =>
    let q := BitVec.ofNat 64 i
    let rd := translate c W11.byte ⟨false, true, false, true⟩ q
    let fe := translate c W11.byte ⟨true, false, false, true⟩ q
    (match okResult rd with
      | some (pa, u) => pa == 0x20000 + i && u.isNone
      | none => false) && (okResult fe).isSome &&
    (match rd.leaf with
      | some (_, _, desc, _) => !(c.attrs ⟨false, true, false, true⟩ desc.toNat).device
      | none => true)

/-- Check only the requested interval of the first page, independently of
the ELF payload. A successful walk must hit the expected physical byte. -/
def rangeOK (base n : Nat) : Bool :=
  decide (base + n ≤ 4096) &&
    (List.range n).all fun j => okByte (base + j) (cfgAt SynCore.base 0#64)

structure ByteOK (i : Nat) : Prop where
  fit : i < 4096
  walk : okByte i (cfgAt SynCore.base 0#64) = true

theorem byteOfRange {base n : Nat} (h : rangeOK base n = true)
    (j : Nat) (hj : j < n) : ByteOK (base + j) := by
  simp only [rangeOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨by omega, h.2 j (List.mem_range.mpr hj)⟩

private theorem checked (i : Nat) (hi : i < 136) : ByteOK i := by
  have ok : rangeOK 0 136 = true := by decide +kernel
  simpa using byteOfRange ok i hi

variable [d : SynCore.Input]

private theorem walkTranslate {v : BitVec 64} {c : Cfg} (ro : d.writable = false)
    (hc : cfgAt stS v = some c) (acc : Translate.Access) :
    translate c byteC acc v = translate c W11.byte acc v := by
  have hl := layout_F ⟨(v,c),hc⟩
  change ChainLayout c (memOf stS) W11.tbM W11.tbM 0x20000 at hl
  rw [mem] at hl
  symm
  apply IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk.readSetLocal
  intro a ha j hj
  obtain ⟨_,_,_,ub,_⟩ := chain_reads hl acc v a ha
  unfold W11.tbM at ub
  have hn : (a+j) / 4096 ≠ 32 := by omega
  simp [byteC, hn, ro]

private theorem checkAt (i : Nat) (hi : ByteOK i) {c : Cfg}
    (hc : cfgAt stS (BitVec.ofNat 64 i) = some c) : okByte i (some c) = true := by
  have e := hi.walk
  have fit := hi.fit
  have half : cfgAt stS (BitVec.ofNat 64 i) = cfgAt stS 0#64 :=
    SvebViewKeep.cfgAt_sameHalf stS _ _ (by
      simp only [BitVec.getLsbD_ofNat]
      simp [Nat.testBit_lt_two_pow (show i < 2 ^ 55 by omega)])
  rw [half, cfgBase] at hc
  rw [hc] at e
  exact e

theorem ByteOK.normal {i : Nat} (hi : ByteOK i) (ro : d.writable = false) :
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf stS (BitVec.ofNat 64 i) := by
  intro c hc level a desc t hl
  have h := checkAt i hi hc
  rw [mem, walkTranslate ro hc] at hl
  simp only [okByte, Bool.and_eq_true] at h
  simpa only [hl, Bool.not_eq_true'] using h.2

theorem backed (v : BitVec 64) : IsaWitness.Release.Export.CodeFetchView.FetchBacked stS v := by
  intro c hc a ha j hj
  have hl := layout_F ⟨(v,c),hc⟩
  change ChainLayout c (memOf stS) W11.tbM W11.tbM 0x20000 at hl
  obtain ⟨_,_,_,ub,_⟩ := chain_reads hl fetchAccess v a ha
  unfold W11.tbM at ub
  obtain ⟨present,mmio⟩ := backed_F ⟨a+j,.inl (by omega)⟩
  simpa only [isMMIO, Bool.or_eq_false_iff, beq_eq_false_iff_ne] using And.intro present mmio

theorem ByteOK.read {i : Nat} (hi : ByteOK i) (ro : d.writable = false) :
    el0ReadByte? stS (BitVec.ofNat 64 i) = some (d.pageByte i) ∧
    (el0FetchPA? stS (BitVec.ofNat 64 i)).isSome := by
  have fit := hi.fit
  unfold el0ReadByte? el0FetchPA?
  rcases h : cfgAt stS (BitVec.ofNat 64 i) with _ | c
  · have someCfg := total (BitVec.ofNat 64 i)
    rw [h] at someCfg
    cases someCfg
  have chk := checkAt i hi h
  simp only [okByte, Bool.and_eq_true] at chk
  obtain ⟨⟨hr,hf⟩,_⟩ := chk
  simp only [mem, Option.bind_eq_bind, Option.bind_some, walkTranslate ro h]
  rcases eq : okResult (translate c W11.byte ⟨false, true, false, true⟩ (BitVec.ofNat 64 i))
      with _ | ⟨pa,u⟩
  · rw [eq] at hr; cases hr
  rw [eq] at hr
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hr
  obtain ⟨rfl,rfl⟩ := hr
  have hb := backed_F ⟨0x20000 + i,.inr ⟨by omega,by omega⟩⟩
  have page : byteC (0x20000 + i) = d.pageByte i := by
    simp only [byteC, show (0x20000 + i)/4096 = 32 by omega, ite_true,
      show (0x20000 + i)%4096 = i by omega]
  refine ⟨?_, ?_⟩
  · simp only [Option.bind_some, need, applyUpdate]
    rw [show isMMIO (0x20000 + i) = false from hb.2]
    simp only [Bool.not_false, ite_true, Option.bind_some, SynCore.lookup,
      (W11.in_ram (0x20000 + i)).mpr (.inr ⟨by omega,by omega⟩), page]
  · rcases eqf : okResult (translate c W11.byte ⟨true, false, false, true⟩ (BitVec.ofNat 64 i))
        with _ | ⟨pf,uf⟩
    · rw [eqf] at hf; cases hf
    simp

theorem normalLeaf (ro : d.writable = false) (i : Nat) (hi : i < 136) :
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf stS (BitVec.ofNat 64 i) :=
  (checked i hi).normal ro

theorem readByte (ro : d.writable = false) (i : Nat) (hi : i < 136) :
    el0ReadByte? stS (BitVec.ofNat 64 i) = some (d.pageByte i) ∧
    (el0FetchPA? stS (BitVec.ofNat 64 i)).isSome :=
  (checked i hi).read ro

theorem ByteOK.normalAt {i : Nat} (hi : ByteOK i) (entry : BitVec 64)
    (ro : d.writable = false) :
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (SynCore.Placed.state entry) (BitVec.ofNat 64 i) := by
  unfold IsaWitness.Release.Export.ReadReadyView.NormalLeaf
  simp only [SynCore.Placed.cfgAt_state, SynCore.Placed.memOf_state]
  exact hi.normal ro

theorem ByteOK.readAt {i : Nat} (hi : ByteOK i) (entry : BitVec 64)
    (ro : d.writable = false) :
    el0ReadByte? (SynCore.Placed.state entry) (BitVec.ofNat 64 i) = some (d.pageByte i) ∧
    (el0FetchPA? (SynCore.Placed.state entry) (BitVec.ofNat 64 i)).isSome := by
  have h := hi.read ro
  unfold el0ReadByte? el0FetchPA? at h ⊢
  simp only [SynCore.Placed.cfgAt_state, SynCore.Placed.memOf_state]
  exact h

theorem backedAt (entry v : BitVec 64) : IsaWitness.Release.Export.CodeFetchView.FetchBacked (SynCore.Placed.state entry) v := by
  unfold IsaWitness.Release.Export.CodeFetchView.FetchBacked
  simp only [SynCore.Placed.cfgAt_state, SynCore.Placed.memOf_state]
  exact backed v

end CertiFFI.Card.Entry.CallSafety.Platform
end
