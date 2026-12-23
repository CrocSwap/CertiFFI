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

private def okByte (i : Nat) : Option Cfg → Bool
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

private theorem checked : (List.range 136).all
    (fun i => okByte i (cfgAt SynCore.base 0#64)) = true := by
  decide +kernel

variable [d : SynCore.Input]

private theorem walk {v : BitVec 64} {c : Cfg} (ro : d.writable = false)
    (hc : cfgAt stS v = some c) (acc : Translate.Access) :
    translate c byteC acc v = translate c W11.byte acc v := by
  have hl := layout_F ⟨(v,c),hc⟩
  change ChainLayout c (memOf stS) W11.tbM W11.tbM 0x20000 at hl
  rw [mem] at hl
  symm
  apply SveV1Closed.arch_ArchFacts_Translate_PropsWalk.readSetLocal
  intro a ha j hj
  obtain ⟨_,_,_,ub,_⟩ := chain_reads hl acc v a ha
  unfold W11.tbM at ub
  have hn : (a+j) / 4096 ≠ 32 := by omega
  simp [byteC, hn, ro]

private theorem checkAt (i : Nat) (hi : i < 136) {c : Cfg}
    (hc : cfgAt stS (BitVec.ofNat 64 i) = some c) : okByte i (some c) = true := by
  have e := List.all_eq_true.mp checked i (List.mem_range.mpr hi)
  have half : cfgAt stS (BitVec.ofNat 64 i) = cfgAt stS 0#64 :=
    SvebViewKeep.cfgAt_sameHalf stS _ _ (by
      simp only [BitVec.getLsbD_ofNat]
      simp [Nat.testBit_lt_two_pow (show i < 2 ^ 55 by omega)])
  rw [half, cfgBase] at hc
  rw [hc] at e
  exact e

theorem normalLeaf (ro : d.writable = false) (i : Nat) (hi : i < 136) :
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf stS (BitVec.ofNat 64 i) := by
  intro c hc level a desc t hl
  have h := checkAt i hi hc
  rw [mem, walk ro hc] at hl
  simp only [okByte, Bool.and_eq_true] at h
  simpa only [hl, Bool.not_eq_true'] using h.2

theorem backed (v : BitVec 64) : Step.FetchBacked stS v := by
  intro c hc a ha j hj
  have hl := layout_F ⟨(v,c),hc⟩
  change ChainLayout c (memOf stS) W11.tbM W11.tbM 0x20000 at hl
  obtain ⟨_,_,_,ub,_⟩ := chain_reads hl fetchAccess v a ha
  unfold W11.tbM at ub
  obtain ⟨present,mmio⟩ := backed_F ⟨a+j,.inl (by omega)⟩
  simpa only [isMMIO, Bool.or_eq_false_iff, beq_eq_false_iff_ne] using And.intro present mmio

theorem readByte (ro : d.writable = false) (i : Nat) (hi : i < 136) :
    el0ReadByte? stS (BitVec.ofNat 64 i) = some (d.pageByte i) ∧
    (el0FetchPA? stS (BitVec.ofNat 64 i)).isSome := by
  unfold el0ReadByte? el0FetchPA?
  rcases h : cfgAt stS (BitVec.ofNat 64 i) with _ | c
  · have someCfg := total (BitVec.ofNat 64 i)
    rw [h] at someCfg
    cases someCfg
  have chk := checkAt i hi h
  simp only [okByte, Bool.and_eq_true] at chk
  obtain ⟨⟨hr,hf⟩,_⟩ := chk
  simp only [mem, Option.bind_eq_bind, Option.bind_some, walk ro h]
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
  · simp only [Option.bind_eq_bind, Option.bind_some, eq, need, applyUpdate]
    rw [show isMMIO (0x20000 + i) = false from hb.2]
    simp only [Bool.not_false, ite_true, Option.bind_some, SynCore.lookup,
      (W11.in_ram (0x20000 + i)).mpr (.inr ⟨by omega,by omega⟩), page]
  · rcases eqf : okResult (translate c W11.byte ⟨true, false, false, true⟩ (BitVec.ofNat 64 i))
        with _ | ⟨pf,uf⟩
    · rw [eqf] at hf; cases hf
    simp [eqf]

end CertiFFI.Card.Entry.CallSafety.Platform
end
