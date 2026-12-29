/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.PlatformVectorStart
import CertiFFI.Card.Entry.CallSafety.PlatformRange
import CertiFFI.Card.Entry.CallSafety.PlatformStart
import CertiFFI.Card.Entry.CallSafety.Static
import IsaWitness.Base.Tools.InputDecide

/-! A shared read-only image with possibly disjoint code extents. An entry
is a byte address in the checked instruction list. Caller registers can
vary without changing the text or its static checks. -/
open IsaWitness.Release.Export.S3Rebuild (NextWordFacts)
open IsaWitness.Release.Export.Walk (Ready)
noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Platform.Linked
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.SynCore
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Export.CodeFetchView (codeWord)
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open S3Rebuild
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000


namespace Fp
variable {m : Mapping} {bytes : Page} {sites : List Nat} {ret : BitVec 64}
private theorem atSite (ok : valid m bytes sites ret = true) {i : Nat} (hi : i ∈ sites) :
    (i + 4 ≤ 2^48 ∧ (i + 4 ≤ ret.toNat ∨ ret.toNat < i) ∧ i % 4 = 0) ∧
    m.rangeOK i 4 = true ∧ LineCert.WordStatic (wordAt bytes i) := by
  unfold valid at ok
  have h := List.all_eq_true.mp ok i hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,Static.static_of_check h.2⟩

variable [d : SynCore.Input] {entry : BitVec 64}

theorem readByte (m : Mapping) (entry v : BitVec 64) :
    el0ReadByte? (state m entry) v = el0ReadByte? (Linked.state m entry) v := by
  unfold el0ReadByte?
  rw [sameCfg]; rfl

theorem unguarded (m : Mapping) (entry v : BitVec 64) :
    el0FetchGuarded? (state m entry) v = el0FetchGuarded? (Linked.state m entry) v := by
  unfold el0FetchGuarded?
  rw [sameCfg]; rfl

theorem fetchPA (m : Mapping) (entry v : BitVec 64) :
    el0FetchPA? (state m entry) v = el0FetchPA? (Linked.state m entry) v := by
  unfold el0FetchPA?
  rw [sameCfg]; rfl

theorem sep (m : Mapping) (entry : BitVec 64) (hm : m.checked = true) :
    IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (state m entry) := by
  simp only [IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint, el0ReadPA?, sameCfg]
  exact Mapping.disjoint hm entry

theorem fetch (_ro : d.writable = false) (ok : valid m d.pageByte sites ret = true)
    {p : BitVec 64} {w : BitVec 32} (site : (imageEnv d.pageByte sites ret).code p w) :
    FetchAt (state m entry) p w := by
  obtain ⟨i,hi,rfl,rfl⟩ := site
  obtain ⟨⟨fit,_,al⟩,checked,stat⟩ := atSite ok hi
  refine ⟨?_,stat,fun j => d.pageByte (i+j),?_,rfl⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega)]
    exact al
  · intro j hj
    rw [reset, ← BitVec.ofNat_add]
    have h := (Mapping.byteOfRange checked j hj).read entry
    rw [readByte, fetchPA]
    refine ⟨h.1,h.2,?_⟩
    intro c hc
    rw [sameCfg] at hc
    exact Mapping.fetchBacked (Mapping.byteOfRange checked j hj).valid entry _ c hc

private theorem quiet (m : Mapping) (a : BitVec 64) : QuietPend (state m a).regs := by
  refine ⟨?_, Or.inl ?_⟩ <;> input_decide

private theorem noLS (m : Mapping) (a : BitVec 64) :
    featureAt (seeReset (state m a)).regs .FEAT_LS64 = false := by
  rw [reset]
  input_decide

private theorem scopeAt (low : entry.toNat < 2^55) :
    cfgAt (state m entry) entry = cfgAt (state m entry) 0x48#64 := by
  apply SvebViewKeep.cfgAt_sameHalf _ _ _
  have h : entry.getLsbD 55 = false := by
    rw [BitVec.getLsbD]
    exact Nat.testBit_lt_two_pow low
  exact h.trans (by decide)

private theorem ready (hm : m.checked = true) (low : entry.toNat < 2^55) {w : BitVec 32}
    (ft : FetchAt (state m entry) entry w) : Ready (state m entry) entry w := by
  obtain ⟨img,hi,eq⟩ := ft.image
  have atPC := hi.codeAt (k := 0) (by decide)
  simp only [BitVec.add_zero] at atPC
  have st := ft.static
  rw [← eq] at st
  obtain ⟨cls,l,i,e,k,retry,_,_⟩ := st
  have p : (seeReset (state m entry)).regs._PC = entry := by rw [reset] <;> rfl
  have N : NextWordFacts fullInventory (seeReset (state m entry)) (img 0) (img 1) (img 2) (img 3) :=
    ⟨by rw [reset]; exact cfg0 m entry hm (scopeAt (m := m) low), by rw [p]; exact ft.aligned,
      by rw [p]; exact atPC, cls,l,i,e,k,retry⟩
  refine ⟨rfl,el,quiet m entry,by rw [reset]; exact btypeNext,ft.aligned,
    ⟨_,_,_,_,eq,atPC⟩,fun j hj => hi.backed hj,?_⟩
  rw [← eq]
  exact S3RebuildStart.start_of_entry (by rw [reset]; exact chip m entry)
    (by rw [reset]; exact maintained m entry hm)
    (by rw [reset]; exact entryRun m entry)
    (by rw [reset]; exact cfgScope m entry)
    (by rw [reset]; exact emu m entry)
    (by rw [reset]; exact userP m entry)
    N (by simp [noLS]) (fun _ _ hw => hw)

theorem initialAt (ro : d.writable = false) (ok : valid m d.pageByte sites ret = true)
    {i : Nat} (hi : i ∈ sites) :
    At (imageEnv d.pageByte sites ret) (BitVec.ofNat 64 i) (state m (BitVec.ofNat 64 i)) := by
  have low : (BitVec.ofNat 64 i).toNat < 2^55 := by
    have fit := (atSite ok hi).1.1
    rw [BitVec.toNat_ofNat]
    omega
  have hm := (Mapping.byteOfRange (atSite ok hi).2.1 0 (by decide)).valid
  have first : (imageEnv d.pageByte sites ret).code (BitVec.ofNat 64 i) (wordAt d.pageByte i) :=
    ⟨i,hi,rfl,rfl⟩
  refine ⟨rfl,_,first,ready hm low (fetch ro ok first),?_,?_,?_,fun _ _ site => fetch ro ok site⟩
  · intro c hc
    rw [reset] at hc
    obtain ⟨_,_,_,scope,small⟩ := cfg0 m _ hm (scopeAt (d := d) (m := m) low)
    rw [scope.cfg] at hc
    cases hc
    exact small
  · apply Or.inr
    rw [unguarded]
    exact ((Mapping.byteOfRange (atSite ok hi).2.1 0 (by decide)).unguarded _)
  · rw [reset]
    exact sep m _ hm

theorem readElement (m : Mapping) (entry : BitVec 64) (a n : Nat) (x : BitVec (n * 8))
    (_ro : d.writable = false) (ok : m.rangeOK a n = true)
    (eq : ∀ j : Fin n, d.pageByte (a+j.val) = x.extractLsb' (8*j.val) 8) :
    ReadOK (state m entry) (el0ReadByte? (seeReset (state m entry)))
      (BitVec.ofNat 64 a) n x := by
  refine ⟨?_,?_,?_⟩
  · intro j hj
    rw [reset, ← BitVec.ofNat_add, readByte, ((Mapping.byteOfRange ok j hj).read entry).1]
    exact congrArg some (eq ⟨j,hj⟩)
  · intro j hj
    rw [reset, ← BitVec.ofNat_add]
    simp only [IsaWitness.Release.Export.ReadReadyView.NormalLeaf, sameCfg]
    exact (Mapping.byteOfRange ok j hj).normal entry
  · simp only [Mapping.rangeOK, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [BitVec.toNat_ofNat]
    omega

theorem readWord (m : Mapping) (entry : BitVec 64) (a : Nat) (x : BitVec 64)
    (ro : d.writable = false) (ok : m.rangeOK a 8 = true)
    (eq : ∀ j : Fin 8, d.pageByte (a+j.val) = x.extractLsb' (8*j.val) 8) :
    ReadOK (state m entry) (el0ReadByte? (seeReset (state m entry)))
      (BitVec.ofNat 64 a) 8 x :=
  readElement m entry a 8 x ro ok eq

open CertiFFI.Card.Walk.CalleeFrame
theorem store {p : BitVec 64} {n : Nat} (h : StoreAccess (Linked.state m entry) p n) :
    StoreAccess (state m entry) p n := by
  refine ⟨?_, ?_, h.low⟩
  · simp only [reset, IsaWitness.Release.Export.KitMem.WriteNoAlias, el0ReadPA?, sameCfg]
    have a := h.alias
    rw [Mapping.reset] at a
    exact a
  · intro j hj
    rw [reset, el0Write?, sameCfg]
    have wr := h.wr j hj
    rw [Mapping.reset] at wr
    exact wr

theorem budget {E : Env} {p : BitVec 64} {n : Nat} (h : ByteBudget E (Linked.state m entry) p n) :
    ByteBudget E (state m entry) p n := by
  refine ⟨⟨h.alignBot, h.alignBits, ?_, fun i hi => store (h.w16 i hi), h.low, h.inW⟩,
    fun j hj => store (h.byte j hj)⟩
  intro i hi
  simp only [reset, IsaWitness.Release.Export.ReadReadyView.NormalLeaf, sameCfg]
  have a := h.normal i hi
  rw [Mapping.reset] at a
  exact a
end Fp
end CertiFFI.Card.Entry.CallSafety.Platform.Linked
end
