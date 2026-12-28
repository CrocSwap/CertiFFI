/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.PlatformRange
public import CertiFFI.Card.Entry.CallSafety.PlatformStart
public import CertiFFI.Card.Entry.CallSafety.Static
import IsaWitness.Base.Tools.InputDecide

/-! A shared read-only image with possibly disjoint code extents. An entry
is a byte address in the checked instruction list. Caller registers can
vary without changing the text or its static checks. -/
open IsaWitness.Release.Export.S3Rebuild (NextWordFacts)
open IsaWitness.Release.Export.Walk (Ready)
@[expose] public noncomputable section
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

abbrev Page := Nat → BitVec 8

def wordAt (bytes : Page) (i : Nat) : BitVec 32 :=
  codeWord (bytes i) (bytes (i+1)) (bytes (i+2)) (bytes (i+3))

def imageEnv (bytes : Page) (sites : List Nat) (ret : BitVec 64) : Env where
  code p w := ∃ i ∈ sites, p = BitVec.ofNat 64 i ∧ w = wordAt bytes i
  region p := p.toNat ∈ sites
  writes _ := False
  ret := ret

def valid (m : Mapping) (bytes : Page) (sites : List Nat) (ret : BitVec 64) : Bool :=
  sites.all fun i => decide (i + 4 ≤ 2^48 ∧ (i + 4 ≤ ret.toNat ∨ ret.toNat < i) ∧ i % 4 = 0) &&
    m.rangeOK i 4 && Static.staticCheck (wordAt bytes i)

variable {m : Mapping} {bytes : Page} {sites : List Nat} {ret : BitVec 64}

private theorem atSite (ok : valid m bytes sites ret = true) {i : Nat} (hi : i ∈ sites) :
    (i + 4 ≤ 2^48 ∧ (i + 4 ≤ ret.toNat ∨ ret.toNat < i) ∧ i % 4 = 0) ∧
    m.rangeOK i 4 = true ∧ LineCert.WordStatic (wordAt bytes i) := by
  unfold valid at ok
  have h := List.all_eq_true.mp ok i hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,Static.static_of_check h.2⟩

theorem safe (ok : valid m bytes sites ret = true) : (imageEnv bytes sites ret).Safe := by
  constructor
  · rintro _ _ ⟨i,hi,rfl,rfl⟩
    have fit := (atSite ok hi).1.1
    change (BitVec.ofNat 64 i).toNat ∈ sites
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega)]
    exact hi
  · rintro _ _ ⟨i,hi,rfl,rfl⟩ he
    have stop := (atSite ok hi).1.2.1
    change BitVec.ofNat 64 i = ret at he
    have fit := (atSite ok hi).1.1
    rw [← he, BitVec.toNat_ofNat] at stop
    omega
  · rintro _ _ ⟨i,hi,rfl,rfl⟩
    have fit := (atSite ok hi).1.1
    rw [BitVec.toNat_ofNat]
    omega
  · rintro _ _ _ _ _ ⟨_,h,_⟩
    exact h

theorem det (ok : valid m bytes sites ret = true) : CodeDet (imageEnv bytes sites ret).code := by
  rintro _ _ _ ⟨i,hi,rfl,rfl⟩ ⟨j,hj,h,rfl⟩
  have fi := (atSite ok hi).1.1
  have fj := (atSite ok hj).1.1
  have e := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at e
  rw [show i = j by omega]

def linked (bytes : Page) (sites : List Nat) (pc : Nat → BitVec 64)
    (words : Nat → BitVec 32) (count : Nat) : Bool :=
  (List.range count).all fun i =>
    decide ((pc i).toNat ∈ sites) && words i == wordAt bytes (pc i).toNat

theorem links {pc : Nat → BitVec 64} {words : Nat → BitVec 32} {count : Nat}
    (ok : linked bytes sites pc words count = true) :
    ∀ i < count, (imageEnv bytes sites ret).code (pc i) (words i) := by
  intro i hi
  unfold linked at ok
  have h := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨(pc i).toNat,h.1,by simp,h.2⟩

variable [d : SynCore.Input] {entry : BitVec 64}

theorem fetch (_ro : d.writable = false) (ok : valid m d.pageByte sites ret = true)
    {p : BitVec 64} {w : BitVec 32} (site : (imageEnv d.pageByte sites ret).code p w) :
    FetchAt (state m entry) p w := by
  obtain ⟨i,hi,rfl,rfl⟩ := site
  obtain ⟨⟨fit,_,al⟩,checked,stat⟩ := atSite ok hi
  refine ⟨?_,stat,fun j => d.pageByte (i+j),?_,rfl⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega)]
    exact al
  · intro j hj
    rw [Mapping.reset, ← BitVec.ofNat_add]
    have h := (Mapping.byteOfRange checked j hj).read entry
    exact ⟨h.1,h.2,Mapping.fetchBacked (Mapping.byteOfRange checked j hj).valid entry _⟩

private theorem quiet (m : Mapping) (a : BitVec 64) : QuietPend (state m a).regs := by
  refine ⟨?_, Or.inl ?_⟩ <;> input_decide

private theorem noLS (m : Mapping) (a : BitVec 64) :
    featureAt (seeReset (state m a)).regs .FEAT_LS64 = false := by
  rw [Mapping.reset]
  input_decide

private theorem scopeAt (low : entry.toNat < 2^55) :
    cfgAt (state m entry) entry = cfgAt (state m entry) 0x48#64 := by
  apply SvebViewKeep.cfgAt_sameHalf _ _ _
  have h : entry.getLsbD 55 = false := by
    rw [BitVec.getLsbD]
    exact Nat.testBit_lt_two_pow low
  exact h.trans (by decide)

omit d in
private theorem chipMem {s : State} (chip : IsaWitness.Release.Export.Assumptions.ChipPremises s)
    (mem : Std.ExtHashMap Nat (BitVec 8)) :
    IsaWitness.Release.Export.Assumptions.ChipPremises { s with mem := mem } :=
  ⟨chip.aa64el0, chip.noAArch32Above, chip.implementationParameters, chip.securityEncoding,
    chip.census, chip.intCfg, chip.nonSecure, chip.gcsEnRes0, chip.ls64Dep, chip.noMteStoreOnly,
    chip.mte4PAuth2, chip.el3SysTrapRes0⟩

private theorem ready (hm : m.checked = true) (low : entry.toNat < 2^55) {w : BitVec 32}
    (ft : FetchAt (state m entry) entry w) : Ready (state m entry) entry w := by
  obtain ⟨img,hi,eq⟩ := ft.image
  have atPC := hi.codeAt (k := 0) (by decide)
  simp only [BitVec.add_zero] at atPC
  have st := ft.static
  rw [← eq] at st
  obtain ⟨cls,l,i,e,k,retry,_,_⟩ := st
  have p : (seeReset (state m entry)).regs._PC = entry := by rw [Mapping.reset] <;> rfl
  have N : NextWordFacts fullInventory (seeReset (state m entry)) (img 0) (img 1) (img 2) (img 3) :=
    ⟨by rw [Mapping.reset]; exact m.cfg0 entry hm (scopeAt (m := m) low), by rw [p]; exact ft.aligned,
      by rw [p]; exact atPC, cls,l,i,e,k,retry⟩
  refine ⟨rfl,el,quiet m entry,by rw [Mapping.reset]; exact btypeNext,ft.aligned,
    ⟨_,_,_,_,eq,atPC⟩,fun j hj => hi.backed hj,?_⟩
  rw [← eq]
  exact S3RebuildStart.start_of_entry (by rw [Mapping.reset]; exact chipMem (SynCore.Placed.chip entry) (state m entry).mem)
    (by rw [Mapping.reset]; exact m.maintained entry hm)
    (by rw [Mapping.reset]; exact m.entryRun entry)
    (by rw [Mapping.reset]; exact m.cfgScope entry)
    (by rw [Mapping.reset]; exact m.emu entry)
    (by rw [Mapping.reset]; exact m.userP entry)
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
    rw [Mapping.reset] at hc
    obtain ⟨_,_,_,scope,small⟩ := m.cfg0 _ hm (scopeAt (d := d) (m := m) low)
    rw [scope.cfg] at hc
    cases hc
    exact small
  · exact Or.inr ((Mapping.byteOfRange (atSite ok hi).2.1 0 (by decide)).unguarded _)
  · rw [Mapping.reset]
    exact Mapping.disjoint hm _

theorem readElement (m : Mapping) (entry : BitVec 64) (a n : Nat) (x : BitVec (n * 8))
    (_ro : d.writable = false) (ok : m.rangeOK a n = true)
    (eq : ∀ j : Fin n, d.pageByte (a+j.val) = x.extractLsb' (8*j.val) 8) :
    ReadOK (state m entry) (el0ReadByte? (seeReset (state m entry)))
      (BitVec.ofNat 64 a) n x := by
  refine ⟨?_,?_,?_⟩
  · intro j hj
    rw [Mapping.reset, ← BitVec.ofNat_add, ((Mapping.byteOfRange ok j hj).read entry).1]
    exact congrArg some (eq ⟨j,hj⟩)
  · intro j hj
    rw [Mapping.reset, ← BitVec.ofNat_add]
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

end CertiFFI.Card.Entry.CallSafety.Platform.Linked
end
