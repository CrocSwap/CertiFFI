/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.PlatformPage
public import CertiFFI.Card.Entry.CallSafety.Static
import IsaWitness.Base.Tools.InputDecide

/-! A shared read-only image with possibly disjoint code extents. An entry
is a byte address in the checked instruction list. Caller registers can
vary without changing the text or its static checks. -/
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

def valid (bytes : Page) (sites : List Nat) (ret : BitVec 64) : Bool :=
  sites.all fun i => decide (i + 4 ≤ 4096 ∧ i + 4 ≤ ret.toNat ∧ i % 4 = 0) &&
    rangeOK i 4 && Static.staticCheck (wordAt bytes i)

variable {bytes : Page} {sites : List Nat} {ret : BitVec 64}

private theorem atSite (ok : valid bytes sites ret = true) {i : Nat} (hi : i ∈ sites) :
    (i + 4 ≤ 4096 ∧ i + 4 ≤ ret.toNat ∧ i % 4 = 0) ∧
    rangeOK i 4 = true ∧ LineCert.WordStatic (wordAt bytes i) := by
  unfold valid at ok
  have h := List.all_eq_true.mp ok i hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,Static.static_of_check h.2⟩

theorem safe (ok : valid bytes sites ret = true) : (imageEnv bytes sites ret).Safe := by
  constructor
  · rintro _ _ ⟨i,hi,rfl,rfl⟩
    have fit := (atSite ok hi).1.1
    change (BitVec.ofNat 64 i).toNat ∈ sites
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega)]
    exact hi
  · rintro _ _ ⟨i,hi,rfl,rfl⟩ he
    have stop := (atSite ok hi).1.2.1
    change BitVec.ofNat 64 i = ret at he
    rw [← he, BitVec.toNat_ofNat] at stop
    omega
  · rintro _ _ ⟨i,hi,rfl,rfl⟩
    have fit := (atSite ok hi).1.1
    rw [BitVec.toNat_ofNat]
    omega
  · rintro _ _ _ _ _ ⟨_,h,_⟩
    exact h

theorem det (ok : valid bytes sites ret = true) : CodeDet (imageEnv bytes sites ret).code := by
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

theorem fetch (ro : d.writable = false) (ok : valid d.pageByte sites ret = true)
    {p : BitVec 64} {w : BitVec 32} (site : (imageEnv d.pageByte sites ret).code p w) :
    FetchAt (SynCore.Placed.state entry) p w := by
  obtain ⟨i,hi,rfl,rfl⟩ := site
  obtain ⟨⟨fit,_,al⟩,checked,stat⟩ := atSite ok hi
  refine ⟨?_,stat,fun j => d.pageByte (i+j),?_,rfl⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega)]
    exact al
  · intro j hj
    rw [SynCore.Placed.reset, ← BitVec.ofNat_add]
    have h := (byteOfRange checked j hj).readAt entry ro
    exact ⟨h.1,h.2,backedAt entry _⟩

private theorem quiet (a : BitVec 64) : QuietPend (SynCore.Placed.state a).regs := by
  refine ⟨?_, Or.inl ?_⟩ <;> input_decide

private theorem noLS (a : BitVec 64) :
    featureAt (seeReset (SynCore.Placed.state a)).regs .FEAT_LS64 = false := by
  rw [SynCore.Placed.reset]
  input_decide

private theorem scopeAt (low : entry.toNat < 2^55) :
    cfgAt (SynCore.Placed.state entry) entry = cfgAt (SynCore.Placed.state entry) 0x48#64 := by
  apply SvebViewKeep.cfgAt_sameHalf _ _ _
  have h : entry.getLsbD 55 = false := by
    rw [BitVec.getLsbD]
    exact Nat.testBit_lt_two_pow low
  exact h.trans (by decide)

private theorem ready (low : entry.toNat < 2^55) {w : BitVec 32}
    (ft : FetchAt (SynCore.Placed.state entry) entry w) : Ready (SynCore.Placed.state entry) entry w := by
  obtain ⟨img,hi,eq⟩ := ft.image
  have atPC := hi.codeAt (k := 0) (by decide)
  simp only [BitVec.add_zero] at atPC
  have st := ft.static
  rw [← eq] at st
  obtain ⟨cls,l,i,e,k,retry,_,_⟩ := st
  have p : (seeReset (SynCore.Placed.state entry)).regs._PC = entry := by rw [SynCore.Placed.reset] <;> rfl
  have N : NextWordFacts fullInventory (seeReset (SynCore.Placed.state entry)) (img 0) (img 1) (img 2) (img 3) :=
    ⟨by rw [SynCore.Placed.reset]; exact SynCore.Placed.cfg0 entry (scopeAt low), by rw [p]; exact ft.aligned,
      by rw [p]; exact atPC, cls,l,i,e,k,retry⟩
  refine ⟨rfl,el,quiet entry,by rw [SynCore.Placed.reset]; exact btypeNext,ft.aligned,
    ⟨_,_,_,_,eq,atPC⟩,fun j hj => hi.backed hj,?_⟩
  rw [← eq]
  exact S3RebuildStart.start_of_entry (by rw [SynCore.Placed.reset]; exact SynCore.Placed.chip entry)
    (by rw [SynCore.Placed.reset]; exact SynCore.Placed.maintained entry)
    (by rw [SynCore.Placed.reset]; exact SynCore.Placed.entryRun entry)
    (by rw [SynCore.Placed.reset]; exact SynCore.Placed.cfgScope entry)
    (by rw [SynCore.Placed.reset]; exact SynCore.Placed.emu entry)
    (by rw [SynCore.Placed.reset]; exact SynCore.Placed.userP entry)
    N (by simp [noLS]) (fun _ _ hw => hw)

theorem initialAt (ro : d.writable = false) (ok : valid d.pageByte sites ret = true)
    {i : Nat} (hi : i ∈ sites) :
    At (imageEnv d.pageByte sites ret) (BitVec.ofNat 64 i) (SynCore.Placed.state (BitVec.ofNat 64 i)) := by
  have low : (BitVec.ofNat 64 i).toNat < 2^55 := by
    have fit := (atSite ok hi).1.1
    rw [BitVec.toNat_ofNat]
    omega
  have first : (imageEnv d.pageByte sites ret).code (BitVec.ofNat 64 i) (wordAt d.pageByte i) :=
    ⟨i,hi,rfl,rfl⟩
  refine ⟨rfl,_,first,ready low (fetch ro ok first),?_,?_,?_,fun _ _ site => fetch ro ok site⟩
  · intro c hc
    rw [SynCore.Placed.reset] at hc
    obtain ⟨_,_,_,scope,small⟩ := SynCore.Placed.cfg0 _ (scopeAt (d := d) low)
    rw [scope.cfg] at hc
    cases hc
    exact small
  · exact btype
  · rw [SynCore.Placed.reset]
    exact SynCore.Placed.readDescDisjoint _

theorem readElement (entry : BitVec 64) (a n : Nat) (x : BitVec (n * 8))
    (ro : d.writable = false) (ok : rangeOK a n = true)
    (eq : ∀ j : Fin n, d.pageByte (a+j.val) = x.extractLsb' (8*j.val) 8) :
    ReadOK (SynCore.Placed.state entry) (el0ReadByte? (seeReset (SynCore.Placed.state entry)))
      (BitVec.ofNat 64 a) n x := by
  refine ⟨?_,?_,?_⟩
  · intro j hj
    rw [SynCore.Placed.reset, ← BitVec.ofNat_add, ((byteOfRange ok j hj).readAt entry ro).1]
    exact congrArg some (eq ⟨j,hj⟩)
  · intro j hj
    rw [SynCore.Placed.reset, ← BitVec.ofNat_add]
    exact (byteOfRange ok j hj).normalAt entry ro
  · simp only [rangeOK, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [BitVec.toNat_ofNat]
    omega

theorem readWord (entry : BitVec 64) (a : Nat) (x : BitVec 64)
    (ro : d.writable = false) (ok : rangeOK a 8 = true)
    (eq : ∀ j : Fin 8, d.pageByte (a+j.val) = x.extractLsb' (8*j.val) 8) :
    ReadOK (SynCore.Placed.state entry) (el0ReadByte? (seeReset (SynCore.Placed.state entry)))
      (BitVec.ofNat 64 a) 8 x :=
  readElement entry a 8 x ro ok eq

end CertiFFI.Card.Entry.CallSafety.Platform.Linked
end
