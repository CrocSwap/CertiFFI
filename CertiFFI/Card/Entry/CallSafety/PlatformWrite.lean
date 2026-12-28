/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Platform
public import CertiFFI.Card.Entry.CallSafety.PlatformWritePage
public import CertiFFI.Card.Entry.CallSafety.PlatformAlias
import CertiFFI.Card.Rules.Release.Export.KitMem
import IsaWitness.Base.Tools.InputDecide

/-! A loaded, initialized walk cursor for short images with a four-byte output window. -/
open IsaWitness.Release.Export.S3Rebuild (NextWordFacts)
open IsaWitness.Release.Export.Walk (Ready)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.PlatformWrite
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.SynCore
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Release.Export.FormInventory
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open S3Rebuild
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
open Platform (word state code backed)
open KitMem OpStep

/-- The descriptor permits stores. The run contract only permits bytes 132–135.
At most 15 instructions fit between entry and this output window. -/
def env (d : SynCore.Input) (n : Nat) (ret : BitVec 64) : Env :=
  { Platform.env d n ret with writes := fun q => 132 ≤ q.toNat ∧ q.toNat < 136 }

variable {n : Nat} {ret : BitVec 64}

theorem safe {d : SynCore.Input} (hn : n ≤ 15) (stop : 72 + 4 * n ≤ ret.toNat) :
    (env d n ret).Safe := by
  have h := Platform.safe (d := d) (by omega) stop
  refine ⟨h.region,h.miss,h.low,?_⟩
  rintro _ _ ⟨i,hi,rfl,rfl⟩ j hj ⟨y,⟨lo,up⟩,tag⟩
  change 132 ≤ y.toNat at lo
  change y.toNat < 136 at up
  have bound : (BitVec.ofNat 64 (72 + 4 * i) + BitVec.ofNat 64 j).toNat < 132 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have eq := (tagEq_iff_of_lt (Nat.lt_trans bound (by decide)) (Nat.lt_trans up (by decide))).mp tag
  rw [eq] at bound
  omega

variable [d : SynCore.Input]

theorem writeNormalOK (rwPage : d.writable = true) (i : Nat) (lo : 132 ≤ i) (hi : i < 136) :
    WriteNormalOK (env d n ret) (state d) (BitVec.ofNat 64 i) 1 := by
  have low : (BitVec.ofNat 64 i).toNat + 1 ≤ 2^55 := by rw [BitVec.toNat_ofNat]; omega
  refine ⟨⟨⟨?_, ?_, low⟩, ?_⟩, ?_⟩
  · unfold state
    rw [seeReset_stS]
    exact noAlias low
  · intro j hj
    obtain rfl : j = 0 := by omega
    unfold state
    rw [seeReset_stS, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact writeByte rwPage i lo hi
  · rintro q ⟨j,hj,tag⟩
    obtain rfl : j = 0 := by omega
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at tag
    refine ⟨_,?_,tag⟩
    change 132 ≤ (BitVec.ofNat 64 i).toNat ∧ (BitVec.ofNat 64 i).toNat < 136
    rw [BitVec.toNat_ofNat]
    omega
  · intro j hj
    obtain rfl : j = 0 := by omega
    unfold state
    rw [seeReset_stS, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact normalLeaf rwPage i hi

theorem fetch (rwPage : d.writable = true) (hn : n ≤ 15)
    (stat : ∀ i < n, LineCert.WordStatic (word d i))
    {p : BitVec 64} {w : BitVec 32} (site : (env d n ret).code p w) : FetchAt stS p w := by
  obtain ⟨i,hi,rfl,rfl⟩ := site
  refine ⟨?_, stat i hi, fun j => d.pageByte (72 + 4 * i + j), ?_, rfl⟩
  · rw [BitVec.toNat_ofNat]
    omega
  · intro j hj
    rw [seeReset_stS, ← BitVec.ofNat_add]
    have h := readByte rwPage (72 + 4 * i + j) (by omega)
    exact ⟨h.1,h.2,backed _⟩

private theorem quiet : QuietPend stS.regs := by
  refine ⟨?_, Or.inl ?_⟩ <;> input_decide

private theorem noLS : featureAt (seeReset stS).regs .FEAT_LS64 = false := by
  rw [seeReset_stS]
  input_decide

private theorem ready {w : BitVec 32} (ft : FetchAt stS 0x48#64 w) :
    Ready stS 0x48#64 w := by
  obtain ⟨img,hi,eq⟩ := ft.image
  have atPC := hi.codeAt (k := 0) (by decide)
  simp only [BitVec.add_zero] at atPC
  have st := ft.static
  rw [← eq] at st
  obtain ⟨cls,l,i,e,k,retry,_,_⟩ := st
  have p : (seeReset stS).regs._PC = 0x48#64 := pc
  have N : NextWordFacts fullInventory (seeReset stS) (img 0) (img 1) (img 2) (img 3) :=
    ⟨by rw [seeReset_stS]; exact cfg0, by rw [p]; exact ft.aligned,
      by rw [p]; exact atPC, cls,l,i,e,k,retry⟩
  refine ⟨pc,el,quiet,by rw [seeReset_stS]; exact btypeNext,ft.aligned,
    ⟨_,_,_,_,eq,atPC⟩,fun j hj => hi.backed hj,?_⟩
  rw [← eq]
  exact S3RebuildStart.start_of_entry (by rw [seeReset_stS]; exact chip)
    (by rw [seeReset_stS]; exact maintained) (by rw [seeReset_stS]; exact entryRun)
    (by rw [seeReset_stS]; exact cfgScope) (by rw [seeReset_stS]; exact emu)
    (by rw [seeReset_stS]; exact SynCore.userP) N (by simp [noLS]) (fun _ _ hw => hw)

theorem initial (rwPage : d.writable = true) (pos : 0 < n) (hn : n ≤ 15)
    (stat : ∀ i < n, LineCert.WordStatic (word d i)) (zero : d.btype = 0#2) :
    At (env d n ret) 0x48#64 (state d) := by
  unfold state
  have first : (env d n ret).code 0x48#64 (word d 0) := code d ret 0 pos
  refine ⟨pc,word d 0,first,ready (fetch rwPage hn stat first),?_,?_,?_,
    fun _ _ site => fetch rwPage hn stat site⟩
  · intro c hc
    rw [seeReset_stS] at hc
    obtain ⟨_,_,_,scope,small⟩ := cfg0 (d := d)
    rw [scope.cfg] at hc
    cases hc
    exact small
  · exact .inl (btype.trans zero)
  · rw [seeReset_stS]
    exact readDescDisjoint

end CertiFFI.Card.Entry.CallSafety.PlatformWrite
end
