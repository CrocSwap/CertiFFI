/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.PlatformPage
import IsaWitness.Base.Tools.InputDecide

/-! A loaded, initialized walk cursor for short read-only images. -/
open IsaWitness.Release.Export.S3Rebuild (NextWordFacts)
open IsaWitness.Release.Export.Walk (Ready)
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Platform
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.SynCore
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Release.Export.FormInventory
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open S3Rebuild
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
variable [d : SynCore.Input] {n : Nat} {ret : BitVec 64}

theorem fetch (ro : d.writable = false) (hn : n ≤ 16)
    (stat : ∀ i < n, LineCert.WordStatic (word d i))
    {p : BitVec 64} {w : BitVec 32} (site : (env d n ret).code p w) : FetchAt stS p w := by
  obtain ⟨i,hi,rfl,rfl⟩ := site
  refine ⟨?_, stat i hi, fun j => d.pageByte (72 + 4 * i + j), ?_, rfl⟩
  · rw [BitVec.toNat_ofNat]
    omega
  · intro j hj
    rw [seeReset_stS, ← BitVec.ofNat_add]
    have h := readByte ro (72 + 4 * i + j) (by omega)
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

theorem initial (ro : d.writable = false) (pos : 0 < n) (hn : n ≤ 16)
    (stat : ∀ i < n, LineCert.WordStatic (word d i)) (zero : d.btype = 0#2) :
    At (env d n ret) 0x48#64 (state d) := by
  unfold state
  have first : (env d n ret).code 0x48#64 (word d 0) := code d ret 0 pos
  refine ⟨pc,word d 0,first,ready (fetch ro hn stat first),?_,?_,?_,
    fun _ _ site => fetch ro hn stat site⟩
  · intro c hc
    rw [seeReset_stS] at hc
    obtain ⟨_,_,_,scope,small⟩ := cfg0 (d := d)
    rw [scope.cfg] at hc
    cases hc
    exact small
  · exact .inl (btype.trans zero)
  · rw [seeReset_stS]
    exact readDescDisjoint

end CertiFFI.Card.Entry.CallSafety.Platform
end
