/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.WriteEntry
public import CertiFFI.Card.Execution.Release.Export.BytePrefix
public import IsaWitness.Release.Export.InstructionFacts.Instruction.Atomic.AtomicVisible

@[expose] public noncomputable section
open IsaWitness
open IsaWitness.Std
open IsaWitness.Std.Leak
open IsaWitness.Std.Leak.TypedMem
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace CertiFFI.Card.Execution.Std.Leak.TypedMem
set_option autoImplicit false
variable [IsaWitness.ModelIface.Step.StepFacts]


open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Release.Instruction.Syndrome
variable [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [IsaWitness.ModelIface.Step.S3DcKit.Facts]
  [IsaWitness.ModelIface.Step.S3Straddle.Facts]
  [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [IsaWitness.ModelIface.Step.S3WriteP.Facts]
  [IsaWitness.ModelIface.Step.S3DataAbort.Facts]
  [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
  [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]


open IsaWitness.Cycle.Proof.User.Translation (ReadPAInjOn ReadDescDisjoint read_map_call
  data_backed_at_call wbMap_of_execInvW el0WritePA_before)
open IsaWitness.Release.Instruction.Atomic
namespace Recovered
set_option maxHeartbeats 2000000
variable {W : Footprint} {sX : State}
  (ram : DataMemoryBacked sX) (mem : MemPremises sX)
  (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
  (wb : WBMap sX)
include ram mem host wb

theorem memStore_injCut {s t : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {pair hi : Bool} {S : BitVec 64 → Prop} {w : BitVec (n * 8)}
    (hW : WriteReady s va acc n pair hi)
    (owned : ∀ y : BitVec 64, y.toNat ∈ (List.range n).map (va.toNat + ·) → S y)
    (hdis : ReadDescDisjoint sX)
    (inj : ReadPAInjOn sX (fun y => S y ∧ (el0WritePA? sX y).isSome))
    (low : va.toNat + n ≤ 2 ^ 55)
    (hrun : (Mem.Call.writePO va n acc pair hi w).run s = .ok () t ∨
      (hi = false ∧ (Mem.Call.writeP va n acc pair w).run s = .ok () t) ∨
      (pair = false ∧ hi = false ∧ (Mem.Call.write va n acc w).run s = .ok () t))
    (inv : ExecInvW W sX s) :
    ExecInvW W sX t ∧ ReadDescDisjoint t ∧
      ReadPAInjOn t (fun y => S y ∧ (el0WritePA? t y).isSome) ∧
      MemDoneCut s t [(true, va, n)] (byteWrites va (w.cast (Nat.mul_comm n 8)) n) := by
  have ready := hW
  obtain ⟨c,plan,I,A,M,size,pairSize,scope,eq,ok,little,ordered,_⟩ := ready
  have rel : Rel2.isReleaseAccType acc := ⟨A.data,I.nonsecure,I.plain⟩
  obtain ⟨post,pref,bytes⟩ := memStore_bytes ram mem host wb I.el0 rel hW hrun inv
  have rebase : ExecInvW ([] : Footprint) s s := by
    have hw := inv.1.1
    refine ⟨⟨⟨hw.1,hw.2.1,hw.2.2.1,hw.2.2.2.1,fun _ => rfl,?_⟩,
      fun k _ => LocAlg.copy_self k s.regs⟩,rfl⟩
    exact ⟨rfl,fun _ h => (h rfl).elim,fun _ _ _ _ _ _ =>
      ⟨fun _ _ _ => rfl,id,fun _ => rfl,.inr rfl⟩,fun _ h => h⟩
  have here := (memStore_bytes (data_backed_at_call ram inv) M
    (readFacts.controls ram inv host).2.1 (wbMap_of_execInvW wb inv) I.el0 rel hW hrun rebase).1
  have transfer {u : State} (hu : ExecInvW W sX u) :
      ReadPAInjOn u (fun y => S y ∧ (el0WritePA? u y).isSome) := by
    intro x hx
    obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp hx.2
    have prev := el0WritePA_before hu.1.1.2.2.2.2.2 (hu.1.1.2.2.2.2.1 x) hp
    exact (read_map_call hu).2 _ inj x ⟨hx.1,Option.isSome_iff_exists.mpr ⟨p,prev⟩⟩
  have cfg := fun i hi => (scope i hi).cfg
  have localInj : ReadPAInjOn s (fun y => va.toNat ≤ y.toNat ∧ y.toNat < va.toNat + n) := by
    intro y hy
    let i := y.toNat - va.toNat
    have hi : i < n := by unfold i; omega
    have add : va + BitVec.ofNat 64 i = y := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
        Nat.mod_eq_of_lt (by omega)]
      unfold i
      omega
    have hw := (entryView eq cfg hi).2.1
    rw [add] at hw
    exact transfer inv y ⟨owned y (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,by
      unfold i; omega⟩),Option.isSome_iff_exists.mpr ⟨_,hw⟩⟩
  refine ⟨post,(read_map_call post).1 hdis,transfer post,pref,Nat.le_refl _,?_,?_,?_⟩
  · intro b; rw [List.take_length]; exact bytes b
  · rw [List.take_length,StoreLoop.writeVAs_accBytes_write]; simp [byteWrites]
  intro q hq b seen
  have sep := (read_map_call inv).1 hdis
  have ti := takenInv_congr' (t := {t with tags := s.tags}) rfl rfl here.1.1.2.2.2.2.2
  obtain ⟨pa,addr,obs,orig⟩ := visible_after_taken ti sep (here.1.1.2.2.2.2.1 q) seen
  have hm := storePlanMem I A M size pairSize scope eq ok little ordered hrun
  rw [hm,Std.ExtHashMap.get?_eq_getElem?] at obs
  have val := planByteView eq cfg low sep localInj hq addr
    (fun i => (w.cast (Nat.mul_comm n 8)).extractLsb' (8 * i) 8)
  have obs := val.symm.trans obs
  rw [lastWrite_byteWrites va _ q n (by omega)]
  by_cases h : va.toNat ≤ q.toNat ∧ q.toNat < va.toNat + n
  · rw [ite_eq_left h] at obs ⊢
    exact Option.some.inj obs
  · rw [ite_eq_right h] at obs ⊢
    rw [orig,Std.ExtHashMap.get?_eq_getElem?]
    exact obs

theorem coupleStoreP {acc : AccessDescriptor} {H : Handler} {s t f g : State} {va : BitVec 64} {n :
  Nat}
    {pair hi : Bool} {w : BitVec (n * 8)} {op : State → Call Unit}
    {k : Unit → Prog} {S : BitVec 64 → Prop}
    (realOp : op s = .mem (.writePO va n acc pair hi w) ∨
      (hi = false ∧ op s = .mem (.writeP va n acc pair w)))
    (flatOp : op f = op s)
    (ready : WriteReady s va acc n pair hi)
    (owned : ∀ y : BitVec 64, y.toNat ∈ (List.range n).map (va.toNat + ·) → S y)
    (dis : ReadDescDisjoint sX)
    (inj : ReadPAInjOn sX (fun y => S y ∧ (el0WritePA? sX y).isSome))
    (low : va.toNat + n ≤ 2 ^ 55)
    (inv : ExecInvW W sX s)
    (real : (op s).run s = .ok () t) (flat : H (op f) f = .ok () g)
    (next : ExecInvW W sX t → ReadDescDisjoint t →
      ReadPAInjOn t (fun y => S y ∧ (el0WritePA? t y).isSome) →
      CutCoupled H plainAccsR plainWritesR (k ()) t g) :
    CutCoupled H plainAccsR plainWritesR (.call op k) s f := by
  have cutAt := memStore_injCut (W := W) (w := w) (t := t) ram mem host wb ready owned dis inj low
  have hrun := real
  rcases realOp with h | ⟨hhi, h⟩
  · rw [h] at hrun
    obtain ⟨post, d, i, cut⟩ := cutAt (.inl hrun) inv
    refine CutCoupled.call_ok (c := op) (k := k) (H := H) flat real ?_ (next post d i)
    rw [flatOp, h]
    exact cut
  · rw [h] at hrun
    obtain ⟨post, d, i, cut⟩ := cutAt (.inr (.inl ⟨hhi, hrun⟩)) inv
    refine CutCoupled.call_ok (c := op) (k := k) (H := H) flat real ?_ (next post d i)
    rw [flatOp, h]
    exact cut

end Recovered
end CertiFFI.Card.Execution.Std.Leak.TypedMem
