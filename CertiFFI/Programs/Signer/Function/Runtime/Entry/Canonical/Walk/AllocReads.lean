/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.AllocBytes

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl
open OSWitness.Contract OSWitness.Linux OSWitness.Machine
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step (el0ReadByte_seeReset)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local instance] SveV1Closed.modelFacts_ForArch SveV1Closed.step_StepFacts
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_PropsWalk

open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary

/-- Disjointness of only the addresses that the warm path reads or writes.
The page slot and the TLS heap pointer are read before the counter store. -/
structure Placement (e : Alloc.Ent) : Prop where
  stack : e.fp.toNat + 32 ≤ 2^55
  tls : e.tls.toNat + 48 ≤ 2^55
  slot : e.slot.toNat + 8 ≤ 2^55
  page : e.pg.toNat + 20 ≤ 2^55
  block : e.blk.toNat + 8 ≤ 2^55
  st : Apart (e.fp,32) (e.tls + 32#64,16)
  ss : Apart (e.fp,32) (e.slot,8)
  sp : Apart (e.fp,32) (e.pg + 8#64,12)
  sb : Apart (e.fp,32) (e.blk,8)
  tp : Apart (e.tls + 32#64,8) (e.pg + 8#64,12)
  tb : Apart (e.tls + 32#64,8) (e.blk,8)

structure AllocWords (e : Alloc.Ent) : Prop where
  cnt : BytesAt e.V (e.tls + 32#64) e.cnt
  heap : BytesAt e.V (e.tls + 40#64) e.heap
  slot : BytesAt e.V e.slot e.pg
  blk : BytesAt e.V (e.pg + 8#64) e.blk
  nxt : BytesAt e.V e.blk e.nxt
  used : BytesAt e.V (e.pg + 16#64) e.used

variable {e : Alloc.Ent}

theorem allocReads (p : Placement e) (data : AllocWords e) :
    e.Reads 10 (e.tls + 32#64) e.cnt ∧ e.Reads 10 (e.tls + 40#64) e.heap ∧
    e.Reads 13 e.slot e.pg ∧ e.Reads 15 (e.pg + 8#64) e.blk ∧
    e.Reads 17 e.blk e.nxt ∧ e.Reads 18 (e.pg + 16#64) e.used ∧
    e.Reads 24 (e.fp + 16#64) e.g0[19] ∧ e.Reads 25 e.fp (e.g0[30] ++ e.g0[29]) := by
  obtain ⟨stack,tls,slot,page,block,st,ss,sp,sb,tp,tb⟩ := p
  simp only [Apart,BitVec.toNat_add,BitVec.toNat_ofNat] at st ss sp sb tp tb slot
  unfold Alloc.Ent.Reads
  simp only [Alloc.Ent.viewAt,Alloc.Ent.stepV]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change BytesAt _ _ e.cnt
    refine writeMiss (writeMiss (data.cnt) ?_ ?_ ?_) ?_ ?_ ?_
    all_goals (try simp only [Apart,BitVec.toNat_add,BitVec.toNat_ofNat])
    all_goals omega
  · change BytesAt _ _ e.heap
    refine writeMiss (writeMiss (data.heap) ?_ ?_ ?_) ?_ ?_ ?_
    all_goals (try simp only [Apart,BitVec.toNat_add,BitVec.toNat_ofNat])
    all_goals omega
  · change BytesAt _ _ e.pg
    refine writeMiss (writeMiss (data.slot) ?_ ?_ ?_) ?_ ?_ ?_
    all_goals (try simp only [Apart,BitVec.toNat_add,BitVec.toNat_ofNat])
    all_goals omega
  · change BytesAt _ _ e.blk
    refine writeMiss (writeMiss (writeMiss (data.blk) ?_ ?_ ?_) ?_ ?_ ?_) ?_ ?_ ?_
    all_goals (try simp only [Apart,BitVec.toNat_add,BitVec.toNat_ofNat])
    all_goals omega
  · change BytesAt _ _ e.nxt
    refine writeMiss (writeMiss (writeMiss (data.nxt) ?_ ?_ ?_) ?_ ?_ ?_) ?_ ?_ ?_
    all_goals (try simp only [Apart,BitVec.toNat_add,BitVec.toNat_ofNat])
    all_goals omega
  · change BytesAt _ _ e.used
    refine writeMiss (writeMiss (writeMiss (data.used) ?_ ?_ ?_) ?_ ?_ ?_) ?_ ?_ ?_
    all_goals (try simp only [Apart,BitVec.toNat_add,BitVec.toNat_ofNat])
    all_goals omega
  · change BytesAt _ _ e.g0[19]
    refine writeMiss (writeMiss (writeMiss (writeMiss (writeMiss (writeHit _ (by decide)) ?_ ?_ ?_) ?_ ?_ ?_) ?_ ?_ ?_) ?_ ?_ ?_) ?_ ?_ ?_
    all_goals (try simp only [Apart,BitVec.toNat_add,BitVec.toNat_ofNat])
    all_goals omega
  · change BytesAt _ _ (e.g0[30] ++ e.g0[29])
    refine writeMiss (writeMiss (writeMiss (writeMiss (writeMiss (writeMiss (writeHit _ (by decide)) ?_ ?_ ?_) ?_ ?_ ?_) ?_ ?_ ?_) ?_ ?_ ?_) ?_ ?_ ?_) ?_ ?_ ?_
    all_goals (try simp only [Apart,BitVec.toNat_add,BitVec.toNat_ofNat])
    all_goals omega

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
