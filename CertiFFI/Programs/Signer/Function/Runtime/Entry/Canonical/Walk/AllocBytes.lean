/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Ranges
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Invoke
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Environment
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.Alloc
public import CertiFFI.Card.Rules.Release.Export.AbiBytes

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
open Push.Ent (le wr)
open KitMem

/-- Interpret the callee data with the actual register file and actual
byte view at the BL target. -/
def allocArgs (r : LaunchRecord) (a : IscRt) (s : State) : Alloc.Ent :=
  ⟨r.base,s.regs.gpr,s.regs.SP_EL0,a.tls,a.cnt,a.heap,a.pg,a.blk,a.nxt,a.used,userMem s⟩

abbrev BytesAt {n : Nat} (m : VA → Option (BitVec 8)) (a : VA) (v : BitVec n) :=
  ∀ j < n / 8, m (a + BitVec.ofNat 64 j) = some (le v j)

theorem wordBytes {s : State} {a v : VA} (h : Seal.WordAt s a v) : BytesAt (userMem s) a v :=
  AbiBytes.read64_bytes h

theorem bytesLow {m : VA → Option (BitVec 8)} {a v : VA} (h : BytesAt m a v) :
    BytesAt m a (v.setWidth 32) := by
  intro i hi
  rw [h i (by omega)]
  apply congrArg some
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp [le,BitVec.getLsbD_extractLsb',show 8 * i + j < 32 by omega]

theorem writeHit {m : VA → Option (BitVec 8)} {a : VA} {n : Nat} (v : BitVec n)
    (lo : n / 8 < 2^64) : BytesAt (wr m a (n/8) (le v)) a v := by
  intro i hi
  simp only [wr,BitVec.add_comm a,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans hi lo),hi,↓reduceIte]

theorem writeMiss {m : VA → Option (BitVec 8)} {a b : VA} {n k : Nat} {v : BitVec n}
    {f : Nat → BitVec 8} (h : BytesAt m b v) (ha : a.toNat + k ≤ 2^55)
    (hb : b.toNat + n/8 ≤ 2^55) (d : Apart (a,k) (b,n/8)) :
    BytesAt (wr m a k f) b v := by
  intro i hi
  rw [wr]
  split
  · rename_i hit
    apply False.elim
    apply missSpan ha hb d i hi
    exact ⟨_,hit,by rw [BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_comm a,BitVec.sub_add_cancel]⟩
  · exact h i hi

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
