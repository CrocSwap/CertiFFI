/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Evidence.Join
public import CertiFFI.Programs.Signer.Function.Runtime.Link.ExercisePath
public section
namespace CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
open ProgramWitness ArchWitness OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open OSWitness.Standard.SealHardware OSWitness.Standard.V1ProcessFrame OSWitness.Deploy
open CertiFFI.Card.OS.Standard.Call IsaWitness.Std OSWitness.Linux.SealK
open CertiFFI.Programs.Signer.Function.Card.LessThanBit LinkConsumers
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem isolated : RseqCsIsolated (record.tidOf record.main) kernel := by
  intro a ha i hi
  change (sealK pins).rseqReg 0 = some a at ha
  rw [rseqReg] at ha
  cases ha
  have c := ProcessChecks.cs readback pins record rfl (fun w => (vvar w).mp) i hi
  exact ⟨c.2.2.1,c.2.1,c.2.2.2⟩

theorem inFoot {v : VA} (h : v.toNat < 0x50000000) : SignerFootprint record v := by
  refine ⟨?_,?_,?_⟩
  · rw [← BitVec.testBit_toNat]; exact Nat.testBit_lt_two_pow (by omega)
  · rintro ⟨w,tag,j,hj,rfl⟩
    have small : vvarLen ≤ 0x10000 := by decide
    change (0x60000000#64 + BitVec.ofNat 64 j).toNat % 2^56 = _ at tag
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at tag
    omega
  · rintro ⟨w,tag,b,mem,j,hj,rfl⟩
    change b ∈ (linuxRseq 0x50000840#64).kernelFields at mem
    simp only [linuxRseq,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl <;> dsimp at hj <;> simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at tag <;> omega

theorem footprint {pa pb : VA} (ha : pa.toNat + 40 ≤ 0x50000000)
    (hb : pb.toNat + 40 ≤ 0x50000000) :
    ∀ v, InFc (addr record Facts.lessThanBitOff) pa pb v → SignerFootprint record v := by
  have code : (addr record Facts.lessThanBitOff).toNat + 140 ≤ 0x50000000 := by decide +kernel
  intro v hv
  apply inFoot
  rcases hv with ⟨i,hi,rfl⟩|⟨i,hi,h⟩
  · rw [BitVec.toNat_add,BitVec.toNat_ofNat]; omega
  · rcases h with rfl|rfl <;> simp only [BitVec.toNat_add,BitVec.toNat_ofNat,show (8 : BitVec 64).toNat = 8 by rfl] <;> omega


theorem quietAt {s : State}
    (zeros : ∀ i < 8, userMem s (ProcessChecks.base + 8 + BitVec.ofNat 64 i) = some 0) :
    LinuxQuiet (record.tidOf record.main) (SignerFootprint record) kernel (userSide s) := by
  have old := ProcessChecks.quiet readback pins record rfl rfl
  refine ⟨old.1,old.2,?_,old.4,old.5⟩
  intro a ha
  refine ⟨?_,(old.3 a ha).2⟩
  change (sealK pins).rseqReg 0 = some a at ha
  rw [rseqReg] at ha
  cases ha
  apply ProcessChecks.zeroRead
  intro i hi
  change (userMem s (ProcessChecks.base + 8 + BitVec.ofNat 64 i) <|> none) = some 0
  rw [zeros i hi]
  rfl

end CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
end
