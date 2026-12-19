/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1SealK
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.Setup
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.Evidence.ProcessChecks
open ProgramWitness OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open OSWitness.Standard.SealHardware OSWitness.Standard.V1ProcessFrame OSWitness.Deploy
open CertiFFI.Card.OS.Standard.Call IsaWitness.Std OSWitness.Linux.SealK
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
abbrev base : VA := 0x50000840

theorem zeroRead (m : VA → Option (BitVec 8)) (v : VA) (n : Nat)
    (h : ∀ i < n, m (v + BitVec.ofNat 64 i) = some 0) : readLE m v n = some 0 := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    have first : m v = some 0 := by simpa using h 0 (by omega)
    have tail := ih (v+1#64) (by
      intro i hi
      have e : (v+1#64)+BitVec.ofNat 64 i = v + BitVec.ofNat 64 (i+1) := by
        rw [BitVec.add_assoc,BitVec.add_comm (1#64),BitVec.ofNat_add]
      rw [e]
      exact h _ (by omega))
    rw [readLE, first, tail]
    rfl

variable {s : State} (read : Readback s) (p : Pins) (r : LaunchRecord)
include read in
theorem csByte (i : Nat) (hi : i < 8) : userMem s (base+8+BitVec.ofNat 64 i) = some 0 := by
  have h : ∀ j : Fin 8, (pageClass (page (base+8+BitVec.ofNat 64 j.val))).isSome = true ∧
      virtualByte (base+8+BitVec.ofNat 64 j.val) = 0 := by decide +kernel
  exact (read.mem (h ⟨i,hi⟩).1).trans (congrArg some (h ⟨i,hi⟩).2)
include read in
theorem flags : readLE (userMem s) (base + 16) 4 = some 0 := by
  apply zeroRead
  intro i hi
  have h : ∀ j : Fin 4, (pageClass (page (base+16+BitVec.ofNat 64 j.val))).isSome = true ∧
      virtualByte (base+16+BitVec.ofNat 64 j.val) = 0 := by decide +kernel
  exact (read.mem (h ⟨i,hi⟩).1).trans (congrArg some (h ⟨i,hi⟩).2)

theorem registered (hp : p.area = base) (hl : p.len = 32) :
    ∃ len sig, (sealK p).rseqReg 0 = some (base,len,sig) ∧
      32 ≤ len ∧ base.toNat % 2^56 + len ≤ 2^55 :=
  ⟨32,p.sig,by rw [rseqReg,hp,hl],Nat.le_refl _,by decide⟩

include read in
theorem quiet (hp : p.area = base) (hr : r.rseqArea = base) :
    LinuxQuiet 0 (SignerFootprint r) (sealK p) (userSide s) := by
  refine ⟨handled p,threads p,?_,?_,fun v _ => noLazy p v⟩
  · intro a ha
    rw [rseqReg,hp] at ha
    cases ha
    refine ⟨zeroRead _ _ _ ?_,?_⟩
    · intro i hi
      change (userMem s (base + 8 + BitVec.ofNat 64 i) <|> none) = some 0
      rw [csByte read i hi]
      rfl
    · intro v hv
      rintro ⟨w,hw,ht⟩
      apply hv.2.2
      rw [hr]
      exact ⟨w,ht,hw⟩
  · intro a ha
    rw [rseqReg,hp] at ha
    cases ha
    intro i hi
    have h : ∀ j : Fin 8, (base+8+BitVec.ofNat 64 j.val).getLsbD 55 = false := by decide
    exact h ⟨i,hi⟩

theorem tagged (hvvar : ∀ w, VvarByte (sealK p) w → InRange r.vvar vvarLen w)
    (v : VA) (h : SignerFootprint r v) :
    ¬ InBuffersT [⟨r.vvar,vvarLen⟩] v ∧
    (∀ w, VvarByte (sealK p) w → ¬ TagAlias w v) ∧
    ¬ InBuffersT (linuxRseq r.rseqArea).kernelFields v := by
  refine ⟨?_,fun w hw ht => h.2.1 ⟨w,ht,hvvar w hw⟩,?_⟩
  · rintro ⟨w,⟨b,hb,hw⟩,ht⟩
    simp only [List.mem_singleton] at hb
    subst b
    exact h.2.1 ⟨w,ht,hw⟩
  · rintro ⟨w,hw,ht⟩
    exact h.2.2 ⟨w,ht,hw⟩

include read in
theorem cs (hv : r.vvar = 0x60000000)
    (hvvar : ∀ w, VvarByte (sealK p) w → InRange r.vvar vvarLen w) (i : Nat) (hi : i < 8) :
    let va := base+8+BitVec.ofNat 64 i
    userMem s va = some 0 ∧ ¬ (sealK p).syncSet va ∧
      (∀ w, VvarByte (sealK p) w → ¬ TagAlias w va) ∧
      ∀ t, t ≠ 0 → (sealK p).owner va ≠ some t := by
  refine ⟨csByte read i hi,noSync p _,?_,fun t _ => noOwner p _ t⟩
  intro w hw ht
  obtain ⟨j,hj,rfl⟩ := hvvar w hw
  rw [hv] at ht
  have bound : vvarLen ≤ 0x10000 := by decide
  unfold TagAlias at ht
  simp only [base,BitVec.toNat_add,BitVec.toNat_ofNat] at ht
  change (0x60000000 + j % 2^64) % 2^64 % 2^56 = (0x50000848 + i % 2^64) % 2^64 % 2^56 at ht
  omega
end CertiFFI.Programs.Signer.Runtime.Seal.Evidence.ProcessChecks
end
