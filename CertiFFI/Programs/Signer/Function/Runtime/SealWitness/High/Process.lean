/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.High.Fetch
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.High.Stores
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Evidence.Join
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Defs

/-! The Linux side of the example process. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.HighWitness
open ArchWitness ProgramWitness Evidence
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open OSWitness.Standard.SealHardware OSWitness.Standard.V1ProcessFrame OSWitness.Deploy
open CertiFFI.Card.OS.Standard.Call IsaWitness.Std OSWitness.Linux.SealK
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Programs.Signer.Function.Card.LessThanBit (RseqCsIsolated)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem regs_eq : stateH.regs = (start ∅).regs := by
  have h : ∀ m : Memory, (start m).regs = (start ∅).regs := fun _ => rfl
  exact h memH

theorem up_add (n i : Nat) : up n + BitVec.ofNat 64 i = up (n + i) := by
  unfold up; rw [← BitVec.ofNat_add,Nat.add_assoc]

theorem up_nat {n : Nat} (h : n < 2^32) : (up n).toNat = W + n := by
  unfold up; rw [BitVec.toNat_ofNat]; omega

theorem stk_add (n i : Nat) : stk n + BitVec.ofNat 64 i = stk (n + i) := by
  unfold stk; rw [← BitVec.ofNat_add,Nat.add_assoc]

theorem stk_nat {n : Nat} (h : n < 2^30) : (stk n).toNat = S + n := by
  unfold stk; rw [BitVec.toNat_ofNat]; omega

theorem place_up {n : Nat} (h : n < 2^31) : Δ((up n).toNat) = n := by
  have e := up_nat (n := n) (by omega)
  have := placeOf (u := (up n).toNat) (by omega)
  omega

theorem place_stk {n : Nat} (h : n < 2^21) : Δ((stk n).toNat) = 0x80000000 + n := by
  have e := stk_nat (n := n) (by omega)
  have := placeOf (u := (stk n).toNat) (by omega)
  omega

def record : LaunchRecord where
  base := up bias
  stackLo := stk 0
  stackHi := stk 0x21000
  rseqArea := up 0x50000840
  vvar := up 0x60000000
  vdso := up 0x60010000
  fa := CertiFFI.Deploy.Seccomp.seccompFa
  main := 0
  tidOf := id

def region (v : VA) : Option OSWitness.Contract.Region :=
  if W + 0x60000000 ≤ v.toNat ∧ v.toNat < W + 0x60004000 then some ⟨⟨true,false,false⟩,.vvar⟩
  else if W + 0x60010000 ≤ v.toNat ∧ v.toNat < W + 0x60012000 then some ⟨⟨true,false,true⟩,.vdso⟩
  else if Inside(untag v) then (pageClass (vpn v * 4096)).map fun p => ⟨⟨true,p.1,p.2⟩,.anon⟩
  else none

def pins : Pins where
  regions := region
  stackReserve := fun v => record.stackLo.toNat ≤ v.toNat ∧ v.toNat < record.stackHi.toNat
  stackLimit := 0x800000
  filter := SignerV1Filter.v2Prog
  area := record.rseqArea
  len := 32
  sig := 0xd428bc00
  pacKeys := pacKeysOf stateH

def kernel := sealK pins

theorem mapWithin : MapWithin region stateH := by
  intro v e hm
  obtain ⟨_,_,h,_⟩ := mapping hm
  have pl := placeOf (present hm).1
  have lim : ¬(W + 0x60000000 ≤ v.toNat ∧ v.toNat < W + 0x60012000) := by
    have off : ∀ i < 18, pageClass (0x60000000 + i*4096) = none := by
      have h0 : (List.range 18).all (fun i => (pageClass (0x60000000 + i*4096)).isNone) = true :=
        by decide +kernel
      intro i hi
      exact Option.isNone_iff_eq_none.mp (List.all_eq_true.mp h0 _ (List.mem_range.mpr hi))
    intro hv
    have eq : vpn v * 4096 = 0x60000000 + (vpn v - 0x60000)*4096 := by
      unfold vpn untag at *; omega
    rw [eq,off _ (by unfold vpn untag at *; omega)] at h
    contradiction
  unfold region
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (present hm).1,h]
  exact ⟨_,rfl,fun _ => rfl,id,id⟩

theorem vvar (v : VA) (h : VvarByte kernel v) : InRange record.vvar vvarLen v := by
  rw [kernel,vvarByte_iff] at h
  obtain ⟨r,hr,kind,_⟩ := h
  change region v = some r at hr
  unfold region at hr
  split at hr
  · rename_i b
    have len : vvarLen = 0x4000 := by decide
    refine ⟨v.toNat - (W + 0x60000000),by omega,?_⟩
    change v = up 0x60000000 + _
    rw [up_add]
    apply BitVec.eq_of_toNat_eq
    rw [up_nat (by omega)]; omega
  · split at hr
    · cases hr; simp at kind
    · split at hr
      · obtain ⟨p,_,rfl⟩ := Option.map_eq_some_iff.mp hr
        simp at kind
      · cases hr

theorem byteAt {n : Nat} (h : n < 2^31) (pc : (pageClass (n/4096*4096)).isSome = true) :
    userMem stateH (up n) = some (highByte (BitVec.ofNat 64 n)) := by
  obtain ⟨⟨w,x⟩,pc⟩ := Option.isSome_iff_exists.mp pc
  exact (readbackAt (by rw [up_nat (by omega)]; omega) (place_up h) pc).1

theorem stackByte {n : Nat} (h : n < 0x21000) :
    userMem stateH (stk n) = some (highByte (BitVec.ofNat 64 (0x80000000 + n))) :=
  (readbackAt (by rw [stk_nat (by omega)]; omega) (place_stk (by omega))
    (pageClass_stack (by omega) (by omega))).1

private theorem zeros : ∀ i : Fin 24, (pageClass ((0x50000840 + i.val)/4096*4096)).isSome = true ∧
    highByte (BitVec.ofNat 64 (0x50000840 + i.val)) = 0 := by decide +kernel

private theorem zeroAt (i : Nat) (h : i < 24) : userMem stateH (up (0x50000840 + i)) = some 0 := by
  rw [byteAt (by omega) (zeros ⟨i,h⟩).1]
  exact congrArg some (zeros ⟨i,h⟩).2

theorem csZero (i : Nat) (h : i < 8) :
    userMem stateH (record.rseqArea + 8 + BitVec.ofNat 64 i) = some 0 := by
  change userMem stateH (up 0x50000840 + BitVec.ofNat 64 8 + BitVec.ofNat 64 i) = _
  rw [up_add,up_add,Nat.add_assoc]
  exact zeroAt (8 + i) (by omega)

/-- Bytes of the two windows away from the kernel's own records, with all their tagged aliases. -/
theorem foot {n : Nat} (h : (W ≤ n ∧ n < W + 0x50000840) ∨ (S ≤ n ∧ n < S + 2^21)) {v : VA}
    (tag : v.toNat % 2^56 = n % 2^56) : SignerFootprint record v := by
  refine ⟨?_,?_,?_⟩
  · change v.toNat.testBit 55 = false
    simp [Nat.testBit_eq_decide_div_mod_eq]; omega
  · rintro ⟨w,t,j,hj,rfl⟩
    have small : vvarLen ≤ 0x10000 := by decide
    change (up 0x60000000 + BitVec.ofNat 64 j).toNat % 2^56 = _ at t
    rw [up_add,up_nat (by omega)] at t
    omega
  · rintro ⟨w,t,b,mem,j,hj,rfl⟩
    change b ∈ (linuxRseq (up 0x50000840)).kernelFields at mem
    have area : (up 0x50000840).toNat = W + 0x50000840 := up_nat (by decide)
    simp only [linuxRseq,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl <;> dsimp at hj <;>
      simp only [BitVec.toNat_add,BitVec.toNat_ofNat,area] at t <;> omega

theorem environment {P : VA → Prop} (sub : ∀ v, P v → SignerFootprint record v) :
    Environment record P kernel stateH := by
  have vv : ∀ w, VvarByte (sealK pins) w → InRange record.vvar vvarLen w := vvar
  have areaNat : record.rseqArea.toNat = W + 0x50000840 := up_nat (by decide)
  have pending : IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend stateH.regs := by
    rw [regs_eq]
    unfold IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend; decide +kernel
  have quiet : LinuxQuiet (record.tidOf record.main) P kernel (userSide stateH) := by
    refine ⟨handled pins,threads pins,?_,?_,fun v _ => noLazy pins v⟩
    · intro a ha
      change (sealK pins).rseqReg 0 = some a at ha
      rw [rseqReg] at ha
      cases ha
      refine ⟨ProcessChecks.zeroRead _ _ _ ?_,?_⟩
      · intro i hi
        change (userMem stateH (record.rseqArea + 8 + BitVec.ofNat 64 i) <|> none) = some 0
        rw [csZero i hi]; rfl
      · intro v hv
        rintro ⟨w,hw,ht⟩
        exact (sub v hv).2.2 ⟨w,ht,hw⟩
    · intro a ha
      change (sealK pins).rseqReg 0 = some a at ha
      rw [rseqReg] at ha
      cases ha
      have h : ∀ j : Fin 8, (record.rseqArea+8+BitVec.ofNat 64 j.val).getLsbD 55 = false := by
        decide +kernel
      exact fun i hi => h ⟨i,hi⟩
  have isolated : RseqCsIsolated (record.tidOf record.main) kernel := by
    intro a ha i hi
    change (sealK pins).rseqReg 0 = some a at ha
    rw [rseqReg] at ha
    cases ha
    refine ⟨?_,noSync pins _,fun t _ => noOwner pins _ t⟩
    intro w hw ht
    obtain ⟨j,hj,rfl⟩ := vvar w hw
    have small : vvarLen ≤ 0x10000 := by decide
    change (up 0x60000000 + BitVec.ofNat 64 j).toNat % 2^56 =
      (up 0x50000840 + BitVec.ofNat 64 8 + BitVec.ofNat 64 i).toNat % 2^56 at ht
    rw [up_add,up_add,up_add,up_nat (by omega),up_nat (by omega)] at ht
    omega
  have flags : readLE (userMem stateH) (record.rseqArea + 16) 4 = some 0 := by
    apply ProcessChecks.zeroRead
    intro i hi
    change userMem stateH (up 0x50000840 + BitVec.ofNat 64 16 + BitVec.ofNat 64 i) = _
    rw [up_add,up_add,Nat.add_assoc]
    exact zeroAt (16 + i) (by omega)
  exact ⟨rfl,pending,rfl,allBlocked pins,rfl,(mode pins).1,quiet,isolated,
    ⟨32,pins.sig,rfl,Nat.le_refl _,by rw [areaNat]; decide⟩,flags,
    fun v hv => ProcessChecks.tagged pins record vv v (sub v hv)⟩

end CertiFFI.Programs.Signer.Runtime.Seal.HighWitness
end
