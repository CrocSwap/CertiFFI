/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Evidence.ProcessChecks
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.Complete
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Arch.Complete
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
open ProgramWitness ArchWitness OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open OSWitness.Standard.SealHardware OSWitness.Standard.V1ProcessFrame OSWitness.Deploy
open CertiFFI.Card.OS.Standard.Call IsaWitness.Std OSWitness.Linux.SealK
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def record : LaunchRecord where
  base := 4 * 0x100000
  stackLo := 0x70000000
  stackHi := 0x70010000
  rseqArea := 0x50000840
  vvar := 0x60000000
  vdso := 0x60010000
  fa := CertiFFI.Deploy.Seccomp.seccompFa
  main := 0
  tidOf := id

theorem placed : Placement record := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Only the low, untagged kernel records are VVAR/vDSO. Their pages are
reserved and nonresident. Only mapped anonymous pages have tagged aliases. -/
def region (v : VA) : Option OSWitness.Contract.Region :=
  if 0x60000000 ≤ v.toNat ∧ v.toNat < 0x60004000 then some ⟨⟨true,false,false⟩,.vvar⟩
  else if 0x60010000 ≤ v.toNat ∧ v.toNat < 0x60012000 then some ⟨⟨true,false,true⟩,.vdso⟩
  else (pageClass (vpn v * 4096)).map fun p => ⟨⟨true,p.1,p.2⟩,.anon⟩

def pins : Pins where
  regions := region
  stackReserve := fun v => record.stackLo.toNat ≤ v.toNat ∧ v.toNat < record.stackHi.toNat
  stackLimit := 0x10000
  filter := SignerV1Filter.v2Prog
  area := record.rseqArea
  len := 32
  sig := 0xd428bc00
  pacKeys := pacKeysOf state

def kernel := sealK pins

theorem mapWithin : MapWithin region state := by
  intro v e hm
  obtain ⟨_,_,h,_⟩ := mapping hm
  have hole : ¬(0x60000000 ≤ v.toNat ∧ v.toNat < 0x60004000) ∧
      ¬(0x60010000 ≤ v.toNat ∧ v.toNat < 0x60012000) := by
    have off : ∀ i < 18, pageClass (0x60000000 + i*4096) = none := by
      have h0 : (List.range 18).all (fun i => (pageClass (0x60000000 + i*4096)).isNone) = true :=
        by decide +kernel
      intro i hi
      exact Option.isNone_iff_eq_none.mp (List.all_eq_true.mp h0 _ (List.mem_range.mpr hi))
    have lim : ¬(0x60000000 ≤ v.toNat ∧ v.toNat < 0x60012000) := by
      intro hv
      have eq : vpn v * 4096 = 0x60000000 + (vpn v - 0x60000)*4096 := by
        unfold vpn untag; omega
      rw [eq,off _ (by unfold vpn untag; omega)] at h
      contradiction
    omega
  unfold region
  rw [ite_eq_right hole.1,ite_eq_right hole.2,h]
  exact ⟨_,rfl,fun _ => rfl,id,id⟩

theorem resume : linuxResumeInv state kernel 0 := by
  have os := maintained memory dataBacked
  exact resumeInv pins ⟨rfl,rfl,os.noStep⟩ mapWithin rfl
    ⟨os.software.edscrNonDebug,os.software.mair,os.software.e0pd1,os.memCfg.noAlignCheck⟩ dataBacked

private theorem addrRange (v a : VA) (size : Nat) (fits : a.toNat + size ≤ 2^64) :
    InRange a size v ↔ a.toNat ≤ v.toNat ∧ v.toNat < a.toNat + size := by
  have val (j : Nat) (hj : j < size) : (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show j < 2^64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  constructor
  · rintro ⟨j,hj,rfl⟩; rw [val j hj]; omega
  · intro h
    have hj : v.toNat - a.toNat < size := by omega
    refine ⟨_,hj,BitVec.eq_of_toNat_eq ?_⟩
    rw [val _ hj,Nat.add_sub_of_le h.1]

private theorem vvRange (v : VA) : InRange record.vvar vvarLen v ↔
    0x60000000 ≤ v.toNat ∧ v.toNat < 0x60004000 :=
  addrRange v record.vvar vvarLen (by decide +kernel)

theorem vvar (v : VA) : VvarByte kernel v ↔ InRange record.vvar vvarLen v := by
  rw [kernel,vvarByte_iff,vvRange]
  change (∃ r, region v = some r ∧ _) ↔ _
  unfold region
  split
  · rename_i h
    exact ⟨fun _ => h,fun _ => ⟨_,rfl,.inl rfl,rfl⟩⟩
  · rename_i h
    split
    · simp [h]
    · cases pageClass (vpn v * 4096) <;> simp [h]

theorem launch : LaunchMatches record kernel state := by
  refine ⟨rfl,vvar,?_,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨i,hi,rfl⟩
    change i < 8192 at hi
    have h : 0x60010000 ≤ (record.vdso + BitVec.ofNat 64 i).toNat ∧
        (record.vdso + BitVec.ofNat 64 i).toNat < 0x60012000 := by
      change 0x60010000 ≤ (0x60010000#64 + BitVec.ofNat 64 i).toNat ∧
        (0x60010000#64 + BitVec.ofNat 64 i).toNat < 0x60012000
      simp only [BitVec.toNat_add,BitVec.toNat_ofNat]; omega
    change ∃ p, region _ = some ⟨p,.vdso⟩
    rw [region,ite_eq_right (by omega),ite_eq_left h]
    exact ⟨_,rfl⟩
  · decide +kernel
  · decide +kernel
  · exact fun _ l u => .inl ⟨l,u⟩
  · rintro (h|⟨p,h⟩)
    · exact Nat.lt_irrefl _ h.2
    · have none : region record.stackHi = none := by decide +kernel
      change region record.stackHi = some _ at h
      rw [none] at h; contradiction
  · decide +kernel

theorem desc (p : Nat) (h : Descriptor state p) : tables p := by
  obtain ⟨v,c,hc,q,hq,j,hj,rfl⟩ := h
  have range := reads hc _ q hq
  unfold tables
  omega

theorem joint : X (setup tables) (input tables) record kernel state := by
  have vv : ∀ w, VvarByte kernel w → InRange record.vvar vvarLen w := fun w => (vvar w).mp
  refine ⟨arch placed,?_,program tables record kernel state placed (registers memory)
    readback (fun _ h => h.1) desc (fun v _ => noLazy _ v)
    (fun _ _ _ _ _ mv mw eq => ArchWitness.alias mv mw eq)⟩
  exact ⟨rfl,⟨rfl,rfl,rfl,allBlocked _,rfl⟩,mode _,resume,launch,
    ProcessChecks.quiet readback pins record rfl rfl,
    ProcessChecks.registered pins rfl rfl,ProcessChecks.flags readback,
    ProcessChecks.cs readback pins record rfl vv,ProcessChecks.tagged pins record vv⟩

end CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
end
