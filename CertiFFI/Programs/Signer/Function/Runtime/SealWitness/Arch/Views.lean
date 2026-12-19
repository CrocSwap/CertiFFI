/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Arch.Translate

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open OSWitness.Machine ProgramWitness
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000

variable {c : Cfg} {v : VA} {w x : Bool}

def rd : Access := ⟨false,true,false,true⟩
def wrAcc : Access := ⟨false,false,true,true⟩
def fe : Access := ⟨true,false,false,true⟩

theorem result (hc : Low c) (tb : c.tbid = false) (hv : untag v < 2^31)
    (pc : pageClass (vpn v * 4096) = some (w,x)) (a : Access) :
    okResult (translate c (memOf state) a v) =
      if allowed a w x then some (physAt v,none) else none := by
  unfold okResult
  rw [(translations hc tb hv pc a).2.2]
  cases allowed a w x <;> rfl

theorem views (hv : untag v < 2^31)
    (pc : pageClass (vpn v * 4096) = some (w,x)) :
    el0ReadPA? state v = some (physAt v) ∧
    el0Write? state v = (if w then some (physAt v,none) else none) ∧
    el0FetchPA? state v = (if x then some (physAt v) else none) ∧
    userMem state v = state.mem.get? (physAt v) := by
  obtain ⟨c,h,hc,tb⟩ := lowConfig hv
  have r := result hc tb hv pc rd
  have a := result hc tb hv pc wrAcc
  have b := result hc tb hv pc fe
  simp only [allowed,rd,wrAcc,fe,Bool.not_not,Bool.true_and,Bool.false_and,Bool.not_false,
    Bool.false_eq_true,↓reduceIte] at r a b
  have mmio : isMMIO (physAt v) = false := by
    change (physAt v >>> 16 == 0x2c00 || physAt v >>> 16 == 0x3c00) = false
    simp [physAt,Nat.shiftRight_eq_div_pow]; omega
  simp only [userMem,el0ReadByte?,el0ReadPA?,el0Write?,el0FetchPA?,h,
    Option.bind_eq_bind,Option.bind_some,r,a,b,mmio]
  cases x <;> exact ⟨rfl, trivial, rfl, rfl⟩

theorem mappedView (hv : untag v < 2^31)
    (pc : pageClass (vpn v * 4096) = some (w,x)) :
    ∃ m, userMap state v = some m ∧ m.pa = physAt v ∧ m.perms = ⟨true,w,x⟩ ∧
      m.af = true ∧ m.dbm = false ∧ m.writeUpdate = none := by
  obtain ⟨c,h,hc,tb⟩ := lowConfig hv
  have f := facts hc hv pc
  obtain ⟨r,a,b,_⟩ := views hv pc
  let t := translate c (memOf state) rd v
  have tr : readTranslation state v = some t := by
    unfold readTranslation UserTranslation.readTranslation; rw [h]; rfl
  have ok : okAttrs t = some (physAt v,c.attrs rd (pte v).toNat) := by
    unfold okAttrs UserTranslation.okAttrs t
    rw [(translations hc tb hv pc rd).2.2]
    rfl
  have lf : t.leaf = some (3,atWord (2048 + vpn v),pte v,{}) :=
    (translations hc tb hv pc rd).1
  have af : (pte v).getLsbD 10 = true := f.af
  have db : (pte v).getLsbD 51 = false := f.dbm
  unfold userMap
  rw [tr]
  have retained : (some t).filter (fun r => (okAttrs r).isSome) = some t := by simp [ok]
  rw [retained]
  cases w <;> cases x <;> simp [ok,lf,r,a,b,af] <;> exact db

theorem readback : Readback state := by
  intro v h
  have l := mapped_low h
  have eq : untag v = v.toNat := Nat.mod_eq_of_lt (by omega)
  have hv : untag v < 2^31 := by omega
  have ep : vpn v * 4096 = page v := by rw [vpn,eq]; rfl
  have he : pageClass (vpn v * 4096) = some (wr v,ex v) := by
    rw [ep]; unfold wr ex
    unfold mapped at h
    cases p : pageClass (page v) with
    | none => rw [p] at h; contradiction
    | some a => rfl
  obtain ⟨m,hm,pa,pe,_⟩ := mappedView hv he
  obtain ⟨_,_,fetch,mem⟩ := views hv he
  have phys : physAt v = 0x400000000 + v.toNat := by rw [physAt,eq]
  refine ⟨mem.trans (phys.symm ▸ programByte v h),m,hm,pa.trans phys,?_,?_,?_,?_,?_⟩
  · rw [pe]
  · rw [pe]
  · rw [pe]
  · rw [pa,phys]; exact programByte v h
  · intro e; rw [fetch,e,pa]; rfl

end CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
end
