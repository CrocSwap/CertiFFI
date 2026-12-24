/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.High.Translate

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.HighWitness
open ArchWitness
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open OSWitness.Machine ProgramWitness
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000

variable {c : Cfg} {v : VA} {w x : Bool}

def rd : Access := ⟨false,true,false,true⟩
def wrAcc : Access := ⟨false,false,true,true⟩
def fe : Access := ⟨true,false,false,true⟩

theorem result (hc : Low c) (tb : c.tbid = false) (hv : Inside(untag v))
    (pc : pageClass (vpn v * 4096) = some (w,x)) (a : Access) :
    okResult (translate c (memOf stateH) a v) =
      if allowed a w x then some (physAt v,none) else none := by
  unfold okResult
  rw [(translations hc tb hv pc a).2.2]
  cases allowed a w x <;> rfl

theorem views (hv : Inside(untag v))
    (pc : pageClass (vpn v * 4096) = some (w,x)) :
    el0ReadPA? stateH v = some (physAt v) ∧
    el0Write? stateH v = (if w then some (physAt v,none) else none) ∧
    el0FetchPA? stateH v = (if x then some (physAt v) else none) ∧
    userMem stateH v = stateH.mem.get? (physAt v) := by
  obtain ⟨c,h,hc,tb⟩ := lowConfig hv
  have r := result hc tb hv pc rd
  have a := result hc tb hv pc wrAcc
  have b := result hc tb hv pc fe
  simp only [allowed,rd,wrAcc,fe,Bool.not_not,Bool.true_and,Bool.false_and,Bool.not_false,
    Bool.false_eq_true,↓reduceIte] at r a b
  have mmio : isMMIO (physAt v) = false := by
    have big : 0x400000000 ≤ physAt v := by unfold physAt; exact Nat.le_add_right _ _
    generalize physAt v = p at big
    change (p >>> 16 == 0x2c00 || p >>> 16 == 0x3c00) = false
    simp [Nat.shiftRight_eq_div_pow]; omega
  -- keep the kernel from computing with the window address
  generalize physAt v = p at r a b mmio ⊢
  simp only [userMem,el0ReadByte?,el0ReadPA?,el0Write?,el0FetchPA?,h,
    Option.bind_eq_bind,Option.bind_some,r,a,b,mmio]
  cases x <;> exact ⟨rfl, trivial, rfl, rfl⟩

theorem mappedView (hv : Inside(untag v))
    (pc : pageClass (vpn v * 4096) = some (w,x)) :
    ∃ m, userMap stateH v = some m ∧ m.pa = physAt v ∧ m.perms = ⟨true,w,x⟩ ∧
      m.af = true ∧ m.dbm = false ∧ m.writeUpdate = none := by
  obtain ⟨c,h,hc,tb⟩ := lowConfig hv
  have f := facts hc hv pc
  obtain ⟨r,a,b,_⟩ := views hv pc
  let t := translate c (memOf stateH) rd v
  have tr : readTranslation stateH v = some t := by
    unfold readTranslation UserTranslation.readTranslation; rw [h]; rfl
  have ok : okAttrs t = some (physAt v,c.attrs rd (pte v).toNat) := by
    unfold okAttrs UserTranslation.okAttrs t
    rw [(translations hc tb hv pc rd).2.2]
    rfl
  have lf : t.leaf = some (3,atWord (2560 + vpn v),pte v,{}) :=
    (translations hc tb hv pc rd).1
  have af : (pte v).getLsbD 10 = true := f.af
  have db : (pte v).getLsbD 51 = false := f.dbm
  unfold userMap
  rw [tr]
  have retained : (some t).filter (fun r => (okAttrs r).isSome) = some t := by simp [ok]
  rw [retained]
  cases w <;> cases x <;> simp [ok,lf,r,a,b,af] <;> exact db

/-- Page of an untagged address, by place. -/
def pageH (v : VA) : Nat := Δ(v.toNat) / 4096 * 4096
def mapped (v : VA) : Prop := Inside(v.toNat) ∧ (pageClass (pageH v)).isSome = true
def wr (v : VA) : Bool := ((pageClass (pageH v)).getD (false,false)).1
def ex (v : VA) : Bool := ((pageClass (pageH v)).getD (false,false)).2

/-- One mapped byte, by its place `q`. -/
theorem readbackAt {v : VA} {q : Nat} {w x : Bool} (inside : Inside(v.toNat)) (hq : Δ(v.toNat) = q)
    (pc : pageClass (q/4096*4096) = some (w,x)) :
    userMem stateH v = some (highByte (BitVec.ofNat 64 q)) ∧
    ∃ m, userMap stateH v = some m ∧ m.pa = 0x400000000 + q ∧
      m.perms.read = true ∧ m.perms.write = w ∧ m.perms.exec = x ∧
      stateH.mem.get? m.pa = some (highByte (BitVec.ofNat 64 q)) ∧
      (x = true → el0FetchPA? stateH v = some m.pa) := by
  have eq : untag v = v.toNat := by unfold untag; omega
  have hv : Inside(untag v) := by rw [eq]; exact inside
  have small : q < 0x80200000 := by have := placeOf inside; omega
  have ep : vpn v * 4096 = q/4096*4096 := by unfold vpn; rw [eq,hq]
  have he : pageClass (vpn v * 4096) = some (w,x) := by rw [ep]; exact pc
  have phys : physAt v = 0x400000000 + q := by unfold physAt; rw [eq,hq]
  obtain ⟨m,hm,pa,pe,_⟩ := mappedView hv he
  obtain ⟨_,_,fetch,mem⟩ := views hv he
  rw [phys] at pa fetch mem
  have byte := programByteOf q small (by rw [pc]; rfl)
  refine ⟨mem.trans byte,m,hm,pa,?_,?_,?_,?_,?_⟩
  · rw [pe]
  · rw [pe]
  · rw [pe]
  · rw [pa]; exact byte
  · intro e; rw [fetch,e,pa]; rfl

/-- Every mapped byte is readable, holds the intended value and has the intended rights. -/
theorem readbackOf (v : VA) (h : mapped v) :
    userMem stateH v = some (highByte (BitVec.ofNat 64 Δ(v.toNat))) ∧
    ∃ m, userMap stateH v = some m ∧ m.pa = 0x400000000 + Δ(v.toNat) ∧
      m.perms.read = true ∧ m.perms.write = wr v ∧ m.perms.exec = ex v ∧
      stateH.mem.get? m.pa = some (highByte (BitVec.ofNat 64 Δ(v.toNat))) ∧
      (ex v = true → el0FetchPA? stateH v = some m.pa) := by
  have pc : pageClass (Δ(v.toNat)/4096*4096) = some (wr v,ex v) := by
    have p := h.2
    unfold wr ex
    unfold pageH at p ⊢
    generalize pageClass (Δ(v.toNat)/4096*4096) = o at p ⊢
    cases o with
    | none => contradiction
    | some a => rfl
  exact readbackAt h.1 rfl pc

end CertiFFI.Programs.Signer.Runtime.Seal.HighWitness
end
