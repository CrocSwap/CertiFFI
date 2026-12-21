/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.HmacInvoke

/-! Common HMAC call requirements for both RFC6979 routines. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open Gen.CtHmacSha256Blocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView Walk.Region
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

structure Site (E : Env) (s₀ : State) (base : BitVec 64) (ref : StateSnap)
    (ptr : BitVec 64) (keys : View) : Prop where
  image : Image E base
  ret : E.code (pcAt base 207) (Gen.CtHmacSha256.words 207)
  engine : Engine E s₀ base ref ptr keys
  slots : Front.Slots E s₀ (stack ref)
  write : ∀ i : Nat, i = 8 ∨ i = 24 ∨ i = 104 ∨ i = 120 →
    WriteNormalOK E s₀ (stack ref + BitVec.ofNat 64 i) 16 ∧
    Mem.Store.isAligned (stack ref + BitVec.ofNat 64 i) 8 = true
  space : Padding.Space E s₀ ref
  digest : Serialize.Space E s₀ (stack ref)
  copy : Copy.Access E s₀ (stack ref + 40#64) (Padding.addr ref) 32
  pad : Compression.Normal s₀ (stack ref + 72#64) 64
  tail : Compression.Normal s₀ (Padding.addr ref) 64
  first : CallAt E base 45
  body : CallAt E base 52
  innerLast : CallAt E base 120
  outerFirst : CallAt E base 157
  outerLast : CallAt E base 183

structure Access (E : Env) (s₀ : State) (ref : StateSnap)
    (dst key msg : BitVec 64) (n : Nat) : Prop where
  output : Restore.Space E s₀ (stack ref) dst
  keySep : ∀ i : Fin 32, Beyond ref (key + BitVec.ofNat 64 i.val)
  read : Copy.Access E s₀ key (stack ref + 72#64) 32
  msgSep : ∀ i, i < n → Beyond ref (msg + BitVec.ofNat 64 i)
  normal : Compression.Normal s₀ msg n
  low : msg.toNat + n ≤ 2 ^ 55

variable {E : Env} {s₀ : State} {base ptr : BitVec 64} {ref t : StateSnap} {keys : View}

theorem Engine.transfer (h : Engine E s₀ base ref ptr keys)
    (sp : t.sp = ref.sp) (same : ∀ i, i < 256 →
      t.V (ptr + BitVec.ofNat 64 i) = ref.V (ptr + BitVec.ofNat 64 i)) :
    Engine E s₀ base t ptr keys := by
  cases ref
  cases t
  dsimp at sp
  subst_vars
  refine ⟨h.image,h.slots,h.saves,h.normal,h.low,h.align,h.write,h.table,?_,h.keySep,h.relocated⟩
  intro i hi
  have a := h.keyRead i hi
  refine ⟨?_,a.normal,a.low⟩
  intro j hj
  refine Eq.trans ?_ (a.bytes j hj)
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact same _ (by omega)

def fromCaller (s₀ : State) (pc : BitVec 64) (t : StateSnap) (k : Bytes 32)
    (m : ByteArray) (ptr : BitVec 64) (keys : View) : Call :=
  ⟨s₀,linked pc t,k,m,ptr,keys⟩

theorem Site.requirements {k : Bytes 32} {m : ByteArray}
    (site : Site E s₀ base ref ptr keys) (pc : BitVec 64)
    (sp : t.sp = ref.sp) (same : ∀ i, i < 256 →
      t.V (ptr + BitVec.ofNat 64 i) = ref.V (ptr + BitVec.ofNat 64 i))
    (a : Access E s₀ ref t.g[0] t.g[1] t.g[2] m.size)
    (key : Buffer t.V t.g[1] k) (msg : Buffer t.V t.g[2] (⟨m,rfl⟩ : Bytes m.size))
    (n : (low t.g[3]).toNat = m.size) (len : Length m.size) :
    Requirements E base (fromCaller s₀ pc t k m ptr keys) := by
  have sep (i : Fin 32) : 304 ≤ (t.g[1] + BitVec.ofNat 64 i.val - stack ref).toNat := by
    have h := a.keySep i
    unfold Beyond at h
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at h ⊢
    omega
  have eng := site.engine.transfer (t := linked pc t) sp same
  cases ref
  cases t
  dsimp at sp
  subst_vars
  refine ⟨eng,⟨site.slots,?_,?_,?_,site.write⟩,
    ⟨len,?_,?_,?_,?_,?_⟩,⟨site.space.pair,site.space.byte⟩,
    site.digest,?_,?_,site.copy,site.pad,site.tail,
    site.first,site.body,site.innerLast,site.outerFirst,site.outerLast⟩
  all_goals simp [fromCaller,linked]
  · exact key
  · simpa [stack] using sep
  · exact a.read
  · exact n
  · exact msg
  · exact a.msgSep
  · exact a.normal
  · exact a.low
  · exact a.output
  · exact a.keySep

structure ResultOf (ref t : StateSnap) (k : Bytes 32) (m : ByteArray) (u : StateSnap) : Prop where
  data : Buffer u.V t.g[0] (Sha.hmac k.val m)
  sp : u.sp = ref.sp
  regs : ∀ i : Fin 31, 19 ≤ i.val → i.val < 30 → u.g[i.val] = t.g[i.val]
  frame : ∀ q, Beyond ref q → 32 ≤ (q - t.g[0]).toNat → u.V q = t.V q

theorem Site.run {pc : BitVec 64} {w : BitVec 32} {imm : BitVec 26} {k : Bytes 32} {m : ByteArray}
    (site : Site E s₀ base ref ptr keys)
    (link : Link E pc (pcAt base 0) imm)
    (resume : E.code (pc + 4#64) w) (lowPC : (pc + 4#64).toNat < 2 ^ 55)
    (sp : t.sp = ref.sp) (same : ∀ i, i < 256 →
      t.V (ptr + BitVec.ofNat 64 i) = ref.V (ptr + BitVec.ofNat 64 i))
    (a : Access E s₀ ref t.g[0] t.g[1] t.g[2] m.size)
    (key : Buffer t.V t.g[1] k) (msg : Buffer t.V t.g[2] (⟨m,rfl⟩ : Bytes m.size))
    (n : (low t.g[3]).toNat = m.size) (len : Length m.size) :
    Contract E pc (pc + 4#64) (atSnap s₀ t) (holds s₀ (ResultOf ref t k m)) := by
  have h := site.requirements pc sp same a key msg n len
  refine Contract.conseq (fun _ p => p)
    (invoke (t := t) site.image h site.ret link resume lowPC rfl) ?_
  rintro _ ⟨u,post,snap⟩
  refine ⟨u,⟨?_,post.sp.trans sp,?_,?_⟩,snap⟩
  · simpa [fromCaller,linked] using post.data
  · intro i lo hi
    simpa [fromCaller,linked,show i.val ≠ 30 by omega,show 30 ≠ i.val by omega] using post.regs i lo
  · intro q out far
    apply post.frame
    · simpa only [fromCaller,linked,Beyond,stack,sp] using out
    · simpa [fromCaller,linked] using far

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac
end
