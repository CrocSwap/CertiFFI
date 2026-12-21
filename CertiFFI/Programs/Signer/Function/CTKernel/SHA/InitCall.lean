/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.InitLoop
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.InitExit
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Seed

/-! The two scalar helper boundaries. The decoder writes a little-endian scalar at
SP+8. The encoder writes its canonical bytes into the seed at SP+112. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Init
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Programs.Signer.Spec.Secp256k1
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open Gen.CtRfc6979InitBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

structure Call where
  s₀ : State
  init : StateSnap
  msg : Bytes 32
  key : Bytes 32
  data : Option (Bytes 32)
  ptr : BitVec 64
  keys : View

def Call.sp (c : Call) := c.init.sp - 240#64
def Call.ref (c : Call) : StateSnap := {c.init with sp := c.sp}
def Call.dst (c : Call) := c.init.g[0]
def Call.buf (c : Call) := c.sp + 47#64
def Call.beyond (c : Call) (q : BitVec 64) := 848 ≤ (q - (c.sp - 608#64)).toNat
def Call.seed (c : Call) := Drbg.seed c.msg c.key c.data none
def Call.scalar (c : Call) := Drbg.decode c.msg % Words.scalarModulus.toNat

structure Start (E : Env) (c : Call) : Prop where
  slots : Front.Slots E c.s₀ c.sp
  msg : Buffer c.init.V c.init.g[2] c.msg
  key : Buffer c.init.V c.init.g[1] c.key
  data : ∀ d, c.data = some d → Buffer c.init.V c.init.g[3] d
  flag : low c.init.g[4] ≠ 0#32 ↔ c.data.isSome
  msgSep : ∀ i, i < 32 → c.beyond (c.init.g[2] + BitVec.ofNat 64 i)
  keySep : ∀ i, i < 32 → c.beyond (c.init.g[1] + BitVec.ofNat 64 i)
  dataSep : c.data.isSome → ∀ i, i < 32 → c.beyond (c.init.g[3] + BitVec.ofNat 64 i)
  dstSep : ∀ i, i < 68 → c.beyond (c.dst + BitVec.ofNat 64 i)

structure Stable (c : Call) (t : StateSnap) : Prop where
  sp : t.sp = c.sp
  dst : t.g[19] = c.dst
  regs : ∀ i : Fin 31, 24 ≤ i.val → i.val < 29 → t.g[i.val] = c.init.g[i.val]
  saved : Front.Saved c.s₀ t.V c.sp c.init.g
  frame : ∀ q, c.beyond q → 68 ≤ (q - c.dst).toNat → t.V q = c.init.V q

structure Early (c : Call) (t : StateSnap) : Prop extends Stable c t where
  flag : low t.g[20] = low c.init.g[4]
  data : t.g[21] = c.init.g[3]
  key : t.g[22] = c.init.g[1]
  outside : ∀ q, c.beyond q → t.V q = c.init.V q

structure Written (t u : StateSnap) : Prop where
  sp : u.sp = t.sp
  regs : ∀ i : Fin 31, 19 ≤ i.val → i.val < 30 → u.g[i.val] = t.g[i.val]
  same : ∀ q, 32 ≤ (q - t.g[0]).toNat → u.V q = t.V q

def ScalarAt (v : Walk.Bytes) (p : BitVec 64) (r : Nat) :=
  ∀ i, i < 32 → v (p + BitVec.ofNat 64 i) =
    some ((BitVec.ofNat 256 r).extractLsb' (8 * i) 8)

structure Decoded (c : Call) (t u : StateSnap) : Prop extends Written t u where
  value : ScalarAt u.V t.g[0] c.scalar

structure Encoded (c : Call) (t u : StateSnap) : Prop extends Written t u where
  value : ∃ b : Bytes 32, Buffer u.V t.g[0] b ∧
    Drbg.decode b = c.scalar % Words.scalarModulus.toNat

structure DecodeArgs (c : Call) (t : StateSnap) : Prop extends Early c t where
  target : t.g[0] = c.sp + 8#64
  input : t.g[1] = c.init.g[2]
  bytes : Buffer t.V t.g[1] c.msg

structure EncodeArgs (c : Call) (t : StateSnap) : Prop extends Early c t where
  target : t.g[0] = c.buf + 65#64
  input : t.g[1] = c.sp + 8#64
  value : ScalarAt t.V t.g[1] c.scalar
  cursor : t.g[23] = c.buf

/-- Conditional contracts for the two relocated calls, each including its BL and RET. -/
structure ScalarCalls (E : Env) (base : BitVec 64) (c : Call) : Prop where
  decode : ∀ t, DecodeArgs c t → Contract E (pcAt base 12) (pcAt base 13)
    (atSnap c.s₀ t) (holds c.s₀ (Decoded c t))
  encode : ∀ t, EncodeArgs c t → Contract E (pcAt base 16) (pcAt base 17)
    (atSnap c.s₀ t) (holds c.s₀ (Encoded c t))

structure Reduced (c : Call) (t : StateSnap) : Prop extends Early c t where
  cursor : t.g[23] = c.buf
  bytes : Buffer t.V (c.buf + 65#64) (Drbg.reduceMsg c.msg)

variable {E : Env} {base : BitVec 64} {c : Call} {t u : StateSnap}

theorem Early.transfer (h : Early c t) (sp : u.sp = t.sp)
    (reg : ∀ i : Fin 31, 19 ≤ i.val → i.val ≠ 23 → i.val < 30 → u.g[i.val] = t.g[i.val])
    (mem : ∀ q, 176 ≤ (q - c.sp).toNat → u.V q = t.V q) :
    Early c u := by
  have far (q : BitVec 64) (out : c.beyond q) : u.V q = c.init.V q := by
    refine (mem q ?_).trans (h.outside q out)
    unfold Call.beyond at out
    simp only [BitVec.toNat_sub,BitVec.toNat_ofNat] at out ⊢
    omega
  refine ⟨⟨sp.trans h.sp,(reg 19 (by decide) (by decide) (by decide)).trans h.dst,
    fun i lo hi => (reg i (by omega) (by omega) (by omega)).trans (h.regs i lo hi),?_,
    fun q out _ => far q out⟩,(congrArg low (reg 20 (by decide) (by decide) (by decide))).trans h.flag,
    (reg 21 (by decide) (by decide) (by decide)).trans h.data,(reg 22 (by decide) (by decide) (by decide)).trans h.key,far⟩
  apply h.saved.transfer
  intro j lo hi
  apply mem
  simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
  omega

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Init
end
