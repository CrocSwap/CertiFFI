/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.EnvelopeFront
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.InnerContract

/-! Derive the signing call stack from the entry budget. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Envelope
open CertiFFI.Card Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtEcdsaSignEnvelopeBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
open IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open Walk.CalleeFrame

structure Call where
  s₀ : State
  init : SysSnap
  es : EcdsaSpec
  a : Inputs

def Call.sp (c : Call) := c.init.sp - 32#64
def Call.bottom (c : Call) := c.sp - 4096#64
def Call.outside (c : Call) (q : BitVec 64) := 4128 ≤ (q - c.bottom).toNat
def Call.front (c : Call) (base : BitVec 64) :=
  block0_out base c.init.g c.init.sp c.init.fl c.init.dit c.init.ssbs c.init.V
def Call.plain (c : Call) (base : BitVec 64) : StateSnap :=
  let t := c.front base
  ⟨t.g,t.sp,t.fl,t.V⟩
def Call.inner (c : Call) (base : BitVec 64) : Inner.Call :=
  ⟨c.s₀,linked (pcAt base 7) (c.plain base),c.es,c.a⟩

variable {c : Call} {E : Env} {base : BitVec 64}

theorem upper (h : ByteBudget E c.s₀ c.bottom 4128) : ByteBudget E c.s₀ c.sp 32 := by
  have sub := h.slice 256 32 (by decide)
  rw [show c.bottom + BitVec.ofNat 64 (16*256) = c.sp by unfold Call.bottom; bv_omega] at sub
  exact sub

theorem frontAccess (base : BitVec 64) (h : ByteBudget E c.s₀ c.bottom 4128) (f : Features c.s₀) :
    Block0Ok E c.s₀ base c.init.g c.init.sp c.init.fl c.init.dit c.init.ssbs c.init.V := by
  have slots := upper h
  have off : LoadStore.StpPre.offset ⟨1,124,30,31,29⟩ = -32#64 := by decide +kernel
  have eq : c.init.sp + -32#64 = c.sp := by rw [Call.sp,BitVec.sub_eq_add_neg]
  constructor <;> try simp only [baseOf,push,off,eq]
  · have al := slots.alignBits 2 (by decide)
    rw [show c.sp + BitVec.ofNat 64 (16*2) = c.init.sp by unfold Call.sp; bv_omega] at al
    exact al
  · simpa using (slots.write 0 16 (by decide)).1
  · exact slots.alignBot
  · exact (slots.write 16 8 (by decide)).1
  · exact slots.align8_at 2
  · intro _
    simpa [Call.sp] using slots.alignBits 0 (by decide)
  · exact f.dit
  · exact f.ssbs
  · exact f.sb

theorem innerSp (base : BitVec 64) (c : Call) : (c.inner base).init.sp = c.sp :=
  push base c.init.g c.init.sp c.init.fl c.init.dit c.init.ssbs c.init.V

theorem innerFrame (base : BitVec 64) (c : Call) :
    (c.inner base).init.V = save c.sp c.init.g[29] c.init.g[30] c.init.dit c.init.V :=
  saved base c.init.g c.init.sp c.init.fl c.init.dit c.init.ssbs c.init.V

theorem innerArg (base : BitVec 64) (c : Call) (j : Fin 31) (a : j.val ≠ 16)
    (b : j.val ≠ 29) (d : j.val ≠ 30) : (c.inner base).init.g[j.val] = c.init.g[j.val] := by
  simp (disch := omega) [Call.inner,linked,Call.plain,Call.front,kept _ _ _ _ _ _ _ j a b]

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Envelope
end
