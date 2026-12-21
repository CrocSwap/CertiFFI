/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.FinalCall
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Restore

/-! HMAC-SHA256 on the four public message lengths used by the signer.
The five call sites are relocated and the RET is outside the generated straight-line blocks. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep
open Gen.CtHmacSha256Blocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000

structure Call where
  s₀ : State
  init : StateSnap
  key : Bytes 32
  message : ByteArray
  ptr : BitVec 64
  keys : View

structure Requirements (E : Env) (base : BitVec 64) (c : Call) : Prop where
  engine : Engine E c.s₀ base c.init c.ptr c.keys
  start : Start E c.s₀ c.init c.key
  message : Full.Message c.s₀ c.init c.message
  space : Padding.Space E c.s₀ c.init
  digest : Serialize.Space E c.s₀ (stack c.init)
  output : Restore.Space E c.s₀ (stack c.init) c.init.g[0]
  apart : ∀ i : Fin 32, Beyond c.init (c.init.g[1] + BitVec.ofNat 64 i.val)
  copy : Copy.Access E c.s₀ (stack c.init + 40#64) (Padding.addr c.init) 32
  pad : Compression.Normal c.s₀ (stack c.init + 72#64) 64
  tail : Compression.Normal c.s₀ (Padding.addr c.init) 64
  first : CallAt E base 45
  body : CallAt E base 52
  innerLast : CallAt E base 120
  outerFirst : CallAt E base 157
  outerLast : CallAt E base 183

structure Post (c : Call) (u : StateSnap) : Prop where
  data : Buffer u.V c.init.g[0] (Sha.hmac c.key.val c.message)
  sp : u.sp = c.init.sp
  regs : ∀ i : Fin 31, 19 ≤ i.val → u.g[i.val] = c.init.g[i.val]
  frame : ∀ q, Beyond c.init q → 32 ≤ (q - c.init.g[0]).toNat → u.V q = c.init.V q

variable {E : Env} {base : BitVec 64} {c : Call} {t : StateSnap}

theorem restore (base : BitVec 64) (len : Length c.message.size)
    (h : FinalOutput c.s₀ c.init c.key c.message t) :
    Post c (Restore.out base t.g t.sp t.fl t.V (stateView (outputState c.key c.message)) c.init.g) := by
  let x := stateView (outputState c.key c.message)
  refine ⟨?_,(Restore.stack base t.g t.sp t.fl t.V x c.init.g).trans ?_,
    Restore.regs base t.g t.sp t.fl t.V x c.init.g,?_⟩
  · have words := Restore.stored base t.g t.sp t.fl t.V c.init.g (outputState c.key c.message)
    rw [h.dst] at words
    exact outer c.key c.message len words
  · rw [h.sp]
    unfold stack
    bv_omega
  · intro q out far
    rw [← h.dst] at far
    exact (Restore.frame base t.g t.sp t.fl t.V x c.init.g q far).trans (h.frame q out)

theorem finish (im : Image E base) (h : Requirements E base c) :
    Contract E (pcAt base 184) (pcAt base 207)
      (holds c.s₀ (FinalOutput c.s₀ c.init c.key c.message)) (holds c.s₀ (Post c)) := by
  apply fromHolds
  intro v pre
  let x := stateView (outputState c.key c.message)
  let r := c.init.g
  have access := Restore.access base v.g v.sp v.fl v.V r (E := E) (s₀ := c.s₀)
    (s := outputState c.key c.message) (by rw [pre.sp]; exact h.start.slots.stack)
    (by rw [pre.sp,pre.dst]; exact h.output) (by rw [pre.sp]; exact pre.saved)
    (by rw [pre.sp]; exact pre.result) (by rw [pre.sp]; exact h.engine.normal)
    (by rw [pre.sp]; exact h.engine.low)
  exact establish (block23 E im.good im.det c.s₀ base v.g v.sp v.fl v.V
    (x 0) (x 1) (x 2) (x 3) r[22] r[21] (x 4) (x 5) r[24] r[23] r[26] r[25]
    (x 6) (x 7) r[28] r[27] r[29] r[30] r[20] r[19] im.code access)
    (restore base h.message.length pre)

theorem contract (im : Image E base) (h : Requirements E base c) :
    Contract E (pcAt base 0) (pcAt base 207) (atSnap c.s₀ c.init) (holds c.s₀ (Post c)) := by
  refine Contract.seq (throughInner im h.engine h.start h.message h.space
    h.first h.body h.innerLast h.pad h.tail) ?_
  refine Contract.seq (serialize im h.engine h.start.slots h.digest) ?_
  refine Contract.seq (outerMask im h.start h.apart) ?_
  refine Contract.seq (outerCall im h.engine h.start h.outerFirst h.pad) ?_
  refine Contract.seq (OuterCopy.contract im h.space h.copy) ?_
  exact Contract.seq (finalCall im h.engine h.space
    (internalBlock 136 (by decide) h.tail h.start.slots.bound) h.outerLast) (finish im h)

theorem returns {w : BitVec 32} (im : Image E base) (h : Requirements E base c)
    (ret : E.code (pcAt base 207) (Gen.CtHmacSha256.words 207))
    (resume : E.code c.init.g[30] w) (low : c.init.g[30].toNat < 2 ^ 55) :
    Contract E (pcAt base 0) c.init.g[30] (atSnap c.s₀ c.init) (holds c.s₀ (Post c)) := by
  rw [show Gen.CtHmacSha256.words 207 = Branch.RET.encode ⟨30#5⟩ by decide +kernel] at ret
  refine Contract.seq (contract im h) (returnThroughLR im.good im.det ret resume low ?_ ?_)
  · exact fun _ post => post.regs 30 (by decide)
  · exact fun _ post => ⟨post.data,post.sp,post.regs,post.frame⟩

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac
end
