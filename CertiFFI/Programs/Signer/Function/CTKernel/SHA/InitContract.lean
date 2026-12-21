/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.InitSecond

/-! RFC6979 initialization through RET, conditional on the two scalar helper contracts. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Init
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtRfc6979InitBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000


structure Requirements (E : Env) (base : BitVec 64) (c : Call) : Prop where
  start : Start E c
  calls : ScalarCalls E base c
  key : Copy.Access E c.s₀ c.init.g[1] (c.buf + 33#64) 32
  data : c.data.isSome → Copy.Access E c.s₀ c.init.g[3] (c.buf + 97#64) 32
  writes : Writes E c
  copy : Copy.Access E c.s₀ c.dst c.buf 32
  tag : WriteOK E c.s₀ (c.sp + 79#64) 1
  engine : Engine E base c

structure Post (c : Call) (t : StateSnap) : Prop where
  state : Buffer t.V c.dst (Drbg.pack (Drbg.start c.seed))
  sp : t.sp = c.init.sp
  regs : ∀ i : Fin 31, 19 ≤ i.val → t.g[i.val] = c.init.g[i.val]
  frame : ∀ q, c.beyond q → 68 ≤ (q - c.dst).toNat → t.V q = c.init.V q

variable {E : Env} {base : BitVec 64} {c : Call} {t : StateSnap}

theorem post (base : BitVec 64) (h : Updated c (c.step initial 0) 1 t) :
    Post c (Front.out base t.g t.sp t.fl t.V c.init.g) := by
  refine ⟨?_,(Front.stack base t.g t.sp t.fl t.V c.init.g).trans ?_,
    Front.restored base t.g t.sp t.fl t.V c.init.g h.regs,h.frame⟩
  · have eq : c.step (c.step initial 0) 1 = Drbg.start c.seed := by
      unfold Call.step initial Call.seed
      exact Hmac.initState_eq c.msg c.key c.data
    rw [← eq,Retry.split_state]
    simp only [Front.out,block17_out]
    exact ⟨h.val,h.mac,h.retry⟩
  · rw [h.sp]
    unfold Call.sp
    bv_omega

theorem contract (im : Image E base) (h : Requirements E base c) :
    Contract E (pcAt base 0) (pcAt base 86) (atSnap c.s₀ c.init) (holds c.s₀ (Post c)) := by
  refine Contract.seq (scalar im h.start h.calls) ?_
  refine Contract.seq (copyKey im h.start h.key) ?_
  refine Contract.seq (optional im h.start h.data) ?_
  refine Contract.seq (fillState im h.start h.writes) ?_
  refine Contract.seq (firstCopy im h.start h.copy) ?_
  refine Contract.seq (tagZero im h.start h.tag) ?_
  refine Contract.seq (rekey0 im h.start h.engine initial) ?_
  refine Contract.seq (secondCopy im h.start h.copy initial) ?_
  refine Contract.seq (tagOne im h.start h.tag (c.step initial 0)) ?_
  refine Contract.seq (rekey1 im h.start h.engine (c.step initial 0)) ?_
  apply fromHolds
  intro v pre
  let r := c.init.g
  exact establish (block17 E im.good im.det c.s₀ base v.g v.sp v.fl v.V r[20] r[19] r[23]
    r[22] r[21] r[29] r[30] im.code (Front.exit base v.g v.sp v.fl v.V r
      (by rw [pre.sp]; exact h.start.slots) (by rw [pre.sp]; exact pre.saved)))
    (post base pre)

theorem returns {w : BitVec 32} (im : Image E base) (h : Requirements E base c)
    (ret : E.code (pcAt base 86) (Gen.CtRfc6979Init.words 86))
    (resume : E.code c.init.g[30] w) (low : c.init.g[30].toNat < 2 ^ 55) :
    Contract E (pcAt base 0) c.init.g[30] (atSnap c.s₀ c.init) (holds c.s₀ (Post c)) := by
  rw [show Gen.CtRfc6979Init.words 86 = Branch.RET.encode ⟨30#5⟩ by decide +kernel] at ret
  refine Contract.seq (contract im h) (returnThroughLR im.good im.det ret resume low ?_ ?_)
  · exact fun _ p => p.regs 30 (by decide)
  · exact fun _ p => ⟨p.state,p.sp,p.regs,p.frame⟩

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Init
end
