/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.Message

/-! HMAC through its message blocks. The public length selects zero,
one or two iterations of the generated loop. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac.Full
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open Gen.CtHmacSha256Blocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {E : Env} {s₀ : State} {base ptr : BitVec 64} {keys : View}
  {init : StateSnap} {m : ByteArray} {key : Bytes 32}

theorem compare {t : StateSnap} (msg : Message s₀ init m) (h : Inner s₀ init key t) :
    Inner s₀ init key (block3_out base t.g t.sp t.fl t.V) ∧
      condHolds 3#4 (b3_fl_47 base t.g t.sp t.fl t.V) = decide (m.size < 64) := by
  constructor
  · unfold block3_out
    have same : b3_g_47 base t.g t.sp t.fl t.V = t.g := unchanged base t.g t.sp t.fl t.V
    rw [same]
    exact ⟨⟨h.sp,h.fp,h.dst,h.saved,h.frame⟩,h.keyPtr,h.len,h.msg,h.state⟩
  · rw [guard,h.len,msg.count]

theorem advance (im : Image E base) (eng : Engine E s₀ base init ptr keys)
    (msg : Message s₀ init m) (site : CallAt E base 52)
    (n : Nat) (hn : n < m.size / 64) :
    Contract E (pcAt base 50) (pcAt base (if n+1 < m.size / 64 then 50 else 57))
      (holds s₀ (Running s₀ init key m n)) (holds s₀ (Running s₀ init key m (n+1))) := by
  apply fromHolds
  intro t h
  let v := block5_out base t.g t.sp t.fl t.V
  have pre : Running s₀ init key m n v := callSetup base h
  obtain ⟨dst,src⟩ := args base t.g t.sp t.fl t.V
  have toBlock : v.g[1] = v.g[23] :=
    src.trans (beforeCall base t.g t.sp t.fl t.V 23 (by decide)).symm
  have rd : Readable s₀ init v.g[1] := by rw [toBlock]; exact messageBlock msg pre hn
  have input : Buffer v.V v.g[1] (full m n hn) := by
    rw [toBlock]
    exact pre.stream.block (pre.stream.more.mpr hn)
  have dest : v.g[0] = stack init + 8#64 := dst.trans (by rw [h.sp])
  have state : Buffer v.V v.g[0] (Sha.nativeState (consume m (seed key) n pre.stream.bound)) := by
    rw [dest]
    exact pre.stream.chaining
  refine Contract.seq (block5 E im.good im.det s₀ base t.g t.sp t.fl t.V im.code {})
    (Contract.seq (compress im eng 52 (by decide) site pre.toStable dest rd input state) ?_)
  apply fromHolds
  intro u post
  have afterStep := step base msg pre hn post
  have flag := more base u.g u.sp u.fl u.V
  have again := afterStep.stream.more
  by_cases next : n+1 < m.size / 64
  · rw [ite_eq_left next]
    refine establish (block6_taken E im.good im.det s₀ base u.g u.sp u.fl u.V im.code {}
      (im.target 50 (by decide) (by decide +kernel)) ?_) afterStep
    exact flag.trans (decide_eq_true (again.mpr next))
  · rw [ite_eq_right next]
    refine establish (block6_fall E im.good im.det s₀ base u.g u.sp u.fl u.V im.code {}
      (im.target 50 (by decide) (by decide +kernel)) ?_) afterStep
    exact flag.trans (decide_eq_false (fun x => next (again.mp x)))

theorem loop (im : Image E base) (eng : Engine E s₀ base init ptr keys)
    (msg : Message s₀ init m) (site : CallAt E base 52) (long : 64 ≤ m.size) :
    Contract E (pcAt base 50) (pcAt base 57)
      (holds s₀ (Running s₀ init key m 0)) (holds s₀ (Running s₀ init key m (m.size / 64))) := by
  let last := m.size / 64 - 1
  have start : last - last = 0 := Nat.sub_self _
  have finish : last+1 = m.size / 64 := by unfold last; omega
  have body := Gen.CtHmacSha256Region.loop1_dowhile E base last
    (fun k => holds s₀ (Running s₀ init key m (last-k)))
    (holds s₀ (Running s₀ init key m (m.size / 64)))
  rw [start] at body
  apply body
  · intro k hk
    have edge := advance (key := key) im eng msg site (last-(k+1)) (by omega)
    rw [ite_eq_left (by omega), show last-(k+1)+1 = last-k by omega] at edge
    exact edge
  · have edge := advance (key := key) im eng msg site last (by omega)
    rw [ite_eq_right (by omega),finish] at edge
    exact edge

theorem message (im : Image E base) (eng : Engine E s₀ base init ptr keys)
    (msg : Message s₀ init m) (site : CallAt E base 52) :
    Contract E (pcAt base 46) (pcAt base 61)
      (holds s₀ (Inner s₀ init key)) (holds s₀ (Done s₀ init key m)) := by
  apply fromHolds
  intro t h
  obtain ⟨post,flag⟩ := compare (base := base) msg h
  let v := block3_out base t.g t.sp t.fl t.V
  by_cases short : m.size < 64
  · refine Contract.seq (block3_taken E im.good im.det s₀ base t.g t.sp t.fl t.V im.code {}
      (im.target 59 (by decide) (by decide +kernel)) (flag.trans (decide_eq_true short))) ?_
    exact establish (block8 E im.good im.det s₀ base v.g v.sp v.fl v.V im.code {})
      (skipBlock base msg post short)
  · refine Contract.seq (block3_fall E im.good im.det s₀ base t.g t.sp t.fl t.V im.code {}
      (im.target 59 (by decide) (by decide +kernel)) (flag.trans (decide_eq_false short))) ?_
    refine Contract.seq (establish (block4 E im.good im.det s₀ base v.g v.sp v.fl v.V im.code {})
      (beginRun base msg post)) (Contract.seq (loop (key := key) im eng msg site (by omega)) ?_)
    apply fromHolds
    intro u doneLoop
    refine establish (block7 E im.good im.det s₀ base u.g u.sp u.fl u.V im.code {} ?_)
      (finish base msg doneLoop rfl)
    unfold pcAt
    rw [jump_taken_eq _ _ _ 61 _ (by decide +kernel)]
    exact im.low 61 (by decide)

theorem throughMessage (im : Image E base) (eng : Engine E s₀ base init ptr keys)
    (h : Start E s₀ init key) (msg : Message s₀ init m)
    (first : CallAt E base 45) (site : CallAt E base 52)
    (normal : Compression.Normal s₀ (stack init + 72#64) 64) :
    Contract E (pcAt base 0) (pcAt base 61)
      (atSnap s₀ init) (holds s₀ (Done s₀ init key m)) :=
  Contract.seq (firstCall im eng h first normal) (message im eng msg site)

end CertiFFI.Programs.Signer.Function.CTKernel.SHA.Hmac.Full
end
