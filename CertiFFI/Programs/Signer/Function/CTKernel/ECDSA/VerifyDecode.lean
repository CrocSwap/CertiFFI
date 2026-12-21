/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.VerifyFrame

/-! Decode the key, signature and message and accumulate validity before the first point operation. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open CertiFFI.Card.Rules.Release.Export
open Gen.CtEcdsaVerifyKeyBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Forms.Impl.Forms
open SHA.Next (moveX)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open CertiFFI.Math.Limbs4 Scalar.Math Walk.CalleeFrame

structure Input where
  key : Octets
  r : Octets
  s : Octets
  msg : Octets

def Input.valid (d : Input) :=
  (((1#64 - (if (scFromBytes d.key).1.val = 0 then 1#64 else 0#64)) &&& (1#64 - (scFromBytes d.key).2)) &&& ((1#64 - (scFromBytes d.r).2) &&& (1#64 - (if (scFromBytes d.r).1.val = 0 then 1#64 else 0#64)))) &&&
    (((1#64 - (scFromBytes d.s).2) &&& (1#64 - (if (scFromBytes d.s).1.val = 0 then 1#64 else 0#64))) &&& (1#64 - (if (scFromBytes d.s).1.val > scH then 1#64 else 0#64)))

def inputs (c : Call) (b : Bytes 64) : Input :=
  ⟨part c.a.sk 0 (by decide),part b 0 (by decide),part b 32 (by decide),part c.a.msg 0 (by decide)⟩

structure Sources (s : State) (v : StateSnap) (d : Input) : Prop where
  key : ScalarBuffer s v.V v.g[0] d.key
  r : ScalarBuffer s v.V v.g[2] d.r
  snd : ScalarBuffer s v.V (v.g[2] + 32#64) d.s
  msg : ScalarBuffer s v.V v.g[1] d.msg
  keySep : ∀ j, j < 32 → beyond v.sp (v.g[0] + BitVec.ofNat 64 j)
  sigSep : ∀ j, j < 64 → beyond v.sp (v.g[2] + BitVec.ofNat 64 j)
  msgSep : ∀ j, j < 32 → beyond v.sp (v.g[1] + BitVec.ofNat 64 j)

structure Decoder (E : Env) (base sc : BitVec 64) (s : State) (v : StateSnap) (d : Input) : Prop where
  im : Code E base
  sites : Imports E base sc
  tests : Tests E base sc
  acc : VerifyAccess E s v
  src : Sources s v d

structure At10 (s : State) (v : StateSnap) (d : Input) (t : StateSnap) : Prop where
  live : Live s v t
  x19 : t.g[19] = v.g[1]
  x20 : t.g[20] = v.g[2]
  dst : t.g[0] = t.sp + 400#64
  src : t.g[1] = v.g[0]

structure At14 (s : State) (v : StateSnap) (d : Input) (t : StateSnap) : Prop where
  live : Live s v t
  x21 : t.g[21] = 1#64
  x22 : t.g[22] = (1#64 - (scFromBytes d.key).2)
  x19 : t.g[19] = v.g[1]
  x20 : t.g[20] = v.g[2]
  key : Reads s t.V (t.sp + 400#64) (scFromBytes d.key).1
  dst : t.g[0] = t.sp + 400#64

structure At19 (s : State) (v : StateSnap) (d : Input) (t : StateSnap) : Prop where
  live : Live s v t
  x21 : t.g[21] = 1#64
  x22 : t.g[22] = (1#64 - (if (scFromBytes d.key).1.val = 0 then 1#64 else 0#64)) &&& (1#64 - (scFromBytes d.key).2)
  x19 : t.g[19] = v.g[1]
  x20 : t.g[20] = v.g[2]
  key : Reads s t.V (t.sp + 400#64) (scFromBytes d.key).1
  dst : t.g[0] = t.sp + 336#64
  src : t.g[1] = v.g[2]

structure At22 (s : State) (v : StateSnap) (d : Input) (t : StateSnap) : Prop where
  live : Live s v t
  x21 : t.g[21] = 1#64
  x22 : t.g[22] = (1#64 - (if (scFromBytes d.key).1.val = 0 then 1#64 else 0#64)) &&& (1#64 - (scFromBytes d.key).2)
  x23 : t.g[23] = (1#64 - (scFromBytes d.r).2)
  x19 : t.g[19] = v.g[1]
  x20 : t.g[20] = v.g[2]
  key : Reads s t.V (t.sp + 400#64) (scFromBytes d.key).1
  r : Reads s t.V (t.sp + 336#64) (scFromBytes d.r).1
  dst : t.g[0] = t.sp + 336#64

structure At28 (s : State) (v : StateSnap) (d : Input) (t : StateSnap) : Prop where
  live : Live s v t
  x21 : t.g[21] = 1#64
  x22 : t.g[22] = ((1#64 - (if (scFromBytes d.key).1.val = 0 then 1#64 else 0#64)) &&& (1#64 - (scFromBytes d.key).2)) &&& ((1#64 - (scFromBytes d.r).2) &&& (1#64 - (if (scFromBytes d.r).1.val = 0 then 1#64 else 0#64)))
  x19 : t.g[19] = v.g[1]
  x20 : t.g[20] = v.g[2]
  key : Reads s t.V (t.sp + 400#64) (scFromBytes d.key).1
  r : Reads s t.V (t.sp + 336#64) (scFromBytes d.r).1
  dst : t.g[0] = t.sp + 304#64
  src : t.g[1] = v.g[2] + 32#64

structure At31 (s : State) (v : StateSnap) (d : Input) (t : StateSnap) : Prop where
  live : Live s v t
  x21 : t.g[21] = 1#64
  x22 : t.g[22] = ((1#64 - (if (scFromBytes d.key).1.val = 0 then 1#64 else 0#64)) &&& (1#64 - (scFromBytes d.key).2)) &&& ((1#64 - (scFromBytes d.r).2) &&& (1#64 - (if (scFromBytes d.r).1.val = 0 then 1#64 else 0#64)))
  x20 : t.g[20] = (1#64 - (scFromBytes d.s).2)
  x19 : t.g[19] = v.g[1]
  key : Reads s t.V (t.sp + 400#64) (scFromBytes d.key).1
  r : Reads s t.V (t.sp + 336#64) (scFromBytes d.r).1
  snd : Reads s t.V (t.sp + 304#64) (scFromBytes d.s).1
  dst : t.g[0] = t.sp + 304#64

structure At35 (s : State) (v : StateSnap) (d : Input) (t : StateSnap) : Prop where
  live : Live s v t
  x21 : t.g[21] = 1#64
  x22 : t.g[22] = ((1#64 - (if (scFromBytes d.key).1.val = 0 then 1#64 else 0#64)) &&& (1#64 - (scFromBytes d.key).2)) &&& ((1#64 - (scFromBytes d.r).2) &&& (1#64 - (if (scFromBytes d.r).1.val = 0 then 1#64 else 0#64)))
  x20 : t.g[20] = (1#64 - (scFromBytes d.s).2) &&& (1#64 - (if (scFromBytes d.s).1.val = 0 then 1#64 else 0#64))
  x19 : t.g[19] = v.g[1]
  key : Reads s t.V (t.sp + 400#64) (scFromBytes d.key).1
  r : Reads s t.V (t.sp + 336#64) (scFromBytes d.r).1
  snd : Reads s t.V (t.sp + 304#64) (scFromBytes d.s).1
  dst : t.g[0] = t.sp + 304#64

structure At41 (s : State) (v : StateSnap) (d : Input) (t : StateSnap) : Prop where
  live : Live s v t
  x21 : t.g[21] = 1#64
  x20 : t.g[20] = d.valid
  x19 : t.g[19] = v.g[1]
  key : Reads s t.V (t.sp + 400#64) (scFromBytes d.key).1
  r : Reads s t.V (t.sp + 336#64) (scFromBytes d.r).1
  snd : Reads s t.V (t.sp + 304#64) (scFromBytes d.s).1
  dst : t.g[0] = t.sp + 368#64
  src : t.g[1] = v.g[1]

structure Decoded (s : State) (v : StateSnap) (d : Input) (t : StateSnap) : Prop where
  live : Live s v t
  x21 : t.g[21] = 1#64
  x20 : t.g[20] = d.valid
  key : Reads s t.V (t.sp + 400#64) (scFromBytes d.key).1
  r : Reads s t.V (t.sp + 336#64) (scFromBytes d.r).1
  snd : Reads s t.V (t.sp + 304#64) (scFromBytes d.s).1
  msg : Reads s t.V (t.sp + 368#64) (scFromBytes d.msg).1

variable {E : Env} {s : State} {v t u : StateSnap} {base sc : BitVec 64} {d : Input}

theorem sources {c : Call} {b : Bytes 64} (h : VerifyArgs c b v) (a : VerifyAccess E c.s₀ v) :
    Sources c.s₀ v (inputs c b) := by
  refine ⟨?_,?_,source a.sig h.sigBytes 32 (by decide),?_,h.keySep,h.sigSep,h.msgSep⟩
  · simpa [inputs] using source a.key h.skBytes 0 (by decide)
  · simpa [inputs] using source a.sig h.sigBytes 0 (by decide)
  · simpa [inputs] using source a.msg h.msgBytes 0 (by decide)

theorem Live.sourceAt {p : BitVec 64} {bs : Octets} (h : Live s v t)
    (src : ScalarBuffer s v.V p bs) (sep : ∀ j, j < 32 → beyond v.sp (p + BitVec.ofNat 64 j)) :
    ScalarBuffer s t.V p bs :=
  ⟨fun j hj => (h.frame _ (sep j hj)).trans (src.bytes j hj),src.normal,src.low⟩

theorem Live.same (h : Live s v t) (r : Restored t u) (mem : u.V = t.V) : Live s v u := by
  apply h.step r.sp (fun i lo hi => r.regs i (by omega) (by omega))
  · intro j _; rw [mem]
  · intro q _; rw [mem]

theorem at10 (m : Decoder E base sc s v d) (h : At10 s v d t) :
    Contract E (pcAt base 10) (pcAt base 14) (atSnap s t) (holds s (At14 s v d)) := by
  have buf : ScalarBuffer s t.V t.g[1] d.key := by
    rw [h.src]
    apply h.live.sourceAt m.src.key
    exact m.src.keySep
  have stack := h.live.stack m.acc
  obtain ⟨u,run,r⟩ := importAt m.im m.sites 10 (by decide) stack 50 (by decide) h.dst d.key buf
  have mem : u.V = put t.V (t.sp + 400#64) (scFromBytes d.key).1 := r.mem
  have live := h.live.write r.toRestored 400 (by decide) _ mem
  refine Contract.seq run ?_
  have step := block1 E m.im.good m.im.det s base u.g u.sp u.fl u.V m.im.code ⟨trivial⟩
  refine establish (t := block1_out base u.g u.sp u.fl u.V) step ?_
  have st : (block1_out base u.g u.sp u.fl u.V).sp = u.sp := by simp only [block1_out]
  have view : (block1_out base u.g u.sp u.fl u.V).V = u.V := by simp only [block1_out]
  obtain ⟨dst,x21,x22⟩ := args1 base u.g u.sp u.fl u.V live.fp
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact live.step st (fun j lo hi => keep1 base u.g u.sp u.fl u.V j (by omega) (by omega) (by omega)) (fun _ _ => by rw [view]) (fun _ _ => by rw [view])
  · exact x21
  · rw [r.value] at x22; exact x22
  · exact (keep1 base u.g u.sp u.fl u.V 19 (by decide) (by decide) (by decide)).trans (show u.g[19] = _ from ((r.regs 19 (by decide) (by decide)).trans h.x19))
  · exact (keep1 base u.g u.sp u.fl u.V 20 (by decide) (by decide) (by decide)).trans (show u.g[20] = _ from ((r.regs 20 (by decide) (by decide)).trans h.x20))
  · rw [st,view,r.sp,mem]
    exact putHere stack 400 (by decide) _ _
  · rw [st]; exact dst

theorem at14 (m : Decoder E base sc s v d) (h : At14 s v d t) :
    Contract E (pcAt base 14) (pcAt base 19) (atSnap s t) (holds s (At19 s v d)) := by
  have rd : Reads s t.V t.g[0] (scFromBytes d.key).1 := by rw [h.dst]; exact h.key
  refine Contract.seq (zeroCall m.im m.tests 14 (by decide) rd) (fromHolds ?_)
  intro u r
  have live := h.live.same r.toRestored r.mem
  have step := block2 E m.im.good m.im.det s base u.g u.sp u.fl u.V m.im.code ⟨trivial⟩
  refine establish (t := block2_out base u.g u.sp u.fl u.V) step ?_
  have st : (block2_out base u.g u.sp u.fl u.V).sp = u.sp := by simp only [block2_out]
  have view : (block2_out base u.g u.sp u.fl u.V).V = u.V := by simp only [block2_out]
  obtain ⟨dst,src,x22⟩ := args2 base u.g u.sp u.fl u.V live.fp
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact live.step st (fun j lo hi => keep2 base u.g u.sp u.fl u.V j (by omega) (by omega)) (fun _ _ => by rw [view]) (fun _ _ => by rw [view])
  · exact (keep2 base u.g u.sp u.fl u.V 21 (by decide) (by decide)).trans (show u.g[21] = _ from ((r.regs 21 (by decide) (by decide)).trans h.x21))
  · rw [(show u.g[21] = _ from ((r.regs 21 (by decide) (by decide)).trans h.x21)),(show u.g[22] = _ from ((r.regs 22 (by decide) (by decide)).trans h.x22)),r.value] at x22; exact x22
  · exact (keep2 base u.g u.sp u.fl u.V 19 (by decide) (by decide)).trans (show u.g[19] = _ from ((r.regs 19 (by decide) (by decide)).trans h.x19))
  · exact (keep2 base u.g u.sp u.fl u.V 20 (by decide) (by decide)).trans (show u.g[20] = _ from ((r.regs 20 (by decide) (by decide)).trans h.x20))
  · rw [st,view,r.sp,r.mem]; exact h.key
  · rw [st]; exact dst
  · rw [(show u.g[20] = _ from ((r.regs 20 (by decide) (by decide)).trans h.x20))] at src; exact src

theorem at19 (m : Decoder E base sc s v d) (h : At19 s v d t) :
    Contract E (pcAt base 19) (pcAt base 22) (atSnap s t) (holds s (At22 s v d)) := by
  have buf : ScalarBuffer s t.V t.g[1] d.r := by
    rw [h.src]
    apply h.live.sourceAt m.src.r
    exact fun j hj => m.src.sigSep j (by omega)
  have stack := h.live.stack m.acc
  obtain ⟨u,run,r⟩ := importAt m.im m.sites 19 (by decide) stack 42 (by decide) h.dst d.r buf
  have mem : u.V = put t.V (t.sp + 336#64) (scFromBytes d.r).1 := r.mem
  have live := h.live.write r.toRestored 336 (by decide) _ mem
  refine Contract.seq run ?_
  have step := block3 E m.im.good m.im.det s base u.g u.sp u.fl u.V m.im.code ⟨trivial⟩
  refine establish (t := block3_out base u.g u.sp u.fl u.V) step ?_
  have st : (block3_out base u.g u.sp u.fl u.V).sp = u.sp := by simp only [block3_out]
  have view : (block3_out base u.g u.sp u.fl u.V).V = u.V := by simp only [block3_out]
  obtain ⟨dst,x23⟩ := args3 base u.g u.sp u.fl u.V live.fp
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact live.step st (fun j lo hi => keep3 base u.g u.sp u.fl u.V j (by omega) (by omega)) (fun _ _ => by rw [view]) (fun _ _ => by rw [view])
  · exact (keep3 base u.g u.sp u.fl u.V 21 (by decide) (by decide)).trans (show u.g[21] = _ from ((r.regs 21 (by decide) (by decide)).trans h.x21))
  · exact (keep3 base u.g u.sp u.fl u.V 22 (by decide) (by decide)).trans (show u.g[22] = _ from ((r.regs 22 (by decide) (by decide)).trans h.x22))
  · rw [(show u.g[21] = _ from ((r.regs 21 (by decide) (by decide)).trans h.x21)),r.value] at x23; exact x23
  · exact (keep3 base u.g u.sp u.fl u.V 19 (by decide) (by decide)).trans (show u.g[19] = _ from ((r.regs 19 (by decide) (by decide)).trans h.x19))
  · exact (keep3 base u.g u.sp u.fl u.V 20 (by decide) (by decide)).trans (show u.g[20] = _ from ((r.regs 20 (by decide) (by decide)).trans h.x20))
  · rw [st,view,r.sp,mem]
    exact h.key.move (putOther _ _ _ 336 400 32 (by decide) (by decide) (by decide))
  · rw [st,view,r.sp,mem]
    exact putHere stack 336 (by decide) _ _
  · rw [st]; exact dst

theorem at22 (m : Decoder E base sc s v d) (h : At22 s v d t) :
    Contract E (pcAt base 22) (pcAt base 28) (atSnap s t) (holds s (At28 s v d)) := by
  have rd : Reads s t.V t.g[0] (scFromBytes d.r).1 := by rw [h.dst]; exact h.r
  refine Contract.seq (zeroCall m.im m.tests 22 (by decide) rd) (fromHolds ?_)
  intro u r
  have live := h.live.same r.toRestored r.mem
  have step := block4 E m.im.good m.im.det s base u.g u.sp u.fl u.V m.im.code ⟨trivial⟩
  refine establish (t := block4_out base u.g u.sp u.fl u.V) step ?_
  have st : (block4_out base u.g u.sp u.fl u.V).sp = u.sp := by simp only [block4_out]
  have view : (block4_out base u.g u.sp u.fl u.V).V = u.V := by simp only [block4_out]
  obtain ⟨dst,src,x22⟩ := args4 base u.g u.sp u.fl u.V live.fp
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact live.step st (fun j lo hi => keep4 base u.g u.sp u.fl u.V j (by omega) (by omega)) (fun _ _ => by rw [view]) (fun _ _ => by rw [view])
  · exact (keep4 base u.g u.sp u.fl u.V 21 (by decide) (by decide)).trans (show u.g[21] = _ from ((r.regs 21 (by decide) (by decide)).trans h.x21))
  · rw [(show u.g[21] = _ from ((r.regs 21 (by decide) (by decide)).trans h.x21)),(show u.g[22] = _ from ((r.regs 22 (by decide) (by decide)).trans h.x22)),(show u.g[23] = _ from ((r.regs 23 (by decide) (by decide)).trans h.x23)),r.value] at x22; exact x22
  · exact (keep4 base u.g u.sp u.fl u.V 19 (by decide) (by decide)).trans (show u.g[19] = _ from ((r.regs 19 (by decide) (by decide)).trans h.x19))
  · exact (keep4 base u.g u.sp u.fl u.V 20 (by decide) (by decide)).trans (show u.g[20] = _ from ((r.regs 20 (by decide) (by decide)).trans h.x20))
  · rw [st,view,r.sp,r.mem]; exact h.key
  · rw [st,view,r.sp,r.mem]; exact h.r
  · rw [st]; exact dst
  · rw [(show u.g[20] = _ from ((r.regs 20 (by decide) (by decide)).trans h.x20))] at src; exact src

theorem at28 (m : Decoder E base sc s v d) (h : At28 s v d t) :
    Contract E (pcAt base 28) (pcAt base 31) (atSnap s t) (holds s (At31 s v d)) := by
  have buf : ScalarBuffer s t.V t.g[1] d.s := by
    rw [h.src]
    apply h.live.sourceAt m.src.snd
    intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact m.src.sigSep _ (by omega)
  have stack := h.live.stack m.acc
  obtain ⟨u,run,r⟩ := importAt m.im m.sites 28 (by decide) stack 38 (by decide) h.dst d.s buf
  have mem : u.V = put t.V (t.sp + 304#64) (scFromBytes d.s).1 := r.mem
  have live := h.live.write r.toRestored 304 (by decide) _ mem
  refine Contract.seq run ?_
  have step := block5 E m.im.good m.im.det s base u.g u.sp u.fl u.V m.im.code ⟨trivial⟩
  refine establish (t := block5_out base u.g u.sp u.fl u.V) step ?_
  have st : (block5_out base u.g u.sp u.fl u.V).sp = u.sp := by simp only [block5_out]
  have view : (block5_out base u.g u.sp u.fl u.V).V = u.V := by simp only [block5_out]
  obtain ⟨dst,x20⟩ := args5 base u.g u.sp u.fl u.V live.fp
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact live.step st (fun j lo hi => keep5 base u.g u.sp u.fl u.V j (by omega) (by omega)) (fun _ _ => by rw [view]) (fun _ _ => by rw [view])
  · exact (keep5 base u.g u.sp u.fl u.V 21 (by decide) (by decide)).trans (show u.g[21] = _ from ((r.regs 21 (by decide) (by decide)).trans h.x21))
  · exact (keep5 base u.g u.sp u.fl u.V 22 (by decide) (by decide)).trans (show u.g[22] = _ from ((r.regs 22 (by decide) (by decide)).trans h.x22))
  · rw [(show u.g[21] = _ from ((r.regs 21 (by decide) (by decide)).trans h.x21)),r.value] at x20; exact x20
  · exact (keep5 base u.g u.sp u.fl u.V 19 (by decide) (by decide)).trans (show u.g[19] = _ from ((r.regs 19 (by decide) (by decide)).trans h.x19))
  · rw [st,view,r.sp,mem]
    exact h.key.move (putOther _ _ _ 304 400 32 (by decide) (by decide) (by decide))
  · rw [st,view,r.sp,mem]
    exact h.r.move (putOther _ _ _ 304 336 32 (by decide) (by decide) (by decide))
  · rw [st,view,r.sp,mem]
    exact putHere stack 304 (by decide) _ _
  · rw [st]; exact dst

theorem at31 (m : Decoder E base sc s v d) (h : At31 s v d t) :
    Contract E (pcAt base 31) (pcAt base 35) (atSnap s t) (holds s (At35 s v d)) := by
  have rd : Reads s t.V t.g[0] (scFromBytes d.s).1 := by rw [h.dst]; exact h.snd
  refine Contract.seq (zeroCall m.im m.tests 31 (by decide) rd) (fromHolds ?_)
  intro u r
  have live := h.live.same r.toRestored r.mem
  have step := block6 E m.im.good m.im.det s base u.g u.sp u.fl u.V m.im.code ⟨trivial⟩
  refine establish (t := block6_out base u.g u.sp u.fl u.V) step ?_
  have st : (block6_out base u.g u.sp u.fl u.V).sp = u.sp := by simp only [block6_out]
  have view : (block6_out base u.g u.sp u.fl u.V).V = u.V := by simp only [block6_out]
  obtain ⟨dst,x20⟩ := args6 base u.g u.sp u.fl u.V live.fp
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact live.step st (fun j lo hi => keep6 base u.g u.sp u.fl u.V j (by omega) (by omega)) (fun _ _ => by rw [view]) (fun _ _ => by rw [view])
  · exact (keep6 base u.g u.sp u.fl u.V 21 (by decide) (by decide)).trans (show u.g[21] = _ from ((r.regs 21 (by decide) (by decide)).trans h.x21))
  · exact (keep6 base u.g u.sp u.fl u.V 22 (by decide) (by decide)).trans (show u.g[22] = _ from ((r.regs 22 (by decide) (by decide)).trans h.x22))
  · rw [(show u.g[21] = _ from ((r.regs 21 (by decide) (by decide)).trans h.x21)),(show u.g[20] = _ from ((r.regs 20 (by decide) (by decide)).trans h.x20)),r.value] at x20; exact x20
  · exact (keep6 base u.g u.sp u.fl u.V 19 (by decide) (by decide)).trans (show u.g[19] = _ from ((r.regs 19 (by decide) (by decide)).trans h.x19))
  · rw [st,view,r.sp,r.mem]; exact h.key
  · rw [st,view,r.sp,r.mem]; exact h.r
  · rw [st,view,r.sp,r.mem]; exact h.snd
  · rw [st]; exact dst

theorem at35 (m : Decoder E base sc s v d) (h : At35 s v d t) :
    Contract E (pcAt base 35) (pcAt base 41) (atSnap s t) (holds s (At41 s v d)) := by
  have rd : Reads s t.V t.g[0] (scFromBytes d.s).1 := by rw [h.dst]; exact h.snd
  refine Contract.seq (highCall m.im m.tests rd) (fromHolds ?_)
  intro u r
  have live := h.live.same r.toRestored r.mem
  have step := block7 E m.im.good m.im.det s base u.g u.sp u.fl u.V m.im.code ⟨trivial⟩
  refine establish (t := block7_out base u.g u.sp u.fl u.V) step ?_
  have st : (block7_out base u.g u.sp u.fl u.V).sp = u.sp := by simp only [block7_out]
  have view : (block7_out base u.g u.sp u.fl u.V).V = u.V := by simp only [block7_out]
  obtain ⟨dst,src,x20⟩ := args7 base u.g u.sp u.fl u.V live.fp
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact live.step st (fun j lo hi => keep7 base u.g u.sp u.fl u.V j (by omega) (by omega)) (fun _ _ => by rw [view]) (fun _ _ => by rw [view])
  · exact (keep7 base u.g u.sp u.fl u.V 21 (by decide) (by decide)).trans (show u.g[21] = _ from ((r.regs 21 (by decide) (by decide)).trans h.x21))
  · rw [(show u.g[21] = _ from ((r.regs 21 (by decide) (by decide)).trans h.x21)),(show u.g[22] = _ from ((r.regs 22 (by decide) (by decide)).trans h.x22)),(show u.g[20] = _ from ((r.regs 20 (by decide) (by decide)).trans h.x20)),r.value] at x20; exact x20
  · exact (keep7 base u.g u.sp u.fl u.V 19 (by decide) (by decide)).trans (show u.g[19] = _ from ((r.regs 19 (by decide) (by decide)).trans h.x19))
  · rw [st,view,r.sp,r.mem]; exact h.key
  · rw [st,view,r.sp,r.mem]; exact h.r
  · rw [st,view,r.sp,r.mem]; exact h.snd
  · rw [st]; exact dst
  · rw [(show u.g[19] = _ from ((r.regs 19 (by decide) (by decide)).trans h.x19))] at src; exact src

theorem at41 (m : Decoder E base sc s v d) (h : At41 s v d t) :
    Contract E (pcAt base 41) (pcAt base 42) (atSnap s t) (holds s (Decoded s v d)) := by
  have buf : ScalarBuffer s t.V t.g[1] d.msg := by
    rw [h.src]
    apply h.live.sourceAt m.src.msg
    exact m.src.msgSep
  have stack := h.live.stack m.acc
  obtain ⟨u,run,r⟩ := importAt m.im m.sites 41 (by decide) stack 46 (by decide) h.dst d.msg buf
  have mem : u.V = put t.V (t.sp + 368#64) (scFromBytes d.msg).1 := r.mem
  have live := h.live.write r.toRestored 368 (by decide) _ mem
  refine Contract.seq run ?_
  apply establish (Contract.refl E (pcAt base 42) (atSnap s u))
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact live
  · exact (show u.g[21] = _ from ((r.regs 21 (by decide) (by decide)).trans h.x21))
  · exact (show u.g[20] = _ from ((r.regs 20 (by decide) (by decide)).trans h.x20))
  · change Reads s u.V (u.sp + 400#64) _
    rw [r.sp,mem]
    exact h.key.move (putOther _ _ _ 368 400 32 (by decide) (by decide) (by decide))
  · change Reads s u.V (u.sp + 336#64) _
    rw [r.sp,mem]
    exact h.r.move (putOther _ _ _ 368 336 32 (by decide) (by decide) (by decide))
  · change Reads s u.V (u.sp + 304#64) _
    rw [r.sp,mem]
    exact h.snd.move (putOther _ _ _ 368 304 32 (by decide) (by decide) (by decide))
  · change Reads s u.V (u.sp + 368#64) _
    rw [r.sp,mem]
    exact putHere stack 368 (by decide) _ _

theorem decode (m : Decoder E base sc s v d) :
    Contract E (start base) (pcAt base 42) (atSnap s v) (holds s (Decoded s v d)) := by
  obtain ⟨run,live,dst,src,msg,sig⟩ := entry m.im m.acc
  refine Contract.seq run (Contract.seq (at10 m ⟨live,msg,sig,dst,src⟩) (fromHolds ?_))
  intro t14 h14
  refine Contract.seq (at14 m h14) (fromHolds ?_)
  intro t19 h19
  refine Contract.seq (at19 m h19) (fromHolds ?_)
  intro t22 h22
  refine Contract.seq (at22 m h22) (fromHolds ?_)
  intro t28 h28
  refine Contract.seq (at28 m h28) (fromHolds ?_)
  intro t31 h31
  refine Contract.seq (at31 m h31) (fromHolds ?_)
  intro t35 h35
  refine Contract.seq (at35 m h35) (fromHolds ?_)
  exact fun _ h => at41 m h

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.V
end
