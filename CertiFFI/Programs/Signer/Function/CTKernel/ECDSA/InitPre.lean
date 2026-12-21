/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Prefix

public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.NextPost
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.InitContract

/-! The nonce initialization site and its static access requirements. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Card KernelLayout Walk.OpStep Walk.WordResult
open Gen.CtEcdsaSignInnerBlocks
open OSWitness.Machine IsaWitness.Std IsaWitness.Std.Cycle Walk.Region
open IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace Key

def setup (base : BitVec 64) (t : StateSnap) := block3_out base t.g t.sp t.fl t.V

def initCall (base : BitVec 64) (c : Call) (tab : Table) (t : StateSnap) : SHA.Init.Call :=
  ⟨c.s₀,linked (pcAt base 26) (setup base t),c.a.msg,c.a.sk,c.a.nd,tab.ptr,tab.keys⟩

structure InitSite (E : Env) (base : BitVec 64) (c : Call) (tab : Table) : Prop where
  image : SHA.Init.Image E tab.shaBase
  ret : E.code (Gen.CtRfc6979InitBlocks.pcAt tab.shaBase 86) (Gen.CtRfc6979Init.words 86)
  link : ∃ imm, Link E (pcAt base 26) (Gen.CtRfc6979InitBlocks.pcAt tab.shaBase 0) imm
  table : ∀ j, j < 256 → c.outside (tab.ptr + BitVec.ofNat 64 j)
  site : SHA.Hmac.Site E c.s₀ tab.shaBase (c.ref 240#64) tab.ptr tab.keys
  update : SHA.Hmac.Access E c.s₀ (c.ref 240#64) (c.drbg + 32#64) (c.drbg + 32#64)
    (c.sp - 240#64 + 47#64) (if c.a.nd.isSome then 129 else 97)
  generate : SHA.Hmac.Access E c.s₀ (c.ref 240#64) c.drbg (c.drbg + 32#64) c.drbg 32
  first : SHA.Init.CallAt E tab.shaBase 57
  second : SHA.Init.CallAt E tab.shaBase 63
  third : SHA.Init.CallAt E tab.shaBase 75
  last : SHA.Init.CallAt E tab.shaBase 80
  slots : SHA.Init.Front.Slots E c.s₀ (c.sp - 240#64)
  key : SHA.Copy.Access E c.s₀ c.init.g[1] (c.sp - 240#64 + 47#64 + 33#64) 32
  data : c.a.nd.isSome → SHA.Copy.Access E c.s₀ c.init.g[3] (c.sp - 240#64 + 47#64 + 97#64) 32
  write : ∀ i, i < 64 → WriteOK E c.s₀ (c.drbg + BitVec.ofNat 64 i) 1
  flag : WriteOK E c.s₀ (c.drbg + 64#64) 4
  align : Mem.Store.isAligned (c.drbg + 64#64) 4 = true
  copy : SHA.Copy.Access E c.s₀ c.drbg (c.sp - 240#64 + 47#64) 32
  tag : WriteOK E c.s₀ (c.sp - 240#64 + 79#64) 1

structure Located (c : Call) (n : SHA.Init.Call) : Prop where
  stack : n.sp = c.sp - 240#64
  dst : n.dst = c.drbg
  key : n.init.g[1] = c.init.g[1]
  msg : n.init.g[2] = c.init.g[2]
  data : n.init.g[3] = c.init.g[3]
  flag : low n.init.g[4] = low c.init.g[4]

variable {E : Env} {base : BitVec 64} {c : Call} {tab : Table} {t u : StateSnap}

theorem locate (base : BitVec 64) (tab : Table) (h : Accepted c t) :
    Located c (initCall base c tab t) := by
  obtain ⟨dst,key,msg,data,flag⟩ := initArgs base t.g t.sp t.fl t.V (by rw [h.sp]; exact h.fp)
  refine ⟨congrArg (· - 240#64) h.sp,?_,?_,?_,?_,?_⟩
  all_goals simp only [initCall,SHA.Init.Call.dst,linked,Vector.getElem_setIfInBounds]
  · exact dst.trans (congrArg (· + 140#64) h.sp)
  · exact key.trans h.key
  · exact msg.trans h.msg
  · exact data.trans h.data
  · exact flag.trans h.flag

theorem Located.far {n : SHA.Init.Call} (l : Located c n) {q : BitVec 64}
    (b : beyond c.sp q) : n.beyond q := by
  unfold SHA.Init.Call.beyond
  rw [l.stack]
  unfold beyond at b
  simp only [BitVec.toNat_sub,BitVec.toNat_ofNat] at b ⊢
  omega

theorem startAt {n : SHA.Init.Call} (a : Start E c) (s : InitSite E base c tab) (h : Accepted c t)
    (l : Located c n) (init : n.s₀ = c.s₀) (mem : n.init.V = t.V)
    (msg : n.msg = c.a.msg) (key : n.key = c.a.sk) (data : n.data = c.a.nd) :
    SHA.Init.Start E n := by
  constructor
  · rw [l.stack,init]; exact s.slots
  · rw [l.msg,← h.msg,mem,msg]; exact h.toStable.msgBytes a
  · rw [l.key,← h.key,mem,key]; exact h.toStable.keyBytes a
  · simp only [l.data,mem,data]
    intro d hd j
    have someD : c.a.nd.isSome := by change c.a.nd = some d at hd; rw [hd]; rfl
    rw [h.frame _ (a.dataSep someD _ j.isLt)]
    exact a.data d hd j
  · rw [l.flag,data]; exact a.flag
  · simp only [l.msg]; exact fun i hi => l.far (outsideBeyond (a.msgSep i hi))
  · simp only [l.key]; exact fun i hi => l.far (outsideBeyond (a.keySep i hi))
  · simp only [l.data,data]; exact fun d i hi => l.far (outsideBeyond (a.dataSep d i hi))
  · simp only [l.dst]
    intro j hj
    unfold Call.drbg
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact l.far (localBeyond (by omega))

theorem requirements (a : Start E c) (s : InitSite E base c tab) (h : Accepted c t)
    (sc : SHA.Init.ScalarCalls E tab.shaBase (initCall base c tab t)) :
    SHA.Init.Requirements E tab.shaBase (initCall base c tab t) := by
  let n := initCall base c tab t
  have l : Located c n := locate base tab h
  have sp : n.ref.sp = (c.ref 240#64).sp := l.stack
  have site := s.site.transfer sp (fun j hj => h.frame _ (s.table j hj))
  have buf : n.buf = c.sp - 240#64 + 47#64 := congrArg (· + 47#64) l.stack
  have mem : n.init.V = t.V := rfl
  have msg : n.msg = c.a.msg := rfl
  have key : n.key = c.a.sk := rfl
  have data : n.data = c.a.nd := rfl
  change SHA.Init.Requirements E tab.shaBase n
  refine ⟨startAt a s h l rfl mem msg key data,sc,?_,?_,?_,?_,?_,
    ⟨site,?_,?_,?_,s.first,s.second,s.third,s.last⟩⟩
  · rw [l.key,buf]; exact s.key
  · rw [l.data,buf]; exact s.data
  · constructor <;> simp only [l.dst]
    · exact s.write
    · exact s.flag
    · exact s.align
  · rw [l.dst,buf]; exact s.copy
  · rw [l.stack]; exact s.tag
  · simp only [l.dst]
    exact fun j hj => ⟨l.far (outsideBeyond (s.table j hj)),outsideAway (s.table j hj)
      (i := 140) (n := 68) (by decide)⟩
  · rw [l.dst,buf]; exact s.update.transfer sp
  · rw [l.dst]; exact s.generate.transfer sp

end Key
end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner
end
