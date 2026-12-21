/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptPre
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.RfcInvoke
public import CertiFFI.Programs.Signer.Function.CTKernel.SHA.SiteTransfer

/-! Instantiate RFC6979 next at the inner loop's call site. Static
permissions and code use the initial stack layout. The current snapshot
supplies the packed DRBG and the unchanged round-table bytes. -/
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

structure Table where
  shaBase : BitVec 64
  ptr : BitVec 64
  keys : SHA.View

def Call.drbg (c : Call) := c.sp + 140#64
def Call.nonce (c : Call) := c.sp + 72#64
def Call.ref (c : Call) (n : BitVec 64) : StateSnap := {c.init with sp := c.sp - n}

structure NextSite (E : Env) (base : BitVec 64) (c : Call) (tab : Table) : Prop where
  image : SHA.Next.Image E tab.shaBase
  ret : E.code (Gen.CtRfc6979NextBlocks.pcAt tab.shaBase 44) (Gen.CtRfc6979Next.words 44)
  link : ∃ imm, Link E (pcAt base 30) (Gen.CtRfc6979NextBlocks.pcAt tab.shaBase 0) imm
  table : ∀ j, j < 256 → c.outside (tab.ptr + BitVec.ofNat 64 j)
  site : SHA.Hmac.Site E c.s₀ tab.shaBase (c.ref 96#64) tab.ptr tab.keys
  update : SHA.Hmac.Access E c.s₀ (c.ref 96#64) (c.drbg + 32#64) (c.drbg + 32#64)
    (c.sp - 96#64 + 15#64) 33
  generate : SHA.Hmac.Access E c.s₀ (c.ref 96#64) c.drbg (c.drbg + 32#64) c.drbg 32
  first : SHA.Next.CallAt E tab.shaBase 21
  second : SHA.Next.CallAt E tab.shaBase 26
  last : SHA.Next.CallAt E tab.shaBase 32
  slots : SHA.Next.Slots E c.s₀ (c.sp - 96#64)
  align : Mem.Store.isAligned (c.drbg + 64#64) 4 = true
  copy : SHA.Copy.Access E c.s₀ c.drbg (c.sp - 96#64 + 15#64) 32
  tag : WriteOK E c.s₀ (c.sp - 96#64 + 47#64) 1
  output : SHA.Copy.Access E c.s₀ c.drbg c.nonce 32
  flag : WriteOK E c.s₀ (c.drbg + 64#64) 4

def setupNext (base : BitVec 64) (t : StateSnap) := block5_out base t.g t.sp t.fl t.V

def nextCall (base : BitVec 64) (c : Call) (tab : Table) (i : Nat) (t : StateSnap) :
    SHA.Next.Call :=
  ⟨c.s₀,linked (pcAt base 30) (setupNext base t),c.a.state i,tab.ptr,tab.keys⟩

structure NextArgs (c : Call) (i : Nat) (t : StateSnap) : Prop extends Stable c t where
  src : t.g[1] = c.drbg
  dest : t.g[0] = c.nonce
  count : (t.g[22].setWidth 32).toNat = 256 - i
  state : SHA.Buffer t.V c.drbg (Drbg.pack (c.a.state i))

variable {E : Env} {base : BitVec 64} {c : Call} {tab : Table} {i : Nat} {t : StateSnap}

theorem nextPre (base : BitVec 64) (h : Round c i t) : NextArgs c i (setupNext base t) := by
  have regs := nextRegs base t.g t.sp t.fl t.V
  obtain ⟨dst,src⟩ := nextArgs base t.g t.sp t.fl t.V (by rw [h.sp]; exact h.fp)
  refine ⟨⟨h.sp,(regs 19 (by decide)).trans h.dst,(regs 20 (by decide)).trans h.msg,
    (regs 21 (by decide)).trans h.key,(regs 29 (by decide)).trans h.fp,
    fun j lo hi => (regs j (by omega)).trans (h.regs j lo hi),h.saved,h.frame⟩,
    src.trans (congrArg (· + 140#64) h.sp),dst.trans (congrArg (· + 72#64) h.sp),?_,h.state⟩
  rw [show (setupNext base t).g[22] = t.g[22] from regs 22 (by decide)]
  exact h.count

structure Locations (c : Call) (n : SHA.Next.Call) : Prop where
  src : n.src = c.drbg
  dst : n.dst = c.nonce
  stack : n.sp = c.sp - 96#64

theorem locations (base : BitVec 64) (tab : Table) (h : Round c i t) :
    Locations c (nextCall base c tab i t) := by
  have r := nextPre base h
  exact ⟨by simpa [nextCall,SHA.Next.Call.src,linked] using r.src,
    by simpa [nextCall,SHA.Next.Call.dst,linked] using r.dest,congrArg (· - 96#64) r.sp⟩

theorem nextRequirements (a : Start E c) (s : NextSite E base c tab) (h : Round c i t) :
    SHA.Next.Requirements E tab.shaBase (nextCall base c tab i t) := by
  let n := nextCall base c tab i t
  have loc := locations base tab h
  have pre := nextPre base h
  have sp : n.ref.sp = (c.ref 96#64).sp := loc.stack
  have site := s.site.transfer sp (fun j hj => pre.frame _ (s.table j hj))
  have upd := s.update.transfer sp
  have gen := s.generate.transfer sp
  have src : n.src = c.drbg := loc.src
  have dst : n.dst = c.nonce := loc.dst
  have stack : n.sp = c.sp - 96#64 := loc.stack
  have bound := a.slots.bound
  change SHA.Next.Requirements E tab.shaBase n
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,⟨site,?_,?_,?_,s.first,s.second,s.last⟩,?_,?_,⟨?_,?_,?_⟩,?_⟩
  · rw [stack]; exact s.slots
  · rw [src]; exact pre.state
  · intro j hj
    unfold SHA.Next.Call.beyond
    rw [src,stack]
    unfold Call.drbg
    simp only [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · rw [src]
    intro j hj
    unfold Call.drbg
    rw [BitVec.add_assoc,← BitVec.ofNat_add,BitVec.add_assoc,← BitVec.ofNat_add]
    exact a.slots.normal _ (by omega)
  · rw [src]
    unfold Call.drbg
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · rw [src]; exact s.align
  · intro j hj
    have hb := s.table j hj
    unfold SHA.Next.Call.beyond
    rw [src,stack]
    refine ⟨?_,outsideAway hb (i := 140) (n := 64) (by decide)⟩
    change 704 ≤ (tab.ptr + BitVec.ofNat 64 j - (c.sp - 96#64 - 608#64)).toNat
    unfold Call.sp
    unfold Call.outside at hb
    simp only [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat] at hb ⊢
    omega
  · rw [src,stack]; exact upd
  · rw [src]; exact gen
  · rw [src,stack]; exact s.copy
  · rw [stack]; exact s.tag
  · rw [src,dst]; exact s.output
  · intro j hj
    rw [stack,dst]
    unfold Call.nonce
    simp only [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · intro j hj
    rw [src,dst]
    unfold Call.drbg Call.nonce
    simp only [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · rw [src]; exact s.flag

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner
end
