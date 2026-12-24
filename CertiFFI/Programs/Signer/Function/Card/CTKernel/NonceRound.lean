/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.NonceStep

/-! Retain the BL state and its observation when composing a generator round.
The result is indexed by the same counter as the round's packed input. -/
@[expose] public noncomputable section
attribute [local instance] CertiFFI.Programs.Signer.Function.Card.CTKernel.Load.signed
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.Nonce
open CertiFFI.Card Walk.OpStep Walk.Region
open CertiFFI.Programs.Signer.Function.CTKernel
open ECDSA.Inner
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open OSWitness.Standard.SealStep OSWitness.Deploy.MemLink
open OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Cycle
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open Gen.CtEcdsaSignInnerBlocks
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

variable {a : CtSignArgs} {s : State} {c : ECDSA.Inner.Call} {tab : ECDSA.Inner.Table}

abbrev base := innerBase witnessLayout

def Invoked (r : LaunchRecord) (a : CtSignArgs) (k : LinuxK) (c : ECDSA.Inner.Call)
    (i : UInt32) (x y : State) (o : CycleObs) : Prop :=
  (indexed r a).step c.a.msg c.a.sk c.a.nd i (k,x) (k,y) (some (c.a.nonce i.toNat)) o ∧
  o.pre = x ∧ SailCycleV42 Rat x o.post ∧ ReadsLatest o ∧
  At (env a) (pcAt base 31) y ∧ holds c.s₀ (Generated c i.toNat) y

theorem round (r : LaunchRecord) (k : LinuxK) (i : UInt32) (hi : i.toNat < 256)
    (dis : CtSignDisjoint witnessLayout a)
    {scalar : BitVec 64} (pr : Program (env a) base scalar c tab) (start : Start (env a) c)
    (atPC : At (env a) (pcAt base 28) s) (init : holds c.s₀ (Round c i.toNat) s) :
    ∃ m x y o, Run (env a) m s x ∧ At (env a) callPC x ∧ Invoked r a k c i x y o := by
  obtain ⟨v,h,snap⟩ := init
  have im := pr.image
  have site := pr.next
  obtain ⟨m,x,pre,atX,hx⟩ := block5 (env a) im.good im.det c.s₀ base v.g v.sp v.fl v.V
    im.code ⟨trivial⟩ s atPC snap
  obtain ⟨imm,bl⟩ := site.link
  have advance : pcAt base 30 + 4#64 = pcAt base 31 := by unfold pcAt; bv_omega
  have resume := im.code.1 31 (by decide +kernel)
  have low := im.low 31 (by decide)
  rw [← advance] at resume low
  have req := nextRequirements start site h
  obtain ⟨n,y,run,atY,u,post,hy⟩ := SHA.Next.invoke (t := setupNext base v)
    site.image req site.ret bl resume low rfl x atX hx
  obtain ⟨o,obs⟩ := observation (r := r) (k := k) run atX atY
  obtain ⟨first,actual,latest⟩ := cycle obs
  have zero : x.regs.PSTATE.BTYPE = 0#2 := by
    refine pre.zeroAfter r.main k trivial ?_
    rw [atPC.1,atX.1]
    unfold pcAt
    bv_omega
  have took : (next r a).step (c.a.state i.toNat) (k,x) (k,y) (Drbg.next (c.a.state i.toNat)) o :=
    ⟨nextCall base c tab i.toNat v,setupNext base v,u,tab.shaBase,imm,n,dis,rfl,site.image,site.ret,bl,rfl,rfl,req,
      atX,zero,hx,run,obs,atY,hy,post,post.data,post.state⟩
  rw [advance] at atY
  exact ⟨m,x,y,o,pre,atX,⟨by omega,_,took,rfl⟩,first,actual,latest,atY,u,nextPost h post,hy⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.Nonce
end
