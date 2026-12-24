/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.NonceStep
public import CertiFFI.Card.Walk.RegionZero

/-! The nonce call relation says the same as before `BranchOk` (D3655). `EntryZero.stepAt` is the
earlier text, over the earlier cursor, run and observation. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.Nonce.EntryZero
open CertiFFI.Card Walk.OpStep Walk.Region
open CertiFFI.Card.Walk.Region.EntryZero (at_iff run_iff steps_iff)
open CertiFFI.Programs.Signer.Function.CTKernel
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign (Bytes)
open OSWitness.Standard.SealStep OSWitness.Deploy.MemLink
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.MemModel
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open Gen.CtEcdsaSignInnerBlocks
set_option autoImplicit false
set_option maxRecDepth 20000

def observed (r : LaunchRecord) (E : Env) (k : LinuxK) (s t : State)
    (n : Nat) (o : CycleObs) : Prop :=
  ∃ st xs ks os, PathOf (Walk.cycleEdge r.main) k s (st :: xs) ks os k t ∧
    (st :: xs).length = n ∧ (∀ z ∈ st :: xs, Walk.Region.EntryZero.Within E z) ∧
    o = observe r.main st

def stepAt (L : CtKernelLayout) (E : Env) (r : LaunchRecord) (a : CtSignArgs)
    (st : Rfc6979State)
    (x y : LinuxK × State) (out : Bytes 32 × Rfc6979State) (o : CycleObs) : Prop :=
  ∃ (c : SHA.Next.Call) (pre post : StateSnap) (base : BitVec 64) (imm : BitVec 26) (n : Nat),
    CtSignDisjoint L a ∧ x.1 = y.1 ∧
    SHA.Next.Image E base ∧
    E.code (Gen.CtRfc6979NextBlocks.pcAt base 44) (Gen.CtRfc6979Next.words 44) ∧
    Link E (pcAt (innerBase L) 30) (Gen.CtRfc6979NextBlocks.pcAt base 0) imm ∧
    c.init = linked (pcAt (innerBase L) 30) pre ∧ c.state = st ∧ SHA.Next.Requirements E base c ∧
    Walk.Region.EntryZero.At E (pcAt (innerBase L) 30) x.2 ∧ atSnap c.s₀ pre x.2 ∧
    Walk.Region.EntryZero.Run E n x.2 y.2 ∧
    observed r E x.1 x.2 y.2 n o ∧
    Walk.Region.EntryZero.At E ((pcAt (innerBase L) 30) + 4#64) y.2 ∧
    atSnap c.s₀ post y.2 ∧ SHA.Next.Post c post ∧
    SHA.Buffer post.V c.dst out.1 ∧ SHA.Buffer post.V c.src (Drbg.pack out.2)

variable {L : CtKernelLayout} {E : Env} {r : LaunchRecord} {a : CtSignArgs}

theorem observed_iff {k : LinuxK} {s t : State} {n : Nat} {o : CycleObs} (clears : E.clears)
    (start : s.regs.PSTATE.BTYPE = 0#2) (last : t.regs.PSTATE.BTYPE = 0#2) :
    Nonce.observed r E k s t n o ↔ observed r E k s t n o := by
  constructor
  · rintro ⟨st,xs,ks,os,p,len,each,eq⟩
    exact ⟨st,xs,ks,os,p,len,(steps_iff p clears start last).mp each,eq⟩
  · rintro ⟨st,xs,ks,os,p,len,each,eq⟩
    exact ⟨st,xs,ks,os,p,len,(steps_iff p clears start last).mpr each,eq⟩

/-- The relation with `BranchOk` and its explicit `BTYPE = 0` is exactly the earlier one. -/
theorem stepAt_iff (clears : E.clears) (st : Rfc6979State) (x y : LinuxK × State)
    (out : Bytes 32 × Rfc6979State) (o : CycleObs) :
    Nonce.stepAt L E r a st x y out o ↔ stepAt L E r a st x y out o := by
  constructor
  · rintro ⟨c,pre,post,base,imm,n,h1,h2,h3,h4,h5,h6,h7,h8,atX,zero,h9,run,obs,atY,rest⟩
    have last : y.2.regs.PSTATE.BTYPE = 0#2 := by
      refine run.zeroAfter r.main x.1 clears ?_
      rw [atX.1,atY.1]
      bv_omega
    exact ⟨c,pre,post,base,imm,n,h1,h2,h3,h4,h5,h6,h7,h8,at_iff.mpr ⟨atX,zero⟩,h9,
      (run_iff clears zero last).mp run,(observed_iff clears zero last).mp obs,
      at_iff.mpr ⟨atY,last⟩,rest⟩
  · rintro ⟨c,pre,post,base,imm,n,h1,h2,h3,h4,h5,h6,h7,h8,atX,h9,run,obs,atY,rest⟩
    obtain ⟨atX,zero⟩ := at_iff.mp atX
    obtain ⟨atY,last⟩ := at_iff.mp atY
    exact ⟨c,pre,post,base,imm,n,h1,h2,h3,h4,h5,h6,h7,h8,atX,zero,h9,
      (run_iff clears zero last).mpr run,(observed_iff clears zero last).mpr obs,atY,rest⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.Nonce.EntryZero
end
