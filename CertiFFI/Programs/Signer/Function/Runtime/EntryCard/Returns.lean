/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Actual
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Returning
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.IscWalk

/-! The bound belongs to the uninterrupted execution. All first returns of
the real system preserve the projected result and logical caller frame.
The limit on writes at an attempted instruction uses the actual prefix. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard.SealStep OSWitness.Standard.SealHardware OSWitness.Deploy.MemLink
open CertiFFI.Programs.Signer.Function.Card.LessThanBit (CardReturned)
open CertiFFI.Programs.Signer.Function.Card.IsCanonical
open IsaWitness.Std (State)
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
set_option autoImplicit false

def resultFrame (r : LaunchRecord) (k : LinuxK) (s : State) (F : VA → Prop) (depth : Nat)
    (result : BitVec 64 → Prop) (l : LinuxK) (t : State) : Prop :=
  result t.regs.gpr[0] ∧ CertiFFI.Card.CardFrame r.os.space F (fun _ => False) depth
    k (userSide s) l (userSide t)

def Returns (r : LaunchRecord) (M : RealSys) (k : LinuxK) (s : State)
    (N : Nat) (ret : VA) (W : List RunStep → VA → Prop) (post : LinuxK → State → Prop) : Prop :=
  ∃ ps refK refO z, PathOf (user r.main) k s ps refK refO k z ∧
    ps.length ≤ N ∧ CardReturned ret z ∧ (∀ p ∈ ps, ¬ CardReturned ret p.pre) ∧
    post k z ∧ boundedWrites W ps ∧
    ∀ xs ks ls l t, RealPath M k s xs ks ls l t → Fetches xs ls →
      CardReturned ret t → (∀ a ∈ xs, ¬ CardReturned ret a.pre) →
      Observed xs ls ∧ Matches (SignerFootprint r) k ps xs ks (ls.map Prod.snd) ∧
        Same (SignerFootprint r) k z l t ∧ post l t ∧ attempts W xs (ls.map Prod.snd)

variable {r : LaunchRecord} {D : DeploymentConstraints r.os} {M : RealSys}
  {C : ChipMemConfig} {Config : LinuxK → State → Prop} {k : LinuxK} {s : State}

theorem Inputs.returns (h : Inputs r D M C (SignerFootprint r) Config)
    {N depth : Nat} {ret : VA} {F : VA → Prop} {result : BitVec 64 → Prop} {W : List RunStep → VA → Prop}
    (run : progress r.main N ret W (resultFrame r k s F depth result k) k s)
    (valid : Config k s) (cover : Coverage r.main (SignerFootprint r) Config k s ret)
    (stable : StableWrites W) (sub : ∀ v, F v → SignerFootprint r v) :
    Returns r M k s N ret W (resultFrame r k s F depth result) := by
  apply realTransfer (post := resultFrame r k s F depth result) h run valid cover stable
  intro z l t _ _ same out
  have eq : z.regs.gpr[0] = t.regs.gpr[0] := congrArg (fun a => a.gpr 0) same.regs
  exact ⟨eq ▸ out.1, same.frame (r := r) sub out.2⟩

theorem XL.returns {e : LArgs} (x : XL r e k s)
    (h : Inputs r D M C (SignerFootprint r) Config)
    (valid : Config k s) (cover : Coverage r.main (SignerFootprint r) Config k s e.ret) :
    Returns r M k s 35 e.ret (fun _ _ => False)
      (resultFrame r k s (SignerFootprint r) 0 (fun v => v = (e.a.lessThanBit e.b).toBitVec)) :=
  h.returns (lessThanBit r e k s x) valid cover (stable_constant _) (fun _ hv => hv)

theorem XI.returns {e : IscE Scalar} (x : XI r e k s)
    (h : Inputs r D M C (SignerFootprint r) Config)
    (valid : Config k s) (cover : Coverage r.main (SignerFootprint r) Config k s e.ret)
    (a : IscRt) (warm : Warm a r e s) :
    Returns r M k s 140 e.ret (iscWrites r e a)
      (resultFrame r k s (iscFv r e.pa e.sp0) iscDepth (fun v => v.setWidth 8 = iscRes e.a)) :=
  h.returns (iscProgress r e k s x a warm) valid cover (iscStable r e a) x.footprint

/-- Every XI admits an uninterrupted candidate return using its own warm
description. This does not require a hardware realization premise. -/
theorem XI.admitted {e : IscE Scalar} (x : XI r e k s)
    (d : DeploymentConstraints r.os) (cfg : LinuxK → State → Prop) :
    ∃ xs ks os z, PathOf (candidate r d (SignerFootprint r) cfg) k s xs ks os k z ∧
      xs.length ≤ 140 ∧ CardReturned e.ret z ∧ (∀ p ∈ xs, ¬ CardReturned e.ret p.pre) ∧
      resultFrame r k s (iscFv r e.pa e.sp0) iscDepth (fun v => v.setWidth 8 = iscRes e.a) k z := by
  obtain ⟨a,warm⟩ := x.runtime
  obtain ⟨xs,ks,os,z,ref,len,last,early,out,_⟩ := iscProgress r e k s x a warm
  exact ⟨xs,ks,os,z,EntryCard.admitted (r := r) d _ _ ref,len,last,early,out⟩

/-- The result does not depend on choosing an allocator description.
Every description of this same entry state bounds the actual attempts. -/
theorem XI.actual {e : IscE Scalar} (x : XI r e k s)
    (h : Inputs r D M C (SignerFootprint r) Config)
    (valid : Config k s) (cover : Coverage r.main (SignerFootprint r) Config k s e.ret)
    {xs ks ls l t} (path : RealPath M k s xs ks ls l t) (fetch : Fetches xs ls)
    (done : CardReturned e.ret t) (first : ∀ st ∈ xs, ¬ CardReturned e.ret st.pre) :
    Observed xs ls ∧
    resultFrame r k s (iscFv r e.pa e.sp0) iscDepth (fun v => v.setWidth 8 = iscRes e.a) l t ∧
    ∀ a, Warm a r e s → attempts (iscWrites r e a) xs (ls.map Prod.snd) := by
  have all (a : IscRt) (w : Warm a r e s) :
      resultFrame r k s (iscFv r e.pa e.sp0) iscDepth (fun v => v.setWidth 8 = iscRes e.a) l t ∧
      attempts (iscWrites r e a) xs (ls.map Prod.snd) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,every⟩ := x.returns h valid cover a w
    exact (every _ _ _ _ _ path fetch done first).2.2.2
  obtain ⟨a,warm⟩ := x.runtime
  obtain ⟨_,_,_,_,_,_,_,_,_,_,every⟩ := x.returns h valid cover a warm
  exact ⟨(every _ _ _ _ _ path fetch done first).1,(all a warm).1,fun b w => (all b w).2⟩

theorem XL.actual {e : LArgs} (x : XL r e k s)
    (h : Inputs r D M C (SignerFootprint r) Config)
    (valid : Config k s) (cover : Coverage r.main (SignerFootprint r) Config k s e.ret)
    {xs ks ls l t} (path : RealPath M k s xs ks ls l t) (fetch : Fetches xs ls)
    (done : CardReturned e.ret t) (first : ∀ st ∈ xs, ¬ CardReturned e.ret st.pre) :
    Observed xs ls ∧
    resultFrame r k s (SignerFootprint r) 0 (fun v => v = (e.a.lessThanBit e.b).toBitVec) l t ∧
    ∀ (i : Nat) st o, xs[i]? = some st → (ls.map Prod.snd)[i]? = some o →
      ∀ v, ¬ delta st o v := by
  obtain ⟨reg,frame,quiet⟩ := ltbReturning x valid cover (h.project path fetch) done first
  obtain ⟨_,_,_,_,_,_,_,_,_,_,every⟩ := x.returns h valid cover
  exact ⟨(every _ _ _ _ _ path fetch done first).1,⟨reg,frame⟩,quiet⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
