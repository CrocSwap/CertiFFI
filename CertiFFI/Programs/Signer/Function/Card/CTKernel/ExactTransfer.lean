/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.KernelExact

/-! The exact half of the signing claim across interruptions. An uninterrupted run to the first return is unique, so the exact
half has to be proved for that run only. -/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Card.Interrupt.Entry
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard OSWitness.Standard.SealStep OSWitness.Standard.SealHardware
open OSWitness.Deploy.MemLink
open IsaWitness.Std IsaWitness.Std.MemModel
open CertiFFI.Card.Contract
open CertiFFI.Programs.Signer.Function.Card.EcdsaSign
open CertiFFI.Programs.Signer.Function.CTKernel.ECDSA
open CertiFFI.Programs.Signer.Runtime (LaunchRecord)
open CertiFFI.Programs.Signer.Runtime.EntryCard
set_option autoImplicit false

variable {r : LaunchRecord} {L : CtKernelLayout} {a : CtSignArgs} {es : EcdsaSpec}
  {i : CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inputs}

/-- The 65 bytes are equal at two return states with the same user view (as in `ctSignPost_of_same`). -/
theorem readSig65_of_same {k l : LinuxK} {z t : State} {b : Bytes 65}
    (hsame : Same (ctFullScope L a) k z l t) (h : readSig65 r a (k, z) b) : readSig65 r a (l, t) b := by
  intro j
  have hv : ctFullScope L a (a.sig65 + BitVec.ofNat 64 j.val) :=
    ⟨_, Or.inr (Or.inr (Or.inr (Or.inr ⟨j.val, j.isLt, rfl⟩))), rfl⟩
  have hb : r.os.space.content k (userSide z) (a.sig65 + BitVec.ofNat 64 j.val) =
      r.os.space.content l (userSide t) (a.sig65 + BitVec.ofNat 64 j.val) :=
    hsame.bytes _ ⟨_, hv, rfl⟩
  exact hb.symm.trans (h j)

/-- `hz` and `ht` are not used: x0 and the bytes need no mode. They stay so that the call looks like `ctSignPost_of_same`. -/
theorem ctSignExact_of_same {k l : LinuxK} {z t : State}
    (_hz : CardReturned a.ret z) (_ht : CardReturned a.ret t)
    (hsame : Same (ctFullScope L a) k z l t) (h : CtSignExact r a es i k z) : CtSignExact r a es i l t := by
  have hgpr : ∀ j : Fin 31, z.regs.gpr[j] = t.regs.gpr[j] := fun j => congrArg (fun u => u.gpr j) hsame.regs
  have hgpr0 : t.regs.gpr[0] = z.regs.gpr[0] := (hgpr 0).symm
  refine ⟨?_, fun j b w => readSig65_of_same hsame (h.2 j b w)⟩
  rw [hgpr0]
  exact h.1

private theorem userPost {main : Nat} {p q : RunStep} {o o' : OSWitness.Standard.V1ProcessFrame.Source}
    {k k₁ l l₁ : LinuxK} (x : user main k p o k₁) (y : user main l q o' l₁) (eq : p.pre = q.pre) : p.post = q.post := by
  have cy := x.2.2.2.2.2.1
  have dy := y.2.2.2.2.2.1
  rw [eq] at cy
  unfold SailCycleV42 at cy dy
  injection cy.symm.trans dy

/-- Two uninterrupted runs from one start to their first return end in the same state. -/
theorem userReturn_unique {main : Nat} {ret : VA} {k l l' : LinuxK} {s t u : State} {xs ys : List RunStep}
    {ks ls : List LinuxK} {os ps : List OSWitness.Standard.V1ProcessFrame.Source}
    (x : PathOf (user main) k s xs ks os l t) (y : PathOf (user main) k s ys ls ps l' u)
    (hx : ∀ p ∈ xs, ¬ CardReturned ret p.pre) (hy : ∀ p ∈ ys, ¬ CardReturned ret p.pre)
    (tx : CardReturned ret t) (ty : CardReturned ret u) : t = u := by
  induction x generalizing ys ls ps with
  | nil =>
    cases y with
    | nil => rfl
    | cons pre _ _ => exact absurd (by rw [pre]; exact tx) (hy _ (List.mem_cons_self ..))
  | cons pre edge _ ih =>
    cases y with
    | nil => exact absurd (by rw [pre]; exact ty) (hx _ (List.mem_cons_self ..))
    | cons eq next tail =>
      cases edge.2.2.2.2.1
      cases next.2.2.2.2.1
      rw [← userPost edge next (pre.trans eq.symm)] at tail
      exact ih tail (fun _ h => hx _ (List.mem_cons_of_mem _ h))
        (fun _ h => hy _ (List.mem_cons_of_mem _ h)) tx

variable {N N' : Nat} {nc : NonceCalleeContract (LinuxK × State) CycleObs (ctSignFrame r L a)}
  {ctx : Bytes 200} {sk msg : Bytes 32} {nd : Option (Bytes 32)} {k : LinuxK} {s : State}

/-- **The lift.** `CtSignResult` plus the exact half for ONE uninterrupted run to the first return gives the exact result, for
interrupted runs as well. No `Inputs`, `Coverage` or `Config` is needed again: they were used up in `CtSignResult.actual`. The
bound and the write condition of `e` may be weaker than those of `h`. -/
theorem CtSignExactResult.of_result (h : CtSignResult N r L a es nc ctx sk msg nd k s)
    {W : List RunStep → VA → Prop}
    (e : progress r.main N' a.ret W (CtSignExact r a es ⟨ctx, sk, msg, nd⟩ k) k s) :
    CtSignExactResult N r L a es nc ctx sk msg nd k s := by
  obtain ⟨ys, ls, qs, u, path', _, ret', before', exact', _⟩ := e
  refine ⟨?_, fun M D C ph => ?_⟩
  · obtain ⟨xs, ks, os, t, path, len, ret, before, post, writes⟩ := h.uninterrupted
    obtain rfl : t = u := userReturn_unique path path' before before' ret ret'
    exact ⟨xs, ks, os, t, path, len, ret, before, ⟨post, exact'⟩, writes⟩
  · obtain ⟨ps, refK, refO, z, path, len, ret, before, post, writes, real⟩ := h.actual M D C ph
    obtain rfl : z = u := userReturn_unique path path' before before' ret ret'
    refine ⟨ps, refK, refO, z, path, len, ret, before, ⟨post, exact'⟩, writes, ?_⟩
    intro xs ks ls l t rp f rt nb
    obtain ⟨o, m, same, p, tried⟩ := real xs ks ls l t rp f rt nb
    exact ⟨o, m, same, ⟨p, ctSignExact_of_same ret rt same exact'⟩, tried⟩


end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
