/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Assembly
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Return
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.EntryCT0

/-! Assemble the inner function and envelope on the entry card's memory policy.
At entry the signature buffer is public. Inside the signer it can hold secret output. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Assembly
open IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Leak
open CertiFFI.Card.Walk.CT0Step CertiFFI.Programs.Signer.Function.CTKernel.Gen
open CT0Route CT0KernelEnv CT0Envelope EntryCT0 EntryCT2
set_option autoImplicit false

def restrictEntry {A B C : SLab} (K : Schedule A B) (pos : 0 < K.steps)
    (start : C.Le A) : Schedule C B := by
  let L := fun i : Nat => if i = 0 then C else K.sched i
  have before (i : Nat) : (L i).Le (K.sched i) := by
    by_cases h : i = 0
    · subst i
      rw [K.headEq]
      exact start
    simp only [L, ite_eq_right h]
    exact fun _ _ l => l
  refine ⟨K.steps,L,rfl,by simp [L,Nat.ne_of_gt pos,K.tailEq],?_,?_⟩
  · exact fun i hi s u t low run => K.lockstep i hi s u t (before i s u low) run
  intro i hi s u t v low run run'
  exact K.stepPairs i hi s u t v (before i s u low) run run'

def entryLabel (a : CtSignArgs) (s : State) (p : Point) : SLab :=
  kernelLLab (fun _ => false) (ctSignSec a s) p.holds

variable {a : CtSignArgs} {s u : State} {c : Context} {p q entry resume : Point} {n : Nat}

theorem enter (sec : c.sec = ctSignExitSec a s) : (entryLabel a s p).Le (p.lab c) := by
  intro t v l
  refine ⟨⟨?_,l.1.choice,l.1.occ,?_,trivial,trivial⟩,l.2⟩
  · exact fun i hi => l.1.regs i (kernelPub_mono (f₁ := fun _ => false)
      (f₂ := p.secret) (fun _ h => by cases h) i hi)
  intro i pub
  apply l.1.mem i
  intro h
  apply pub
  rw [sec]
  exact ctSignSec_sub_exitSec a s i h

/-- A single concrete inner schedule supplies the entry card and return comparison. -/
structure Sign (a : CtSignArgs) (s : State) (c : Context) (p entry resume q : Point) (n : Nat) where
  sec : c.sec = ctSignExitSec a s
  ret : c.ret = a.ret
  distinct : c.pc CtEcdsaSignEnvelope.listing 8 ≠ c.ret
  env : Inputs c p entry resume q
  inner : Certified (signChild c) CtEcdsaSignInner.listing entry resume n

namespace Sign
variable (h : Sign a s c p entry resume q n)

def cert : CT0FnCert AllCT1.allListings (entryLabel a s p) (q.lab c) :=
  let whole := envelopeCert h.env h.inner.cert
  ⟨whole.ct1,restrictEntry whole.lock
    (by rw [show whole.lock.steps = _ from envelopeCert_steps h.env h.inner.cert]; omega)
    (enter h.sec)⟩

theorem steps : h.cert.lock.steps = 806 + n :=
  (envelopeCert_steps h.env h.inner.cert).trans (congrArg (806 + ·) h.inner.steps)

include h in
theorem kernel : OpenKernelCT0Cert (entryLabel a s p) (q.lab c) := ⟨h.cert⟩

def boundary {d : Layout} (h : Sign d.args s c p entry resume q n)
    (base : c.base = d.base) (low : SLow (entryLabel d.args s p) s u)
    (status : Loc.gpr 0 ∈ (q.lab c).lab.pub)
    (saved : ∀ pa, d.frame pa → (q.lab c).lab.pubMem pa)
    (caller : ∀ t v, SLow (q.lab c) t v → CertiFFI.Grades.ReturnTo d.args.ret t →
      ((∃ x, cycle t x) ↔ (∃ y, cycle v y))) :
    Boundary d s u (806 + n) :=
  ⟨⟨c,base,p,entry,resume,q,h.env,h.inner.cert,congrArg (806 + ·) h.inner.steps,
    enter h.sec s u low,status,saved⟩,h.inner.visible,caller⟩

end Sign
end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Assembly
end
