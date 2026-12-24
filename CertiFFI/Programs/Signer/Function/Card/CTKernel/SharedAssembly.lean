/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.SharedGrades
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0AssemblyEntry

/-! Use the same physical exit policy for both keys. The last 32 stack bytes
save the caller's registers and remain public throughout the signer. -/
@[expose] public noncomputable section
attribute [local instance] CertiFFI.Programs.Signer.Function.Card.CTKernel.Load.signed
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.TwoRun
open IsaWitness.Std.Leak OSWitness.Machine OSWitness.Standard
open CertiFFI.Card.Walk.CT0Step
open EntryCT0 EntryCT2 CT0Route CT0Envelope CT0KernelEnv CT0Assembly
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

private theorem exitMapped {v : VA} (h : ctSignExitSecretVA args v) : mapped v := by
  rcases h with ((key | nd | ⟨j,hj,rfl⟩) | out)
  · exact witness_in_mapped (.inl key)
  · exact (nd.1 rfl).elim
  · exact mapped_of_page (witness_stack_rw ⟨j,by omega,rfl⟩)
  · exact mapped_of_page (witness_out_rw out)

theorem exitRead (i : Fin 2) {v : VA} (h : ctSignExitSecretVA args v) :
    el0ReadPA? (state i) v = some (pa v) := by
  have hm := exitMapped h
  obtain ⟨⟨w,x⟩,e⟩ := Option.isSome_iff_exists.mp hm
  have l := mapped_low hm
  have eq : untag v = v.toNat := Nat.mod_eq_of_lt (by omega)
  have hv : untag v < 2^31 := by omega
  have ep : vpn v * 4096 = page v := by rw [vpn,eq]; rfl
  have rd := (views (bt := .ctKernel) hv (ep.symm ▸ e : pageClass (vpn v * 4096) = some (w,x))).1
  rw [readPA,rd,physAt,eq]
  rfl

theorem exitPhysical (i : Fin 2) (p : Nat) :
    ctSignExitSec args (state i) p ↔ ∃ v, ctSignExitSecretVA args v ∧ pa v = p := by
  constructor
  · rintro ⟨v,h,c,hc,q,u,r,rfl⟩
    have rd := exitRead i h
    have got : el0ReadPA? (state i) v = some q.toNat :=
      Option.bind_eq_some_iff.mpr ⟨c,hc,Option.bind_eq_some_iff.mpr ⟨(q,u),r,rfl⟩⟩
    exact ⟨v,h,Option.some.inj (rd.symm.trans got)⟩
  rintro ⟨v,h,rfl⟩
  have rd := exitRead i h
  unfold el0ReadPA? at rd
  obtain ⟨c,hc,r⟩ := Option.bind_eq_some_iff.mp rd
  obtain ⟨⟨q,u⟩,ok,eq⟩ := Option.bind_eq_some_iff.mp r
  exact ⟨v,h,c,hc,q,u,ok,Option.some.inj eq⟩

theorem savedPublic (i : Fin 2) {p : Nat} (frame : deployment.frame p) :
    ¬ ctSignExitSec args (state i) p := by
  obtain ⟨j,hj,hlo,rfl⟩ := frame
  rw [exitPhysical]
  rintro ⟨v,h,eq⟩
  change pa v = pa (args.sp0 - 4128#64 + BitVec.ofNat 64 j) at eq
  rcases h with ((⟨k,hk,rfl⟩ | nd | ⟨k,hk,rfl⟩) | ⟨k,hk,rfl⟩)
  · simp only [pa,args,witnessArgs,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_sub] at eq
    omega
  · exact nd.1 rfl
  all_goals
    simp only [pa,args,witnessArgs,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_sub] at eq
    omega

def signer : Context := ⟨base,args.ret,ctSignExitSec args (state 0),(state 0).regs⟩

theorem signerSec (i : Fin 2) : signer.sec = ctSignExitSec args (state i) := by
  funext p
  exact propext ((exitPhysical 0 p).trans (exitPhysical i p).symm)

theorem signerResume : signer.pc CtEcdsaSignEnvelope.listing 8 ≠ signer.ret :=
  envelopeResume

variable {p start resume q : Point} {n : Nat}

theorem initial (both : ∀ i, p.holds (state i)) (i j : Fin 2) :
    SLow (CT0Assembly.entryLabel args (state i) p) (state i) (state j) := by
  unfold CT0Assembly.entryLabel
  rw [secret_eq i 0]
  exact ⟨(low i j).1,both i,both j⟩

def assembled (i : Fin 2) (env : Inputs signer p start resume q)
    (inner : Certified (signChild signer) CtEcdsaSignInner.listing start resume n) :
    Sign args (state i) signer p start resume q n :=
  ⟨signerSec i,rfl,signerResume,env,inner⟩

/-- Specialize the schedule head to exactly the pair accepted by Shared.pairedRuns. -/
def pairCert (env : Inputs signer p start resume q)
    (inner : Certified (signChild signer) CtEcdsaSignInner.listing start resume n)
    (both : ∀ i, p.holds (state i)) :
    CT0FnCert AllCT1.allListings Shared.entryLabel (q.lab signer) := by
  let h := assembled 0 env inner
  refine ⟨h.cert.ct1,restrictEntry h.cert.lock (by rw [h.steps]; omega) ?_⟩
  intro s u l
  obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := l.2
  exact ⟨l.1,both i,both j⟩

theorem pairSteps (env : Inputs signer p start resume q)
    (inner : Certified (signChild signer) CtEcdsaSignInner.listing start resume n)
    (both : ∀ i, p.holds (state i)) :
    (pairCert env inner both).lock.steps = 806 + n :=
  (assembled 0 env inner).steps

def sharedBoundary (i j : Fin 2) (env : Inputs signer p start resume q)
    (inner : Certified (signChild signer) CtEcdsaSignInner.listing start resume n)
    (both : ∀ k, p.holds (state k)) (status : q.secret 0 = false)
    (caller : ∀ t v, SLow (q.lab signer) t v → CertiFFI.Grades.ReturnTo args.ret t →
      ((∃ x, cycle t x) ↔ (∃ y, cycle v y))) :
    EntryCT2.Boundary deployment (state i) (state j) (806 + n) := by
  refine Sign.boundary (assembled i env inner) rfl (initial both i j) ?_
    (fun _ h => savedPublic 0 h) caller
  exact List.mem_filter.mpr ⟨by decide +kernel,by simp [kernelKeep,status]⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
end
