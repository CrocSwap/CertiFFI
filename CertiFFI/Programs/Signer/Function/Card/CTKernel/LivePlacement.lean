/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.RecordedAgreement
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.SharedFunctionEntry
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.LoadOffset

/-! Reuse linked instruction placement with the admitted call's writes and return PC. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.Standalone
open CertiFFI.Card.Walk CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Walk.Region
open CertiFFI.Card.Entry CertiFFI.Card.Interrupt Shared Shared.FunctionEntry
open IsaWitness.Std OSWitness.Machine
set_option autoImplicit false
variable [Load]

def LinkedCode (E : Env) : Prop := ∀ pc w, env.code pc w → E.code pc w

theorem linkedCode (a : CtSignArgs) : LinkedCode (imageEnv Load.layout a image) :=
  fun _ _ h => h

variable {E F : Env} {pc target stop : VA} {w : BitVec 32} {imm : BitVec 26}

theorem LinkedCode.bl (h : LinkedCode E) (site : BlSite env pc target w imm) :
    BlSite E pc target w imm := by
  obtain ⟨tw,mem⟩ := site.targetMem
  exact ⟨h _ _ site.mem,⟨tw,h _ _ mem⟩,site.cont,site.cf,site.enc,site.nr,site.low,site.tgt⟩

theorem LinkedCode.stoppedBl (h : LinkedCode E) (site : BlSite env pc target w imm)
    (src : pc ≠ stop) (dst : target ≠ stop) :
    BlSite (stopAt E stop) pc target w imm := by
  obtain ⟨tw,mem⟩ := site.targetMem
  exact ⟨⟨h _ _ site.mem,src⟩,⟨tw,h _ _ mem,dst⟩,site.cont,site.cf,site.enc,site.nr,site.low,site.tgt⟩

theorem separateText {x y : VA} {m n : Nat}
    (lx : x.toNat + 4 * m ≤ 2^55) (ly : y.toNat + 4 * n ≤ 2^55)
    (apart : x.toNat + 4 * m ≤ y.toNat ∨ y.toNat + 4 * n ≤ x.toNat)
    (j : Nat) (hj : j < n) (i : Nat) (hi : i < m) :
    x + BitVec.ofNat 64 (4 * i) ≠ y + BitVec.ofNat 64 (4 * j) := by
  intro eq
  have e := congrArg BitVec.toNat eq
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_add,BitVec.toNat_ofNat] at e
  omega

end CertiFFI.Programs.Signer.Function.Card.CTKernel.Standalone
end
