/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ReadLeaf
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtScIsCanonicalCT1
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScIsCanonicalRun

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
open CertiFFI.Card.Walk.Listing
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open IsaWitness.Forms.Impl
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

namespace CT0ScIsCanonical
open CtScIsCanonical
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.UserView
open CT0KernelEnv CT0ScIsZero

abbrev mask := CT0ReadLeaf.mask 28
abbrev fields := CT0ReadLeaf.fields listing
def load (k : Nat) : Prop := k = 1 ∨ k = 15
abbrev extra := CT0ReadLeaf.extra listing 28 load

theorem staticChecks : CT0ReadLeaf.Checked listing 28 load where
  count := rfl
  ret := by decide +kernel
  noLoad := by simp [load]
  enc := by rintro k (rfl|rfl) <;> decide +kernel
  src := by rintro k (rfl|rfl) hn <;> decide +revert +kernel
  clear := by rintro k (rfl|rfl) <;> decide +kernel
  reg := by
    intro k hk hl
    have valid : ∀ j : Fin 28, j.val ≠ 1 → j.val ≠ 15 →
        (operands j.val).encode = words j.val ∧
        CT0Reg.check (mask (j.val+1)) (operands j.val) = true := by decide +kernel
    exact valid ⟨k, hk⟩ (fun e => hl (.inl e)) (fun e => hl (.inr e))

open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CT0Step (CT0FnCert)
open CtScIsCanonicalBlocks

def certOfAuthority [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base retPC : BitVec 64} {retW : BitVec 32}
    (code : CodeAt E base) (back : E.code retPC retW)
    (sec : Nat → Prop) (r0 : Regs)
    (P : State → Prop) (start : ∀ s, P s → Start E base retPC s)
    (auth : ∀ k, k < count → ∀ s, reached P k s →
      AuthorityFor sec r0 (mask k) (words k) (extra r0 sec k) s) :
    CT0FnCert [listing] (kernelLLab (mask 0) sec (reached P 0))
      (kernelLLab (mask count) sec (reached P count)) := by
  refine leafCert ct1_spec mask (fun k _ => CT0ReadLeaf.mono 28 k)
    sec r0 P fields load (fun k => k = 28) ?_ auth (CT0ReadLeaf.decode staticChecks sec r0)
  rintro k hk s ⟨a, ha, run⟩
  exact progress good det code back k hk s ⟨a, start a ha, run⟩

end CT0ScIsCanonical
end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
