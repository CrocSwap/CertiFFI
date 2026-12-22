/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtGeCmovSeg0
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtGeCmovSeg1
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtGeCmovSeg2
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtFeCmovSeg0

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.TableRecorded
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Entry CalleeFrame
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

abbrev fp := CtFeCmovBlocks.pcAt
abbrev gp := CtGeCmovBlocks.pcAt
variable {E : Env} {plan : AccessPlan} {P : VA → Prop} {base leaf dst : VA}

structure ChildCode (E : Env) (plan : AccessPlan) (base leaf : VA) : Prop where
  fe : CtFeCmovBlocks.CodeAt E leaf
  ge : CtGeCmovBlocks.CodeAt E base
  putFe : ∀ k < CtFeCmov.count, plan (fp leaf k) = some (CtFeCmov.operands k,8)
  putGe : ∀ k < CtGeCmov.count, plan (gp base k) = some (CtGeCmov.operands k,8)
  first : BlSite E (gp base 7) (fp leaf 0) (CtGeCmov.words 7) 731
  second : BlSite E (gp base 11) (fp leaf 0) (CtGeCmov.words 11) 727
  firstRet : RetSite E (fp leaf 25) (gp base 8)
  secondRet : RetSite E (fp leaf 25) (gp base 12)

def field (E : Env) (P : VA → Prop) (leaf dst : VA) :=
  seq (CtFeCmovRecorded.pre0 E P leaf) (ret dst)

theorem fieldSound (w : World E plan P) (c : ChildCode E plan base leaf)
    (site : RetSite E (fp leaf 25) dst) :
    Sound E plan P 26 (fp leaf 0) dst (field E P leaf dst) :=
  (CtFeCmovRecorded.blockSound0 w c.fe c.putFe).chain
    (returning w site (c.putFe 25 (by decide)))

def groupMove (E : Env) (P : VA → Prop) (base leaf dst : VA) :=
  seq (CtGeCmovRecorded.pre0 E P base) (seq (bl 731)
    (seq (field E P leaf (gp base 8)) (seq (CtGeCmovRecorded.pre1 E P base)
      (seq (bl 727) (seq (field E P leaf (gp base 12))
        (seq (CtGeCmovRecorded.pre2 E P base) (ret dst)))))))

theorem groupSound (w : World E plan P) (c : ChildCode E plan base leaf)
    (site : RetSite E (gp base 22) dst) :
    Sound E plan P 75 (gp base 0) dst (groupMove E P base leaf dst) :=
  (CtGeCmovRecorded.blockSound0 w c.ge c.putGe).chain
    ((link w c.first (c.putGe 7 (by decide)) (by decide)).chain
    ((fieldSound w c c.firstRet).chain
    ((CtGeCmovRecorded.blockSound1 w c.ge c.putGe).chain
    ((link w c.second (c.putGe 11 (by decide)) (by decide)).chain
    ((fieldSound w c c.secondRet).chain
    ((CtGeCmovRecorded.blockSound2 w c.ge c.putGe).chain
      (returning w site (c.putGe 22 (by decide)))))))))

end CertiFFI.Programs.Signer.Function.Card.CTKernel.TableRecorded
end
