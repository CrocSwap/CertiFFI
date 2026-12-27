/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.Composition
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.Addresses
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.AffineBudget
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.FieldLink

open IsaWitness.Release.Export.KitMem (Untagged)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.EC

open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk
open CertiFFI.Card.Walk.CalleeFrame (ByteBudget)
open CertiFFI.Card.Walk.Region
open CertiFFI.Card.Walk.OpStep
open CertiFFI.Math.Limbs4
open CertiFFI.Math.WeierstrassJac
open CertiFFI.Programs.Signer.Function.CTKernel.FE
open CertiFFI.Programs.Signer.Function.CTKernel.EC.Secp256k1Table
open KitMem

set_option autoImplicit false


set_option maxHeartbeats 900000

/-- Code and branch facts shared by all calls in one loaded signer image. -/
structure PointImage (E : Env) (b fieldBase : BitVec 64) where
  fe : FieldImage E fieldBase
  codeEcmultGen : Gen.CtEcmultGenBlocks.CodeAt E b
  retEcmultGen : E.code (Gen.CtEcmultGenBlocks.pcAt b 130) 0xd65f03c0#32
  codeEcmult : Gen.CtEcmultBlocks.CodeAt E b
  retEcmult : E.code (Gen.CtEcmultBlocks.pcAt b 101) 0xd65f03c0#32
  codeTableSelect : Gen.CtTableSelectBlocks.CodeAt E b
  retTableSelect : E.code (Gen.CtTableSelectBlocks.pcAt b 40) 0xd65f03c0#32
  codeGeCmov : Gen.CtGeCmovBlocks.CodeAt E b
  retGeCmov : E.code (Gen.CtGeCmovBlocks.pcAt b 22) 0xd65f03c0#32
  codeGejCmov : Gen.CtGejCmovBlocks.CodeAt E b
  retGejCmov : E.code (Gen.CtGejCmovBlocks.pcAt b 19) 0xd65f03c0#32
  codeGejDouble : Gen.CtGejDoubleBlocks.CodeAt E b
  retGejDouble : E.code (Gen.CtGejDoubleBlocks.pcAt b 93) 0xd65f03c0#32
  codeGejAddGe : Gen.CtGejAddGeBlocks.CodeAt E b
  retGejAddGe : E.code (Gen.CtGejAddGeBlocks.pcAt b 139) 0xd65f03c0#32
  codeGejAdd : Gen.CtGejAddBlocks.CodeAt E b
  retGejAdd : E.code (Gen.CtGejAddBlocks.pcAt b 151) 0xd65f03c0#32
  codeGejToAffine : Gen.CtGejToAffineBlocks.CodeAt E b
  retGejToAffine : E.code (Gen.CtGejToAffineBlocks.pcAt b 34) 0xd65f03c0#32
  sitesGen : EcmultGenSites E b
      (Gen.CtGejDoubleBlocks.pcAt b 0)
      (Gen.CtTableSelectBlocks.pcAt b 0)
      (Gen.CtGejAddGeBlocks.pcAt b 0)
  sitesDbl : GejDoubleSites E b (fieldPCs fieldBase)
  blTS21   : BlSite E (Gen.CtTableSelectBlocks.pcAt b 21) (Gen.CtGeCmovBlocks.pcAt b 0)
  blGeC7   : BlSite E (Gen.CtGeCmovBlocks.pcAt b 7) (fieldPCs fieldBase).cmov
  blGeC11  : BlSite E (Gen.CtGeCmovBlocks.pcAt b 11) (fieldPCs fieldBase).cmov
  sitesAG  : GejAddGeSites E b (fieldPCs fieldBase)
      (Gen.CtGejDoubleBlocks.pcAt b 0)
      (Gen.CtGejCmovBlocks.pcAt b 0)
  blGjC7   : BlSite E (Gen.CtGejCmovBlocks.pcAt b 7) (fieldPCs fieldBase).cmov
  blGjC11  : BlSite E (Gen.CtGejCmovBlocks.pcAt b 11) (fieldPCs fieldBase).cmov
  blGjC15  : BlSite E (Gen.CtGejCmovBlocks.pcAt b 15) (fieldPCs fieldBase).cmov
  sitesEcm : EcmultSites E b
      (Gen.CtGejDoubleBlocks.pcAt b 0)
      (Gen.CtGejAddGeBlocks.pcAt b 0)
      (Gen.CtGejCmovBlocks.pcAt b 0)

  sitesAdd : GejAddSites E b (fieldPCs fieldBase)
    (Gen.CtGejDoubleBlocks.pcAt b 0) (Gen.CtGejCmovBlocks.pcAt b 0)
  sitesAffine : GejToAffineSites E b (fieldPCs fieldBase)

variable {E : Env} {b fieldBase r x y k lr : BitVec 64} {s : State}
  [FL : FieldLaw Fp] (hc : FpCompat FL)
  (good : E.Safe) (det : CodeDet E.code) (im : PointImage E b fieldBase) (fermat : FermatP)
include hc good det im fermat

theorem linkedAffine (a : GejVal) (P : BitVec 64 → Prop)
    (stack : ByteBudget E s (s.regs.SP_EL0 - 496#64) 496)
    (rd : PointRead s x 96) (wr : AffineOutput E s r)
    (hr : DisjointRange r 72 (s.regs.SP_EL0 - 496#64) 496)
    (hx : DisjointRange x 96 (s.regs.SP_EL0 - 496#64) 496)
    (sep : DisjointRange r 72 x 96)
    (mapped : ∃ w, E.code lr w)
    (low : ∀ q, P q → Untagged q)
    (away : ∀ q, P q → ¬ InRange r 72 q)
    (safe : ∀ q, P q → ¬ InStackScratch s.regs.SP_EL0 496 q) :
    Contract E (Gen.CtGejToAffineBlocks.pcAt b 0) lr
      (fun t => t = s ∧ gprAt t 0 = r ∧ gprAt t 1 = x ∧ gprAt t 30 = lr ∧ GejMemAt t x a)
      (fun t => (∃ v : GeVal, GeMemAt t r v ∧ GeCanonical v ∧ v.toAffPt = a.toJacPt.toAff) ∧
        CalleeSavedEq s t ∧ MemAgreeOn P s t) := by
  rintro t atT ⟨rfl,h0,h1,h30,mem⟩
  exact ct_gej_to_affine_contract hc good det im.codeGejToAffine im.retGejToAffine im.sitesAffine
    (im.fe.callees good det fermat) t lr r x a P low away safe t atT
    ⟨rfl,affineBudget stack rd wr hr hx sep (by rw [h30]; exact mapped),h0,h1,h30,mem⟩

theorem linkedAddPoint (a c : GejVal) (P : BitVec 64 → Prop)
    (ca : GejCanonical a) (cc : GejCanonical c)
    (stack : ByteBudget E s (s.regs.SP_EL0 - 976#64) 976)
    (wr : PointWrite E s r 96) (ra : PointRead s x 96) (rc : PointRead s y 96)
    (hr : DisjointRange r 96 (s.regs.SP_EL0 - 976#64) 976)
    (hx : DisjointRange x 96 (s.regs.SP_EL0 - 976#64) 976)
    (hy : DisjointRange y 96 (s.regs.SP_EL0 - 976#64) 976)
    (mapped : ∃ w, E.code lr w)
    (low : ∀ q, P q → Untagged q)
    (away : ∀ q, P q → ¬ InRange r 96 q)
    (safe : ∀ q, P q → ¬ InStackScratch s.regs.SP_EL0 976 q) :
    Contract E (Gen.CtGejAddBlocks.pcAt b 0) lr
      (fun t => t = s ∧ gprAt t 0 = r ∧ gprAt t 1 = x ∧ gprAt t 2 = y ∧ gprAt t 30 = lr ∧
        GejMemAt t x a ∧ GejMemAt t y c)
      (fun t => (∃ v : GejVal, GejMemAt t r v ∧ GejCanonical v ∧
        v.toJacPt.toAff = affAdd a.toJacPt.toAff c.toJacPt.toAff) ∧
        CalleeSavedEq s t ∧ MemAgreeOn P s t) := by
  rintro t atT ⟨rfl,h0,h1,h2,h30,ma,mc⟩
  have fe := im.fe.callees good det fermat
  have dbl := ct_gej_double_as_callee hc good det im.codeGejDouble im.retGejDouble im.sitesDbl fe
  have mov := ct_gej_cmov_as_callee good det im.codeGejCmov im.retGejCmov im.blGjC7 im.blGjC11 im.blGjC15 fe.cmov
  exact ct_gej_add_contract hc good det im.codeGejAdd im.retGejAdd im.sitesAdd fe dbl mov
    t lr r x y a c P ca cc low away safe t atT
    ⟨rfl,gejAddBudget stack wr ra rc hr hx hy (by rw [h30]; exact mapped),h0,h1,h2,h30,ma,mc⟩

variable {α : Type} (M : AddMonoidLaw α) (embed : α → AffPt Fp)
  (hzero : embed M.zero = .inf) (hadd : ∀ a c, embed (M.add a c) = affAdd (embed a) (embed c))
include hzero hadd

theorem linkedGen (G : α) (hG : embed G = (ctGTableGeVal 1).toAffPt)
    (v : Limbs4) (P : BitVec 64 → Prop)
    (stack : ByteBudget E s (s.regs.SP_EL0 - 1200#64) 1200)
    (wr : PointWrite E s r 96) (data : TableData s (tableAddress b)) (sc : FE.FeReadAccess s k)
    (hr : DisjointRange r 96 (s.regs.SP_EL0 - 1200#64) 1200)
    (ht : DisjointRange (tableAddress b) (15*72) (s.regs.SP_EL0 - 1200#64) 1200)
    (hk : DisjointRange k 32 (s.regs.SP_EL0 - 1200#64) 1200)
    (mapped : ∃ w, E.code lr w)
    (low : ∀ q, P q → Untagged q)
    (away : ∀ q, P q → ¬ InRange r 96 q)
    (safe : ∀ q, P q → ¬ InStackScratch s.regs.SP_EL0 1200 q) :
    Contract E (Gen.CtEcmultGenBlocks.pcAt b 0) lr
      (fun t => t = s ∧ gprAt t 0 = r ∧ gprAt t 1 = k ∧ gprAt t 30 = lr ∧ FeMemAt t k v)
      (fun t => (∃ out : GejVal, GejMemAt t r out ∧ GejCanonical out ∧
        out.toJacPt.toAff = embed (smul M v.val G)) ∧ CalleeSavedEq s t ∧ MemAgreeOn P s t) := by
  rintro t atT ⟨rfl,h0,h1,h30,mem⟩
  have fe := im.fe.callees good det fermat
  exact ct_ecmult_gen_composed hc M embed hzero hadd G hG good det (tblPtr := (tableAddress b))
    im.codeEcmultGen im.retEcmultGen im.codeGejDouble im.retGejDouble im.codeTableSelect
    im.retTableSelect im.codeGeCmov im.retGeCmov im.codeGejAddGe im.retGejAddGe
    im.codeGejCmov im.retGejCmov im.sitesGen im.sitesDbl im.blTS21 im.blGeC7 im.blGeC11
    im.sitesAG im.blGjC7 im.blGjC11 im.blGjC15 fe fe.cmov t lr r k v P low away safe t atT
    ⟨rfl,ecmultGenBudget stack wr data sc (tableBinding good im.codeTableSelect) hr ht hk (genBranches good im.codeEcmultGen)
      (by rw [h30]; exact mapped),h0,h1,h30,mem⟩

theorem linkedMult (p : GeVal) (cp : GeCanonical p) (point : α) (hp : embed point = p.toAffPt)
    (v : Limbs4) (P : BitVec 64 → Prop)
    (stack : ByteBudget E s (s.regs.SP_EL0 - 1232#64) 1232)
    (wr : PointWrite E s r 96) (rd : PointRead s x 72) (sc : FE.FeReadAccess s k)
    (pn : ∀ j < 72, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) (x + BitVec.ofNat 64 j))
    (pa : Mem.Store.isAligned (x + 64#64) 8 = true)
    (hr : DisjointRange r 96 (s.regs.SP_EL0 - 1232#64) 1232)
    (hx : DisjointRange x 72 (s.regs.SP_EL0 - 1232#64) 1232)
    (hk : DisjointRange k 32 (s.regs.SP_EL0 - 1232#64) 1232)
    (mapped : ∃ w, E.code lr w)
    (low : ∀ q, P q → Untagged q)
    (away : ∀ q, P q → ¬ InRange r 96 q)
    (safe : ∀ q, P q → ¬ InStackScratch s.regs.SP_EL0 1232 q) :
    Contract E (Gen.CtEcmultBlocks.pcAt b 0) lr
      (fun t => t = s ∧ gprAt t 0 = r ∧ gprAt t 1 = x ∧ gprAt t 2 = k ∧ gprAt t 30 = lr ∧
        GeMemAt t x p ∧ FeMemAt t k v)
      (fun t => (∃ out : GejVal, GejMemAt t r out ∧ GejCanonical out ∧
        out.toJacPt.toAff = embed (smul M v.val point)) ∧ CalleeSavedEq s t ∧ MemAgreeOn P s t) := by
  rintro t atT ⟨rfl,h0,h1,h2,h30,mp,mv⟩
  have fe := im.fe.callees good det fermat
  exact ct_ecmult_composed hc M embed hzero hadd good det
    im.codeEcmult im.retEcmult im.codeGejDouble im.retGejDouble im.codeGejAddGe im.retGejAddGe
    im.codeGejCmov im.retGejCmov im.sitesEcm im.sitesDbl im.sitesAG im.blGjC7 im.blGjC11 im.blGjC15
    fe fe.cmov t lr r x k p v P cp point hp low away safe t atT
    ⟨rfl,ecmultBudget stack wr rd sc pn pa hr hx hk (multBranches good im.codeEcmult)
      (by rw [h30]; exact mapped),h0,h1,h2,h30,mp,mv⟩

end CertiFFI.Programs.Signer.Function.CTKernel.EC
end
