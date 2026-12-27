/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.GejCmov
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.GeCmov
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.GejToAffine
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.GejDouble
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.GejAdd
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.TableSelect
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.GejAddGe
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.EcmultGen
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.Ecmult

/-!
# Phase 2 EC End-to-End Call-Graph Composition Verification

Verifies in Lean that all 9 binary→math EC functional contracts compose directly
with zero type mismatches across the entire EC call DAG:
- `ct_gej_cmov_contract` → `GejCmovCalleeContract`
- `ct_ge_cmov_contract` → `GeCmovCalleeContract`
- `ct_gej_double_contract` → `GejDoubleCalleeContract`
- `ct_table_select_contract` → `TableSelectCalleeContract`
- `ct_gej_add_ge_contract` → `GejAddGeCalleeContract`
- End-to-end composed `ct_ecmult_gen_composed` and `ct_ecmult_composed`
  with all internal EC callees instantiated to their actual proved contracts
  (leaving only `FeCallees` and `FeCmovCalleeContract` as external callees).
- Caller `Pre` → callee `Pre` implication checks at every internal EC call site.

Standard 3 axioms only.
-/

open IsaWitness.Release.Export.KitMem (Untagged)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.EC

open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk
open CertiFFI.Card.Walk.Region
open CertiFFI.Card.Walk.OpStep
open CertiFFI.Math.Limbs4
open CertiFFI.Math.WeierstrassJac
open CertiFFI.Programs.Signer.Function.CTKernel.FE
open CertiFFI.Programs.Signer.Function.CTKernel.EC.Secp256k1Table
open KitMem

set_option autoImplicit false

/-! ## 1. Every Internal EC Contract Satisfies Its `FeCallees` Callee Interface -/

/-- `ct_gej_cmov_contract` directly inhabits `GejCmovCalleeContract`. -/
theorem ct_gej_cmov_as_callee {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base feCmovPC : BitVec 64} {feCmovStack : Nat}
    {feCmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (hCode : Gen.CtGejCmovBlocks.CodeAt E base)
    (hRetCode : E.code (Gen.CtGejCmovBlocks.pcAt base 19) 0xd65f03c0#32)
    (hBl7  : BlSite E (Gen.CtGejCmovBlocks.pcAt base 7) feCmovPC)
    (hBl11 : BlSite E (Gen.CtGejCmovBlocks.pcAt base 11) feCmovPC)
    (hBl15 : BlSite E (Gen.CtGejCmovBlocks.pcAt base 15) feCmovPC)
    (hFeCmov : FeCmovCalleeContract E feCmovPC feCmovStack feCmovPre) :
    GejCmovCalleeContract E (Gen.CtGejCmovBlocks.pcAt base 0) (48 + feCmovStack)
      (GejCmovPre E feCmovStack feCmovPre) :=
  ct_gej_cmov_contract good det hCode hRetCode hBl7 hBl11 hBl15 hFeCmov

/-- `ct_ge_cmov_contract` directly inhabits `GeCmovCalleeContract`. -/
theorem ct_ge_cmov_as_callee {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base feCmovPC : BitVec 64} {feCmovStack : Nat}
    {feCmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (hCode : Gen.CtGeCmovBlocks.CodeAt E base)
    (hRetCode : E.code (Gen.CtGeCmovBlocks.pcAt base 22) 0xd65f03c0#32)
    (hBl7  : BlSite E (Gen.CtGeCmovBlocks.pcAt base 7) feCmovPC)
    (hBl11 : BlSite E (Gen.CtGeCmovBlocks.pcAt base 11) feCmovPC)
    (hFeCmov : FeCmovCalleeContract E feCmovPC feCmovStack feCmovPre) :
    GeCmovCalleeContract E (Gen.CtGeCmovBlocks.pcAt base 0) (48 + feCmovStack)
      (GeCmovPre E feCmovStack feCmovPre) :=
  ct_ge_cmov_contract good det hCode hRetCode hBl7 hBl11 hFeCmov

/-- `ct_gej_double_contract` directly inhabits `GejDoubleCalleeContract`. -/
theorem ct_gej_double_as_callee {E : Env} [FL : FieldLaw Fp] (hc : FpCompat FL)
    (good : E.Safe) (det : CodeDet E.code)
    {base : BitVec 64} {addrs : FeAddrs} {stacks : FeStacks} {pres : FePres}
    (hCode : Gen.CtGejDoubleBlocks.CodeAt E base)
    (hRetCode : E.code (Gen.CtGejDoubleBlocks.pcAt base 93) 0xd65f03c0#32)
    (sites : GejDoubleSites E base addrs)
    (hFe : FeCallees E addrs stacks pres) :
    GejDoubleCalleeContract E (Gen.CtGejDoubleBlocks.pcAt base 0) (224 + gejDoubleFeStack stacks)
      (GejDoublePre E stacks pres) :=
  fun s0 retPC rPtr aPtr a P _hCA hUnt hR hScr =>
    ct_gej_double_contract hc good det hCode hRetCode sites hFe s0 retPC rPtr aPtr a P hUnt hR hScr

/-- `ct_table_select_contract` directly inhabits `TableSelectCalleeContract`. -/
theorem ct_table_select_as_callee {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base tblPtr geCmovPC : BitVec 64} {tbl : Nat → GeVal}
    {geCmovStack : Nat} {geCmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (hCode : Gen.CtTableSelectBlocks.CodeAt E base)
    (hRetCode : E.code (Gen.CtTableSelectBlocks.pcAt base 40) 0xd65f03c0#32)
    (bl21 : BlSite E (Gen.CtTableSelectBlocks.pcAt base 21) geCmovPC)
    (hCmov : GeCmovCalleeContract E geCmovPC geCmovStack geCmovPre) :
    TableSelectCalleeContract E (Gen.CtTableSelectBlocks.pcAt base 0) tbl (128 + geCmovStack)
      (TableSelectPre E base tblPtr tbl geCmovStack geCmovPre) :=
  ct_table_select_contract good det hCode hRetCode bl21 hCmov

/-- `ct_gej_add_ge_contract` directly inhabits `GejAddGeCalleeContract`. -/
theorem ct_gej_add_ge_as_callee {E : Env} [FL : FieldLaw Fp] (hc : FpCompat FL)
    (good : E.Safe) (det : CodeDet E.code)
    {base gejDoublePC gejCmovPC : BitVec 64}
    {addrs : FeAddrs} {stacks : FeStacks} {pres : FePres}
    {dblStack cmovStack : Nat} {dblPre cmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (hCode : Gen.CtGejAddGeBlocks.CodeAt E base)
    (hRetCode : E.code (Gen.CtGejAddGeBlocks.pcAt base 139) 0xd65f03c0#32)
    (sites : GejAddGeSites E base addrs gejDoublePC gejCmovPC)
    (hFe : FeCallees E addrs stacks pres)
    (hDbl : GejDoubleCalleeContract E gejDoublePC dblStack dblPre)
    (hCmov : GejCmovCalleeContract E gejCmovPC cmovStack cmovPre) :
    GejAddGeCalleeContract E (Gen.CtGejAddGeBlocks.pcAt base 0) (672 + gejAddGeCalleeStack stacks dblStack cmovStack)
      (GejAddGePre E stacks pres dblStack cmovStack dblPre cmovPre) :=
  ct_gej_add_ge_contract hc good det hCode hRetCode sites hFe hDbl hCmov

/-! ## 2. Caller `Pre` → Concrete Callee `Pre` Checks at Every Internal EC Call Site -/

theorem tableSelectPre_implies_geCmovPre {E : Env} {base tblPtr outPtr : BitVec 64}
    {tbl : Nat → GeVal} {feCmovStack : Nat} {feCmovPre : BitVec 64 → BitVec 64 → State → Prop}
    {s₀ s : State}
    (hPre : TableSelectPre E base tblPtr tbl (48 + feCmovStack) (GeCmovPre E feCmovStack feCmovPre) outPtr s₀)
    (hW : Walks (seeReset s₀) (seeReset s)) (hLR : ∃ w, E.code (gprAt s 30) w)
    (hSp : s.regs.SP_EL0 = s₀.regs.SP_EL0 - 128#64)
    (k : Nat) (hk : k < 15) :
    GeCmovPre E feCmovStack feCmovPre (s₀.regs.SP_EL0 - 120#64) (tblPtr + BitVec.ofNat 64 (72 * k)) s :=
  hPre.cmovPre s hW hLR hSp k hk

theorem gejAddPre_implies_callees {E : Env} {rPtr aPtr bPtr : BitVec 64}
    {stacks : FeStacks} {pres : FePres} {feCmovStack : Nat} {feCmovPre : BitVec 64 → BitVec 64 → State → Prop}
    {s₀ s : State}
    (hPre : GejAddPre E stacks pres (224 + gejDoubleFeStack stacks) (48 + feCmovStack)
      (GejDoublePre E stacks pres) (GejCmovPre E feCmovStack feCmovPre) rPtr aPtr bPtr s₀)
    (hW : Walks (seeReset s₀) (seeReset s)) (hLR : ∃ w, E.code (gprAt s 30) w)
    (hSp : s.regs.SP_EL0 = s₀.regs.SP_EL0 - 672#64) :
    GejDoublePre E stacks pres (addSlot s₀.regs.SP_EL0 0) aPtr s ∧
    GejCmovPre E feCmovStack feCmovPre (addSlot s₀.regs.SP_EL0 3) (addSlot s₀.regs.SP_EL0 0) s ∧
    GejCmovPre E feCmovStack feCmovPre (addSlot s₀.regs.SP_EL0 3) bPtr s ∧
    GejCmovPre E feCmovStack feCmovPre (addSlot s₀.regs.SP_EL0 3) aPtr s :=
  (hPre.fePre s hW hLR hSp).2.2.2

theorem gejAddGePre_implies_callees {E : Env} {rPtr aPtr bPtr : BitVec 64}
    {stacks : FeStacks} {pres : FePres} {feCmovStack : Nat} {feCmovPre : BitVec 64 → BitVec 64 → State → Prop}
    {s₀ s : State}
    (hPre : GejAddGePre E stacks pres (224 + gejDoubleFeStack stacks) (48 + feCmovStack)
      (GejDoublePre E stacks pres) (GejCmovPre E feCmovStack feCmovPre) rPtr aPtr bPtr s₀)
    (hW : Walks (seeReset s₀) (seeReset s)) (hLR : ∃ w, E.code (gprAt s 30) w)
    (hSp : s.regs.SP_EL0 = s₀.regs.SP_EL0 - 672#64) :
    GejDoublePre E stacks pres (addGeSlot s₀.regs.SP_EL0 3) aPtr s ∧
    GejCmovPre E feCmovStack feCmovPre (addGeSlot s₀.regs.SP_EL0 6) (addGeSlot s₀.regs.SP_EL0 3) s ∧
    GejCmovPre E feCmovStack feCmovPre (addGeSlot s₀.regs.SP_EL0 6) (addGeSlot s₀.regs.SP_EL0 0) s ∧
    GejCmovPre E feCmovStack feCmovPre (addGeSlot s₀.regs.SP_EL0 6) aPtr s :=
  (hPre.fePre s hW hLR hSp).2.2.2

theorem ecmultGenPre_implies_callees {E : Env} {genBase tsBase tblPtr rPtr kPtr : BitVec 64}
    {stacks : FeStacks} {pres : FePres} {feCmovStack : Nat} {feCmovPre : BitVec 64 → BitVec 64 → State → Prop}
    {s₀ s : State}
    (hPre : EcmultGenPre E genBase
      (224 + gejDoubleFeStack stacks)
      (128 + (48 + feCmovStack))
      (672 + gejAddGeCalleeStack stacks (224 + gejDoubleFeStack stacks) (48 + feCmovStack))
      (GejDoublePre E stacks pres)
      (TableSelectPre E tsBase tblPtr ctGTableGeVal (48 + feCmovStack) (GeCmovPre E feCmovStack feCmovPre))
      (GejAddGePre E stacks pres (224 + gejDoubleFeStack stacks) (48 + feCmovStack)
        (GejDoublePre E stacks pres) (GejCmovPre E feCmovStack feCmovPre))
      rPtr kPtr s₀)
    (hW : Walks (seeReset s₀) (seeReset s)) (hLR : ∃ w, E.code (gprAt s 30) w)
    (hSp : s.regs.SP_EL0 = s₀.regs.SP_EL0 - 224#64)
    (hMem : MemAgreeOn (fun q => Untagged q ∧ ¬ InStackScratch s₀.regs.SP_EL0 (224 + ecmultGenCalleeStack (224 + gejDoubleFeStack stacks)
        (128 + (48 + feCmovStack))
        (672 + gejAddGeCalleeStack stacks (224 + gejDoubleFeStack stacks) (48 + feCmovStack))) q) s₀ s) :
    GejDoublePre E stacks pres (s₀.regs.SP_EL0 - 144#64) (s₀.regs.SP_EL0 - 144#64) s ∧
    TableSelectPre E tsBase tblPtr ctGTableGeVal (48 + feCmovStack) (GeCmovPre E feCmovStack feCmovPre) (s₀.regs.SP_EL0 - 216#64) s ∧
    GejAddGePre E stacks pres (224 + gejDoubleFeStack stacks) (48 + feCmovStack)
      (GejDoublePre E stacks pres) (GejCmovPre E feCmovStack feCmovPre)
      (s₀.regs.SP_EL0 - 144#64) (s₀.regs.SP_EL0 - 144#64) (s₀.regs.SP_EL0 - 216#64) s :=
  let h := hPre.calleePre s hW hLR hSp
  ⟨h.1, h.2.1 hMem, h.2.2⟩

theorem ecmultPre_implies_callees {E : Env} {ecmBase rPtr pPtr kPtr : BitVec 64}
    {stacks : FeStacks} {pres : FePres} {feCmovStack : Nat} {feCmovPre : BitVec 64 → BitVec 64 → State → Prop}
    {s₀ s : State}
    (hPre : EcmultPre E ecmBase
      (224 + gejDoubleFeStack stacks)
      (672 + gejAddGeCalleeStack stacks (224 + gejDoubleFeStack stacks) (48 + feCmovStack))
      (48 + feCmovStack)
      (GejDoublePre E stacks pres)
      (GejAddGePre E stacks pres (224 + gejDoubleFeStack stacks) (48 + feCmovStack)
        (GejDoublePre E stacks pres) (GejCmovPre E feCmovStack feCmovPre))
      (GejCmovPre E feCmovStack feCmovPre)
      rPtr pPtr kPtr s₀)
    (hW : Walks (seeReset s₀) (seeReset s)) (hLR : ∃ w, E.code (gprAt s 30) w)
    (hSp : s.regs.SP_EL0 = s₀.regs.SP_EL0 - 256#64) :
    GejDoublePre E stacks pres (s₀.regs.SP_EL0 - 160#64) (s₀.regs.SP_EL0 - 160#64) s ∧
    GejAddGePre E stacks pres (224 + gejDoubleFeStack stacks) (48 + feCmovStack)
      (GejDoublePre E stacks pres) (GejCmovPre E feCmovStack feCmovPre)
      (s₀.regs.SP_EL0 - 256#64) (s₀.regs.SP_EL0 - 160#64) pPtr s ∧
    GejCmovPre E feCmovStack feCmovPre (s₀.regs.SP_EL0 - 160#64) (s₀.regs.SP_EL0 - 256#64) s :=
  hPre.calleePre s hW hLR hSp

/-! ## 3. End-to-End Composed Top-Level EC Theorems (Zero Abstract EC Callees) -/

/-- End-to-end composed `ct_ecmult_gen` with all internal EC callees (`ct_gej_double`,
`ct_table_select`, `ct_ge_cmov`, `ct_gej_add_ge`, `ct_gej_cmov`) instantiated to their
actual proved binary→math contracts. Only `FeCallees` and `FeCmovCalleeContract` remain. -/
theorem ct_ecmult_gen_composed {E : Env} [FL : FieldLaw Fp] (hc : FpCompat FL)
    {α : Type} (M : AddMonoidLaw α) (embed : α → AffPt Fp) (hzero : embed M.zero = .inf) (hadd : ∀ a b, embed (M.add a b) = affAdd (embed a) (embed b))
    (G : α) (hG : embed G = (ctGTableGeVal 1).toAffPt)
    (good : E.Safe) (det : CodeDet E.code)
    {genBase dblBase tsBase tblPtr geCmovBase addGeBase gejCmovBase feCmovPC : BitVec 64}
    {addrs : FeAddrs} {stacks : FeStacks} {pres : FePres}
    {feCmovStack : Nat} {feCmovPre : BitVec 64 → BitVec 64 → State → Prop}
    -- CodeAt + ret pins for all 6 functions in ct_ecmult_gen's call DAG
    (hCodeGen : Gen.CtEcmultGenBlocks.CodeAt E genBase)
    (hRetGen  : E.code (Gen.CtEcmultGenBlocks.pcAt genBase 130) 0xd65f03c0#32)
    (hCodeDbl : Gen.CtGejDoubleBlocks.CodeAt E dblBase)
    (hRetDbl  : E.code (Gen.CtGejDoubleBlocks.pcAt dblBase 93) 0xd65f03c0#32)
    (hCodeTS  : Gen.CtTableSelectBlocks.CodeAt E tsBase)
    (hRetTS   : E.code (Gen.CtTableSelectBlocks.pcAt tsBase 40) 0xd65f03c0#32)
    (hCodeGeC : Gen.CtGeCmovBlocks.CodeAt E geCmovBase)
    (hRetGeC  : E.code (Gen.CtGeCmovBlocks.pcAt geCmovBase 22) 0xd65f03c0#32)
    (hCodeAG  : Gen.CtGejAddGeBlocks.CodeAt E addGeBase)
    (hRetAG   : E.code (Gen.CtGejAddGeBlocks.pcAt addGeBase 139) 0xd65f03c0#32)
    (hCodeGjC : Gen.CtGejCmovBlocks.CodeAt E gejCmovBase)
    (hRetGjC  : E.code (Gen.CtGejCmovBlocks.pcAt gejCmovBase 19) 0xd65f03c0#32)
    -- Linked BL call sites
    (sitesGen : EcmultGenSites E genBase
      (Gen.CtGejDoubleBlocks.pcAt dblBase 0)
      (Gen.CtTableSelectBlocks.pcAt tsBase 0)
      (Gen.CtGejAddGeBlocks.pcAt addGeBase 0))
    (sitesDbl : GejDoubleSites E dblBase addrs)
    (blTS21   : BlSite E (Gen.CtTableSelectBlocks.pcAt tsBase 21) (Gen.CtGeCmovBlocks.pcAt geCmovBase 0))
    (blGeC7   : BlSite E (Gen.CtGeCmovBlocks.pcAt geCmovBase 7) feCmovPC)
    (blGeC11  : BlSite E (Gen.CtGeCmovBlocks.pcAt geCmovBase 11) feCmovPC)
    (sitesAG  : GejAddGeSites E addGeBase addrs
      (Gen.CtGejDoubleBlocks.pcAt dblBase 0)
      (Gen.CtGejCmovBlocks.pcAt gejCmovBase 0))
    (blGjC7   : BlSite E (Gen.CtGejCmovBlocks.pcAt gejCmovBase 7) feCmovPC)
    (blGjC11  : BlSite E (Gen.CtGejCmovBlocks.pcAt gejCmovBase 11) feCmovPC)
    (blGjC15  : BlSite E (Gen.CtGejCmovBlocks.pcAt gejCmovBase 15) feCmovPC)
    -- External FE callees only
    (hFe     : FeCallees E addrs stacks pres)
    (hFeCmov : FeCmovCalleeContract E feCmovPC feCmovStack feCmovPre) :
    let dblStack   := 224 + gejDoubleFeStack stacks
    let cmovStack  := 48 + feCmovStack
    let tsStack    := 128 + cmovStack
    let addGeStack := 672 + gejAddGeCalleeStack stacks dblStack cmovStack
    let dblPre     := GejDoublePre E stacks pres
    let geCmovPre  := GeCmovPre E feCmovStack feCmovPre
    let gejCmovPre := GejCmovPre E feCmovStack feCmovPre
    let tsPre      := TableSelectPre E tsBase tblPtr ctGTableGeVal cmovStack geCmovPre
    let addGePre   := GejAddGePre E stacks pres dblStack cmovStack dblPre gejCmovPre
    ∀ (s₀ : State) (retPC rPtr kPtr : BitVec 64) (k : Limbs4) (P : BitVec 64 → Prop),
      (∀ va, P va → Untagged va) →
      (∀ va, P va → ¬ InRange rPtr 96 va) →
      (∀ va, P va → ¬ InStackScratch s₀.regs.SP_EL0 (224 + ecmultGenCalleeStack dblStack tsStack addGeStack) va) →
      Contract E (Gen.CtEcmultGenBlocks.pcAt genBase 0) retPC
        (fun s =>
          s = s₀ ∧
          EcmultGenPre E genBase dblStack tsStack addGeStack dblPre tsPre addGePre rPtr kPtr s ∧
          gprAt s 0 = rPtr ∧ gprAt s 1 = kPtr ∧ gprAt s 30 = retPC ∧
          FeMemAt s kPtr k)
        (fun t =>
          (∃ out : GejVal,
            GejMemAt t rPtr out ∧
            GejCanonical out ∧
            out.toJacPt.toAff = embed (smul M k.val G)) ∧
          CalleeSavedEq s₀ t ∧
          MemAgreeOn P s₀ t) :=
  let hDbl  := ct_gej_double_as_callee hc good det hCodeDbl hRetDbl sitesDbl hFe
  let hGeC  := ct_ge_cmov_as_callee good det hCodeGeC hRetGeC blGeC7 blGeC11 hFeCmov
  let hTS   := ct_table_select_as_callee good det hCodeTS hRetTS blTS21 hGeC
  let hGjC  := ct_gej_cmov_as_callee good det hCodeGjC hRetGjC blGjC7 blGjC11 blGjC15 hFeCmov
  let hAG   := ct_gej_add_ge_as_callee hc good det hCodeAG hRetAG sitesAG hFe hDbl hGjC
  ct_ecmult_gen_contract hc M embed hzero hadd G hG good det hCodeGen hRetGen sitesGen hDbl hTS hAG

/-- End-to-end composed `ct_ecmult` with all internal EC callees (`ct_gej_double`,
`ct_gej_add_ge`, `ct_gej_cmov`) instantiated to their actual proved binary→math contracts.
Only `FeCallees` and `FeCmovCalleeContract` remain. -/
theorem ct_ecmult_composed {E : Env} [FL : FieldLaw Fp] (hc : FpCompat FL)
    {α : Type} (M : AddMonoidLaw α) (embed : α → AffPt Fp) (hzero : embed M.zero = .inf) (hadd : ∀ a b, embed (M.add a b) = affAdd (embed a) (embed b))
    (good : E.Safe) (det : CodeDet E.code)
    {ecmBase dblBase addGeBase gejCmovBase feCmovPC : BitVec 64}
    {addrs : FeAddrs} {stacks : FeStacks} {pres : FePres}
    {feCmovStack : Nat} {feCmovPre : BitVec 64 → BitVec 64 → State → Prop}
    -- CodeAt + ret pins for all 4 functions in ct_ecmult's call DAG
    (hCodeEcm : Gen.CtEcmultBlocks.CodeAt E ecmBase)
    (hRetEcm  : E.code (Gen.CtEcmultBlocks.pcAt ecmBase 101) 0xd65f03c0#32)
    (hCodeDbl : Gen.CtGejDoubleBlocks.CodeAt E dblBase)
    (hRetDbl  : E.code (Gen.CtGejDoubleBlocks.pcAt dblBase 93) 0xd65f03c0#32)
    (hCodeAG  : Gen.CtGejAddGeBlocks.CodeAt E addGeBase)
    (hRetAG   : E.code (Gen.CtGejAddGeBlocks.pcAt addGeBase 139) 0xd65f03c0#32)
    (hCodeGjC : Gen.CtGejCmovBlocks.CodeAt E gejCmovBase)
    (hRetGjC  : E.code (Gen.CtGejCmovBlocks.pcAt gejCmovBase 19) 0xd65f03c0#32)
    -- Linked BL call sites
    (sitesEcm : EcmultSites E ecmBase
      (Gen.CtGejDoubleBlocks.pcAt dblBase 0)
      (Gen.CtGejAddGeBlocks.pcAt addGeBase 0)
      (Gen.CtGejCmovBlocks.pcAt gejCmovBase 0))
    (sitesDbl : GejDoubleSites E dblBase addrs)
    (sitesAG  : GejAddGeSites E addGeBase addrs
      (Gen.CtGejDoubleBlocks.pcAt dblBase 0)
      (Gen.CtGejCmovBlocks.pcAt gejCmovBase 0))
    (blGjC7   : BlSite E (Gen.CtGejCmovBlocks.pcAt gejCmovBase 7) feCmovPC)
    (blGjC11  : BlSite E (Gen.CtGejCmovBlocks.pcAt gejCmovBase 11) feCmovPC)
    (blGjC15  : BlSite E (Gen.CtGejCmovBlocks.pcAt gejCmovBase 15) feCmovPC)
    -- External FE callees only
    (hFe     : FeCallees E addrs stacks pres)
    (hFeCmov : FeCmovCalleeContract E feCmovPC feCmovStack feCmovPre) :
    let dblStack   := 224 + gejDoubleFeStack stacks
    let cmovStack  := 48 + feCmovStack
    let addGeStack := 672 + gejAddGeCalleeStack stacks dblStack cmovStack
    let dblPre     := GejDoublePre E stacks pres
    let gejCmovPre := GejCmovPre E feCmovStack feCmovPre
    let addGePre   := GejAddGePre E stacks pres dblStack cmovStack dblPre gejCmovPre
    ∀ (s₀ : State) (retPC rPtr pPtr kPtr : BitVec 64) (p : GeVal) (k : Limbs4) (P : BitVec 64 → Prop),
      GeCanonical p → ∀ point : α, embed point = p.toAffPt →
      (∀ va, P va → Untagged va) →
      (∀ va, P va → ¬ InRange rPtr 96 va) →
      (∀ va, P va → ¬ InStackScratch s₀.regs.SP_EL0 (256 + ecmultCalleeStack dblStack addGeStack cmovStack) va) →
      Contract E (Gen.CtEcmultBlocks.pcAt ecmBase 0) retPC
        (fun s =>
          s = s₀ ∧
          EcmultPre E ecmBase dblStack addGeStack cmovStack dblPre addGePre gejCmovPre rPtr pPtr kPtr s ∧
          gprAt s 0 = rPtr ∧ gprAt s 1 = pPtr ∧ gprAt s 2 = kPtr ∧ gprAt s 30 = retPC ∧
          GeMemAt s pPtr p ∧ FeMemAt s kPtr k)
        (fun t =>
          (∃ out : GejVal,
            GejMemAt t rPtr out ∧
            GejCanonical out ∧
            out.toJacPt.toAff = embed (smul M k.val point)) ∧
          CalleeSavedEq s₀ t ∧
          MemAgreeOn P s₀ t) :=
  let hDbl := ct_gej_double_as_callee hc good det hCodeDbl hRetDbl sitesDbl hFe
  let hGjC := ct_gej_cmov_as_callee good det hCodeGjC hRetGjC blGjC7 blGjC11 blGjC15 hFeCmov
  let hAG  := ct_gej_add_ge_as_callee hc good det hCodeAG hRetAG sitesAG hFe hDbl hGjC
  ct_ecmult_contract hc M embed hzero hadd good det hCodeEcm hRetEcm sitesEcm hDbl hAG hGjC

end CertiFFI.Programs.Signer.Function.CTKernel.EC
end
