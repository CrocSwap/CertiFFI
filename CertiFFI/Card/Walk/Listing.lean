/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunSimdSteps
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CodeImageDefs
public import IsaWitness.Release.Export.TwoRunSimdBank
public import CertiFFI.Card.Walk.VecOp
public import CertiFFI.Card.Walk.Branch
public import CertiFFI.Card.Walk.Mrs
public import CertiFFI.Card.Walk.Csel
public import CertiFFI.Card.Walk.PairStore
public import CertiFFI.Card.Walk.Read

open IsaWitness.Std.Cycle (plainForm)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.Listing
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Forms.Impl.Forms
open IsaWitness.Forms.System.Missing11
set_option autoImplicit false
set_option maxRecDepth 20000

inductive MoreOp where
  | prfmImm : LoadStore.PrfmImm.Fields → MoreOp
  | prfmReg : LoadStore.PrfmReg.Fields → MoreOp
  | umsubl : MultiplySubLong.Umsubl.Fields → MoreOp
  | ldrsbPre : LoadStore.LdrsbImmPre.Fields → MoreOp
  | ldrshPre : LoadStore.LdrshImmPre.Fields → MoreOp
  | ldrswPre : LoadStore.LdrswImmPre.Fields → MoreOp
  | ldpswOffset : LoadStore.LdpswOffset.Fields → MoreOp
  | ldpswPre : LoadStore.LdpswPre.Fields → MoreOp
  | ldpswPost : LoadStore.LdpswPost.Fields → MoreOp
  | ldar : LoadStore.Ordered.LDAR.Fields → MoreOp
  | ldarb : LoadStore.Ordered.LDARB.Fields → MoreOp
  | ldarh : LoadStore.Ordered.LDARH.Fields → MoreOp
  | stlr : LoadStore.Ordered.STLR.Fields → MoreOp
  | stlrb : LoadStore.Ordered.STLRB.Fields → MoreOp
  | stlrh : LoadStore.Ordered.STLRH.Fields → MoreOp
  | ldapr : LoadStore.Ordered.LDAPR.Fields → MoreOp
  | dmb : IsaWitness.Forms.Impl.Forms.System.Dmb.Fields → MoreOp
  | isb : IsaWitness.Forms.Impl.Forms.System.Isb.Fields → MoreOp
  | brk : IsaWitness.Forms.Impl.Forms.System.Brk.Fields → MoreOp
  | ld1 : SimdStructure.Ld1.Fields → MoreOp
  | ld1MultiplePost : SimdStructure.Ld1MultiplePost.Fields → MoreOp
  | ld1Lane : SimdStructure.Ld1Lane.Fields → MoreOp
  | ld1LanePost : SimdStructure.Ld1LanePost.Fields → MoreOp
  | ld1R : SimdStructure.Ld1Lane.Fields → MoreOp
  | ld1RPost : SimdStructure.Ld1LanePost.Fields → MoreOp
  | ld2 : SimdStructure.Ld2.Fields → MoreOp
  | ld2MultiplePost : SimdStructure.Ld2MultiplePost.Fields → MoreOp
  | ld2Lane : SimdStructure.Ld2Lane.Fields → MoreOp
  | ld2LanePost : SimdStructure.Ld2LanePost.Fields → MoreOp
  | ld2R : SimdStructure.Ld2Lane.Fields → MoreOp
  | ld2RPost : SimdStructure.Ld2LanePost.Fields → MoreOp
  | ld3 : SimdStructure.Ld3.Fields → MoreOp
  | ld3MultiplePost : SimdStructure.Ld3MultiplePost.Fields → MoreOp
  | ld3Lane : SimdStructure.Ld3Lane.Fields → MoreOp
  | ld3LanePost : SimdStructure.Ld3LanePost.Fields → MoreOp
  | ld3R : SimdStructure.Ld3Lane.Fields → MoreOp
  | ld3RPost : SimdStructure.Ld3LanePost.Fields → MoreOp
  | ld4 : SimdStructure.Ld4.Fields → MoreOp
  | ld4MultiplePost : SimdStructure.Ld4MultiplePost.Fields → MoreOp
  | ld4Lane : SimdStructure.Ld4Lane.Fields → MoreOp
  | ld4LanePost : SimdStructure.Ld4LanePost.Fields → MoreOp
  | ld4R : SimdStructure.Ld4Lane.Fields → MoreOp
  | ld4RPost : SimdStructure.Ld4LanePost.Fields → MoreOp
  | st1 : SimdStructure.St1.Fields → MoreOp
  | st1MultiplePost : SimdStructure.St1MultiplePost.Fields → MoreOp
  | st1Lane : SimdStructure.St1Lane.Fields → MoreOp
  | st1LanePost : SimdStructure.St1LanePost.Fields → MoreOp
  | st2 : SimdStructure.St2.Fields → MoreOp
  | st2MultiplePost : SimdStructure.St2MultiplePost.Fields → MoreOp
  | st2Lane : SimdStructure.St2Lane.Fields → MoreOp
  | st2LanePost : SimdStructure.St2LanePost.Fields → MoreOp
  | st3 : SimdStructure.St3.Fields → MoreOp
  | st3MultiplePost : SimdStructure.St3MultiplePost.Fields → MoreOp
  | st3Lane : SimdStructure.St3Lane.Fields → MoreOp
  | st3LanePost : SimdStructure.St3LanePost.Fields → MoreOp
  | st4 : SimdStructure.St4.Fields → MoreOp
  | st4MultiplePost : SimdStructure.St4MultiplePost.Fields → MoreOp
  | st4Lane : SimdStructure.St4Lane.Fields → MoreOp
  | st4LanePost : SimdStructure.St4LanePost.Fields → MoreOp

def MoreOp.form : MoreOp → Form
  | .prfmImm _ => LoadStore.PrfmImm.form
  | .prfmReg _ => LoadStore.PrfmReg.form
  | .umsubl _ => MultiplySubLong.Umsubl.form
  | .ldrsbPre _ => LoadStore.LdrsbImmPre.form
  | .ldrshPre _ => LoadStore.LdrshImmPre.form
  | .ldrswPre _ => LoadStore.LdrswImmPre.form
  | .ldpswOffset _ => LoadStore.LdpswOffset.form
  | .ldpswPre _ => LoadStore.LdpswPre.form
  | .ldpswPost _ => LoadStore.LdpswPost.form
  | .ldar _ => LoadStore.Ordered.LDAR.form
  | .ldarb _ => LoadStore.Ordered.LDARB.form
  | .ldarh _ => LoadStore.Ordered.LDARH.form
  | .stlr _ => LoadStore.Ordered.STLR.form
  | .stlrb _ => LoadStore.Ordered.STLRB.form
  | .stlrh _ => LoadStore.Ordered.STLRH.form
  | .ldapr _ => LoadStore.Ordered.LDAPR.form
  | .dmb _ => IsaWitness.Forms.Impl.Forms.System.Dmb.form
  | .isb _ => IsaWitness.Forms.Impl.Forms.System.Isb.form
  | .brk _ => IsaWitness.Forms.Impl.Forms.System.Brk.form
  | .ld1 _ => SimdStructure.Ld1.form
  | .ld1MultiplePost _ => SimdStructure.Ld1MultiplePost.form
  | .ld1Lane _ => SimdStructure.Ld1Lane.form
  | .ld1LanePost _ => SimdStructure.Ld1LanePost.form
  | .ld1R _ => SimdStructure.Ld1Lane.form
  | .ld1RPost _ => SimdStructure.Ld1LanePost.form
  | .ld2 _ => SimdStructure.Ld2.form
  | .ld2MultiplePost _ => SimdStructure.Ld2MultiplePost.form
  | .ld2Lane _ => SimdStructure.Ld2Lane.form
  | .ld2LanePost _ => SimdStructure.Ld2LanePost.form
  | .ld2R _ => SimdStructure.Ld2Lane.form
  | .ld2RPost _ => SimdStructure.Ld2LanePost.form
  | .ld3 _ => SimdStructure.Ld3.form
  | .ld3MultiplePost _ => SimdStructure.Ld3MultiplePost.form
  | .ld3Lane _ => SimdStructure.Ld3Lane.form
  | .ld3LanePost _ => SimdStructure.Ld3LanePost.form
  | .ld3R _ => SimdStructure.Ld3Lane.form
  | .ld3RPost _ => SimdStructure.Ld3LanePost.form
  | .ld4 _ => SimdStructure.Ld4.form
  | .ld4MultiplePost _ => SimdStructure.Ld4MultiplePost.form
  | .ld4Lane _ => SimdStructure.Ld4Lane.form
  | .ld4LanePost _ => SimdStructure.Ld4LanePost.form
  | .ld4R _ => SimdStructure.Ld4Lane.form
  | .ld4RPost _ => SimdStructure.Ld4LanePost.form
  | .st1 _ => SimdStructure.St1.form
  | .st1MultiplePost _ => SimdStructure.St1MultiplePost.form
  | .st1Lane _ => SimdStructure.St1Lane.form
  | .st1LanePost _ => SimdStructure.St1LanePost.form
  | .st2 _ => SimdStructure.St2.form
  | .st2MultiplePost _ => SimdStructure.St2MultiplePost.form
  | .st2Lane _ => SimdStructure.St2Lane.form
  | .st2LanePost _ => SimdStructure.St2LanePost.form
  | .st3 _ => SimdStructure.St3.form
  | .st3MultiplePost _ => SimdStructure.St3MultiplePost.form
  | .st3Lane _ => SimdStructure.St3Lane.form
  | .st3LanePost _ => SimdStructure.St3LanePost.form
  | .st4 _ => SimdStructure.St4.form
  | .st4MultiplePost _ => SimdStructure.St4MultiplePost.form
  | .st4Lane _ => SimdStructure.St4Lane.form
  | .st4LanePost _ => SimdStructure.St4LanePost.form

def MoreOp.encode : MoreOp → BitVec 32
  | .prfmImm x => LoadStore.PrfmImm.encode x
  | .prfmReg x => LoadStore.PrfmReg.encode x
  | .umsubl x => MultiplySubLong.Umsubl.encode x
  | .ldrsbPre x => LoadStore.LdrsbImmPre.encode x
  | .ldrshPre x => LoadStore.LdrshImmPre.encode x
  | .ldrswPre x => LoadStore.LdrswImmPre.encode x
  | .ldpswOffset x => LoadStore.LdpswOffset.encode x
  | .ldpswPre x => LoadStore.LdpswPre.encode x
  | .ldpswPost x => LoadStore.LdpswPost.encode x
  | .ldar x => LoadStore.Ordered.LDAR.encode x
  | .ldarb x => LoadStore.Ordered.LDARB.encode x
  | .ldarh x => LoadStore.Ordered.LDARH.encode x
  | .stlr x => LoadStore.Ordered.STLR.encode x
  | .stlrb x => LoadStore.Ordered.STLRB.encode x
  | .stlrh x => LoadStore.Ordered.STLRH.encode x
  | .ldapr x => LoadStore.Ordered.LDAPR.encode x
  | .dmb x => IsaWitness.Forms.Impl.Forms.System.Dmb.encode x
  | .isb x => IsaWitness.Forms.Impl.Forms.System.Isb.encode x
  | .brk x => IsaWitness.Forms.Impl.Forms.System.Brk.encode x
  | .ld1 x => SimdStructure.Ld1.encode x
  | .ld1MultiplePost x => SimdStructure.Ld1MultiplePost.encode x
  | .ld1Lane x => SimdStructure.Ld1Lane.encode x
  | .ld1LanePost x => SimdStructure.Ld1LanePost.encode x
  | .ld1R x => SimdStructure.Ld1Lane.encode x
  | .ld1RPost x => SimdStructure.Ld1LanePost.encode x
  | .ld2 x => SimdStructure.Ld2.encode x
  | .ld2MultiplePost x => SimdStructure.Ld2MultiplePost.encode x
  | .ld2Lane x => SimdStructure.Ld2Lane.encode x
  | .ld2LanePost x => SimdStructure.Ld2LanePost.encode x
  | .ld2R x => SimdStructure.Ld2Lane.encode x
  | .ld2RPost x => SimdStructure.Ld2LanePost.encode x
  | .ld3 x => SimdStructure.Ld3.encode x
  | .ld3MultiplePost x => SimdStructure.Ld3MultiplePost.encode x
  | .ld3Lane x => SimdStructure.Ld3Lane.encode x
  | .ld3LanePost x => SimdStructure.Ld3LanePost.encode x
  | .ld3R x => SimdStructure.Ld3Lane.encode x
  | .ld3RPost x => SimdStructure.Ld3LanePost.encode x
  | .ld4 x => SimdStructure.Ld4.encode x
  | .ld4MultiplePost x => SimdStructure.Ld4MultiplePost.encode x
  | .ld4Lane x => SimdStructure.Ld4Lane.encode x
  | .ld4LanePost x => SimdStructure.Ld4LanePost.encode x
  | .ld4R x => SimdStructure.Ld4Lane.encode x
  | .ld4RPost x => SimdStructure.Ld4LanePost.encode x
  | .st1 x => SimdStructure.St1.encode x
  | .st1MultiplePost x => SimdStructure.St1MultiplePost.encode x
  | .st1Lane x => SimdStructure.St1Lane.encode x
  | .st1LanePost x => SimdStructure.St1LanePost.encode x
  | .st2 x => SimdStructure.St2.encode x
  | .st2MultiplePost x => SimdStructure.St2MultiplePost.encode x
  | .st2Lane x => SimdStructure.St2Lane.encode x
  | .st2LanePost x => SimdStructure.St2LanePost.encode x
  | .st3 x => SimdStructure.St3.encode x
  | .st3MultiplePost x => SimdStructure.St3MultiplePost.encode x
  | .st3Lane x => SimdStructure.St3Lane.encode x
  | .st3LanePost x => SimdStructure.St3LanePost.encode x
  | .st4 x => SimdStructure.St4.encode x
  | .st4MultiplePost x => SimdStructure.St4MultiplePost.encode x
  | .st4Lane x => SimdStructure.St4Lane.encode x
  | .st4LanePost x => SimdStructure.St4LanePost.encode x

def MoreOp.align : MoreOp → Nat
  | .prfmImm _ => 1
  | .prfmReg _ => 1
  | .umsubl _ => 1
  | .ldrsbPre _ => 1
  | .ldrshPre _ => 2
  | .ldrswPre _ => 4
  | .ldpswOffset _ => 4
  | .ldpswPre _ => 4
  | .ldpswPost _ => 4
  | .ldar x => IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.Ordered.LDAR.dsz x)
  | .ldarb _ => 1
  | .ldarh _ => 2
  | .stlr x => IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.Ordered.STLR.dsz x)
  | .stlrb _ => 1
  | .stlrh _ => 2
  | .ldapr x => IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.Ordered.LDAPR.dsz x)
  | .dmb _ => 1
  | .isb _ => 1
  | .brk _ => 1
  | .ld1 _ => 1
  | .ld1MultiplePost _ => 1
  | .ld1Lane _ => 1
  | .ld1LanePost _ => 1
  | .ld1R _ => 1
  | .ld1RPost _ => 1
  | .ld2 _ => 1
  | .ld2MultiplePost _ => 1
  | .ld2Lane _ => 1
  | .ld2LanePost _ => 1
  | .ld2R _ => 1
  | .ld2RPost _ => 1
  | .ld3 _ => 1
  | .ld3MultiplePost _ => 1
  | .ld3Lane _ => 1
  | .ld3LanePost _ => 1
  | .ld3R _ => 1
  | .ld3RPost _ => 1
  | .ld4 _ => 1
  | .ld4MultiplePost _ => 1
  | .ld4Lane _ => 1
  | .ld4LanePost _ => 1
  | .ld4R _ => 1
  | .ld4RPost _ => 1
  | .st1 _ => 1
  | .st1MultiplePost _ => 1
  | .st1Lane _ => 1
  | .st1LanePost _ => 1
  | .st2 _ => 1
  | .st2MultiplePost _ => 1
  | .st2Lane _ => 1
  | .st2LanePost _ => 1
  | .st3 _ => 1
  | .st3MultiplePost _ => 1
  | .st3Lane _ => 1
  | .st3LanePost _ => 1
  | .st4 _ => 1
  | .st4MultiplePost _ => 1
  | .st4Lane _ => 1
  | .st4LanePost _ => 1

/-- A typed hint for the walker. Each case carries the actual form's operands. -/
inductive Op where
  | ldp : LoadStore.LdpOffset.Fields → Op
  | ldpPost : LoadStore.LdpPost.Fields → Op
  | stp : LoadStore.StpOffset.Fields → Op
  | stpPre : LoadStore.StpPre.Fields → Op
  | orn : LogicalShift.Orn.Fields → Op
  | bic : LogicalShift.Bic.Fields → Op
  | andShift : LogicalShift.And.Fields → Op
  | orr : LogicalShift.Orr.Fields → Op
  | subShift : AddSubShift.Fields → Op
  | subsShift : AddSubShift.Fields → Op
  | addShift : AddSubShift.Fields → Op
  | ubfm : MaskImmediate.Fields → Op
  | andsImm : MaskImmediate.Fields → Op
  | andImm : MaskImmediate.Fields → Op
  | ret : Branch.RET.Fields → Op
  | condBranch : Branch.BCond.Fields → Op
  | strU : LoadStore.StrImmU.Fields → Op
  | ldrU : LoadStore.LdrImmU.Fields → Op
  | ldrhU : LoadStore.LdrhImmU.Fields → Op
  | strhU : LoadStore.StrhImmU.Fields → Op
  | ldrbU : LoadStore.LdrbImmU.Fields → Op
  | strbU : LoadStore.StrbImmU.Fields → Op
  | ldrbPost : LoadStore.LdrbImmPost.Fields → Op
  | ldrhPost : LoadStore.LdrhImmPost.Fields → Op
  | ldrsbPost : LoadStore.LdrsbImmPost.Fields → Op
  | ldrshPost : LoadStore.LdrshImmPost.Fields → Op
  | ldrswPost : LoadStore.LdrswImmPost.Fields → Op
  | strbPost : LoadStore.StrbImmPost.Fields → Op
  | ldrReg : LoadStore.LdrReg.Fields → Op
  | ldrbReg : LoadStore.LdrbReg.Fields → Op
  | ldrhReg : LoadStore.LdrhReg.Fields → Op
  | ldrsbReg : LoadStore.LdrsbReg.Fields → Op
  | ldrshReg : LoadStore.LdrshReg.Fields → Op
  | ldrswReg : LoadStore.LdrswReg.Fields → Op
  | strbReg : LoadStore.StrbReg.Fields → Op
  | strhReg : LoadStore.StrhReg.Fields → Op
  | addImm : AddSubImm.Fields → Op
  | subsImm : AddSubImm.Fields → Op
  | subImm : AddSubImm.Fields → Op
  | movz : MoveWide.Fields → Op
  | bl : (BitVec 26) → Op
  | jump : (BitVec 26) → Op
  | adrp : AddressRelative.Adrp.Fields → Op
  | csinc : Conditional.Csinc.Fields → Op
  | cbz : Branch.CBZ.Fields → Op
  | cbnz : Branch.CBNZ.Fields → Op
  | tbz : Branch.TBZ.Fields → Op
  | tbnz : Branch.TBNZ.Fields → Op
  | mrs : Mrs.Fields → Op
  -- D2907 Stage B: additive CT-kernel narrow-DIT, publicConst, and envelope forms
  | addsShift : AddSubShift.Fields → Op
  | addsImm : AddSubImm.Fields → Op
  | adc : AddSubCarry.Adc.Fields → Op
  | adcs : AddSubCarry.Adcs.Fields → Op
  | sbc : AddSubCarry.Sbc.Fields → Op
  | sbcs : AddSubCarry.Sbcs.Fields → Op
  | madd : Multiply.Madd.Fields → Op
  | umulh : Multiply.Umulh.Fields → Op
  | sbfm : MaskImmediate.Fields → Op
  | bfm : MaskImmediate.Fields → Op
  | extr : Extract.Extr.Fields → Op
  | csel : Conditional.Csel.Fields → Op
  | csinv : Conditional.Csinv.Fields → Op
  | csneg : Conditional.Csneg.Fields → Op
  | eorShift : LogicalShift.Eor.Fields → Op
  | eorImm : MaskImmediate.Fields → Op
  | orrImm : MaskImmediate.Fields → Op
  | andsShift : LogicalShift.Ands.Fields → Op
  | bicsShift : LogicalShift.Bics.Fields → Op
  | rev : Reversal.Rev.Fields → Op
  | rbit : Reversal.Rbit.Fields → Op
  | rev16 : Reversal.Rev16.Fields → Op
  | lslv : VariableShift.Lslv.Fields → Op
  | lsrv : VariableShift.Lsrv.Fields → Op
  | asrv : VariableShift.Asrv.Fields → Op
  | rorv : VariableShift.Rorv.Fields → Op
  | movk : MoveWide.Fields → Op
  | movn : MoveWide.Fields → Op
  | ldrPost : LoadStore.LdrImmPost.Fields → Op
  | strPost : LoadStore.StrImmPost.Fields → Op
  | ldur : LoadStore.Ldur.Fields → Op
  | ldrsbU : LoadStore.LdrsbImmU.Fields → Op
  | ldrshU : LoadStore.LdrshImmU.Fields → Op
  | ldrswU : LoadStore.LdrswImmU.Fields → Op
  | ldurb : LoadStore.Ldurb.Fields → Op
  | ldurh : LoadStore.Ldurh.Fields → Op
  | ldursb : LoadStore.Ldursb.Fields → Op
  | ldursh : LoadStore.Ldursh.Fields → Op
  | ldursw : LoadStore.Ldursw.Fields → Op
  | stur : LoadStore.Stur.Fields → Op
  | stpPost : LoadStore.StpPost.Fields → Op
  | ldpPre : LoadStore.LdpPre.Fields → Op
  | msr : Msr.Fields → Op
  | msrImm : MsrImmediate.RawFields → Op
  | sb : Op
  | strReg : LoadStore.StrReg.Fields → Op
  | sturb : LoadStore.Sturb.Fields → Op
  | sturh : LoadStore.Sturh.Fields → Op
  | addExtend : AddSubExtend.Add.Fields → Op
  | subExtend : AddSubExtend.Sub.Fields → Op
  | subsExtend : AddSubExtend.Subs.Fields → Op
  | addsExtend : AddSubExtend.Adds.Fields → Op
  | umaddl : Multiply.Umaddl.Fields → Op
  | smaddl : Multiply.Smaddl.Fields → Op
  | msub : Multiply.Msub.Fields → Op
  | ccmpReg : Conditional.CcmpReg.Fields → Op
  | ccmpImm : Conditional.CcmpImm.Fields → Op
  | ccmnImm : Conditional.CcmnImm.Fields → Op
  | adr : AddressRelative.Adr.Fields → Op
  | nop : Op
  | paciasp : Op
  | autiasp : Op
  | bti : Branch.BTI.Fields → Op
  | br : Branch.BR.Fields → Op
  | blr : Branch.BLR.Fields → Op
  | strPre : LoadStore.StrImmPre.Fields → Op
  | udiv : Divide.Udiv.Fields → Op
  | sdiv : Divide.Sdiv.Fields → Op
  | clz : LeadingCount.Clz.Fields → Op
  | smulh : Multiply.Smulh.Fields → Op
  | eonShift : LogicalShift.Eon.Fields → Op
  | ldrPre : LoadStore.LdrImmPre.Fields → Op
  | ldrbPre : LoadStore.LdrbImmPre.Fields → Op
  | ldrhPre : LoadStore.LdrhImmPre.Fields → Op
  | strbPre : LoadStore.StrbImmPre.Fields → Op
  | strhPre : LoadStore.StrhImmPre.Fields → Op
  | strhPost : LoadStore.StrhImmPost.Fields → Op
  | ldpV : SimdFpPair.LdpOffset.Fields → Op
  | ldpVPost : SimdFpPair.LdpPost.Fields → Op
  | stpV : SimdFpPair.StpOffset.Fields → Op
  | ldrVPost : SimdFpImmediate.LdrPost.Fields → Op
  | strVPost : SimdFpImmediate.StrPost.Fields → Op
  | strVReg : SimdFpRegister.Str.Fields → Op
  | vec : VecOp → Op
  /-- Any vector or floating-point instruction that only works on registers and flags, by its word, see `registerOnly`. -/
  | plain : BitVec 32 → Op
  | more : MoreOp → Op

def Op.form : Op → Form
  | .ldp _ => LoadStore.LdpOffset.form
  | .ldpPost _ => LoadStore.LdpPost.form
  | .stp _ => LoadStore.StpOffset.form
  | .stpPre _ => LoadStore.StpPre.form
  | .orn _ => LogicalShift.Orn.form
  | .bic _ => LogicalShift.Bic.form
  | .andShift _ => LogicalShift.And.form
  | .orr _ => LogicalShift.Orr.form
  | .subShift _ => AddSubShift.Sub.form
  | .subsShift _ => AddSubShift.Subs.form
  | .addShift _ => AddSubShift.Add.form
  | .ubfm _ => Bitfield.Ubfm.form
  | .andsImm _ => LogicalImm.Ands.form
  | .andImm _ => LogicalImm.And.form
  | .ret _ => Branch.RET.form
  | .condBranch _ => Branch.BCond.form
  | .strU _ => LoadStore.StrImmU.form
  | .ldrU _ => LoadStore.LdrImmU.form
  | .ldrhU _ => LoadStore.LdrhImmU.form
  | .strhU _ => LoadStore.StrhImmU.form
  | .ldrbU _ => LoadStore.LdrbImmU.form
  | .strbU _ => LoadStore.StrbImmU.form
  | .ldrbPost _ => LoadStore.LdrbImmPost.form
  | .ldrhPost _ => LoadStore.LdrhImmPost.form
  | .ldrsbPost _ => LoadStore.LdrsbImmPost.form
  | .ldrshPost _ => LoadStore.LdrshImmPost.form
  | .ldrswPost _ => LoadStore.LdrswImmPost.form
  | .strbPost _ => LoadStore.StrbImmPost.form
  | .ldrReg _ => LoadStore.LdrReg.form
  | .ldrbReg _ => LoadStore.LdrbReg.form
  | .ldrhReg _ => LoadStore.LdrhReg.form
  | .ldrsbReg _ => LoadStore.LdrsbReg.form
  | .ldrshReg _ => LoadStore.LdrshReg.form
  | .ldrswReg _ => LoadStore.LdrswReg.form
  | .strbReg _ => LoadStore.StrbReg.form
  | .strhReg _ => LoadStore.StrhReg.form
  | .addImm _ => AddSubImm.Add.form
  | .subsImm _ => AddSubImm.Subs.form
  | .subImm _ => AddSubImm.Sub.form
  | .movz _ => MoveWide.Movz.form
  | .bl _ => Branch.BL.form
  | .jump _ => Branch.B.form
  | .adrp _ => AddressRelative.Adrp.form
  | .csinc _ => Conditional.Csinc.form
  | .cbz _ => Branch.CBZ.form
  | .cbnz _ => Branch.CBNZ.form
  | .tbz _ => Branch.TBZ.form
  | .tbnz _ => Branch.TBNZ.form
  | .mrs _ => Mrs.form
  | .addsShift _ => AddSubShift.Adds.form
  | .addsImm _ => AddSubImm.Adds.form
  | .adc _ => AddSubCarry.Adc.form
  | .adcs _ => AddSubCarry.Adcs.form
  | .sbc _ => AddSubCarry.Sbc.form
  | .sbcs _ => AddSubCarry.Sbcs.form
  | .madd _ => Multiply.Madd.form
  | .umulh _ => Multiply.Umulh.form
  | .sbfm _ => Bitfield.Sbfm.form
  | .bfm _ => Bitfield.Bfm.form
  | .extr _ => Extract.Extr.form
  | .csel _ => Conditional.Csel.form
  | .csinv _ => Conditional.Csinv.form
  | .csneg _ => Conditional.Csneg.form
  | .eorShift _ => LogicalShift.Eor.form
  | .eorImm _ => LogicalImm.Eor.form
  | .orrImm _ => LogicalImm.Orr.form
  | .andsShift _ => LogicalShift.Ands.form
  | .bicsShift _ => LogicalShift.Bics.form
  | .rev _ => Reversal.Rev.form
  | .rbit _ => Reversal.Rbit.form
  | .rev16 _ => Reversal.Rev16.form
  | .lslv _ => VariableShift.Lslv.form
  | .lsrv _ => VariableShift.Lsrv.form
  | .asrv _ => VariableShift.Asrv.form
  | .rorv _ => VariableShift.Rorv.form
  | .movk _ => MoveWide.Movk.form
  | .movn _ => MoveWide.Movn.form
  | .ldrPost _ => LoadStore.LdrImmPost.form
  | .strPost _ => LoadStore.StrImmPost.form
  | .ldur _ => LoadStore.Ldur.form
  | .ldrsbU _ => LoadStore.LdrsbImmU.form
  | .ldrshU _ => LoadStore.LdrshImmU.form
  | .ldrswU _ => LoadStore.LdrswImmU.form
  | .ldurb _ => LoadStore.Ldurb.form
  | .ldurh _ => LoadStore.Ldurh.form
  | .ldursb _ => LoadStore.Ldursb.form
  | .ldursh _ => LoadStore.Ldursh.form
  | .ldursw _ => LoadStore.Ldursw.form
  | .stur _ => LoadStore.Stur.form
  | .stpPost _ => LoadStore.StpPost.form
  | .ldpPre _ => LoadStore.LdpPre.form
  | .msr _ => Msr.form
  | .msrImm _ => MsrImmediate.form
  | .sb => System.Sb.form
  | .strReg _ => LoadStore.StrReg.form
  | .sturb _ => LoadStore.Sturb.form
  | .sturh _ => LoadStore.Sturh.form
  | .addExtend _ => AddSubExtend.Add.form
  | .subExtend _ => AddSubExtend.Sub.form
  | .subsExtend _ => AddSubExtend.Subs.form
  | .addsExtend _ => AddSubExtend.Adds.form
  | .umaddl _ => Multiply.Umaddl.form
  | .smaddl _ => Multiply.Smaddl.form
  | .msub _ => Multiply.Msub.form
  | .ccmpReg _ => Conditional.CcmpReg.form
  | .ccmpImm _ => Conditional.CcmpImm.form
  | .ccmnImm _ => Conditional.CcmnImm.form
  | .adr _ => AddressRelative.Adr.form
  -- The inventory classifies the NOP alias as HINT #0.
  | .nop => System.Hint.form
  -- PACIASP is decoded first as a hint, then as its own form.
  | .paciasp => System.Hint.form
  | .autiasp => System.Autia.form
  | .bti _ => Branch.BTI.form
  | .br _ => Branch.BR.form
  | .blr _ => Branch.BLR.form
  | .strPre _ => LoadStore.StrImmPre.form
  | .udiv _ => Divide.Udiv.form
  | .sdiv _ => Divide.Sdiv.form
  | .clz _ => LeadingCount.Clz.form
  | .smulh _ => Multiply.Smulh.form
  | .eonShift _ => LogicalShift.Eon.form
  | .ldrPre _ => LoadStore.LdrImmPre.form
  | .ldrbPre _ => LoadStore.LdrbImmPre.form
  | .ldrhPre _ => LoadStore.LdrhImmPre.form
  | .strbPre _ => LoadStore.StrbImmPre.form
  | .strhPre _ => LoadStore.StrhImmPre.form
  | .strhPost _ => LoadStore.StrhImmPost.form
  | .ldpV _ => SimdFpPair.LdpOffset.form
  | .ldpVPost _ => SimdFpPair.LdpPost.form
  | .stpV _ => SimdFpPair.StpOffset.form
  | .ldrVPost _ => SimdFpImmediate.LdrPost.form
  | .strVPost _ => SimdFpImmediate.StrPost.form
  | .strVReg _ => SimdFpRegister.Str.form
  | .vec x => x.form
  | .plain w => plainForm w
  | .more x => x.form

def Op.encode : Op → BitVec 32
  | .ldp x => LoadStore.LdpOffset.encode x
  | .ldpPost x => LoadStore.LdpPost.encode x
  | .stp x => LoadStore.StpOffset.encode x
  | .stpPre x => LoadStore.StpPre.encode x
  | .orn x => LogicalShift.Orn.data.encode x
  | .bic x => LogicalShift.Bic.data.encode x
  | .andShift x => LogicalShift.And.data.encode x
  | .orr x => LogicalShift.Orr.data.encode x
  | .subShift x => AddSubShift.Sub.data.encode x
  | .subsShift x => AddSubShift.Subs.data.encode x
  | .addShift x => AddSubShift.Add.data.encode x
  | .ubfm x => Bitfield.Ubfm.data.encode x
  | .andsImm x => LogicalImm.Ands.data.encode x
  | .andImm x => LogicalImm.And.data.encode x
  | .ret x => Branch.RET.encode x
  | .condBranch x => Branch.BCond.encode x
  | .strU x => LoadStore.StrImmU.encode x
  | .ldrU x => LoadStore.LdrImmU.encode x
  | .ldrhU x => LoadStore.LdrhImmU.encode x
  | .strhU x => LoadStore.StrhImmU.encode x
  | .ldrbU x => LoadStore.LdrbImmU.encode x
  | .strbU x => LoadStore.StrbImmU.encode x
  | .ldrbPost x => LoadStore.LdrbImmPost.encode x
  | .ldrhPost x => LoadStore.LdrhImmPost.encode x
  | .ldrsbPost x => LoadStore.LdrsbImmPost.encode x
  | .ldrshPost x => LoadStore.LdrshImmPost.encode x
  | .ldrswPost x => LoadStore.LdrswImmPost.encode x
  | .strbPost x => LoadStore.StrbImmPost.encode x
  | .ldrReg x => LoadStore.LdrReg.encode x
  | .ldrbReg x => LoadStore.LdrbReg.encode x
  | .ldrhReg x => LoadStore.LdrhReg.encode x
  | .ldrsbReg x => LoadStore.LdrsbReg.encode x
  | .ldrshReg x => LoadStore.LdrshReg.encode x
  | .ldrswReg x => LoadStore.LdrswReg.encode x
  | .strbReg x => LoadStore.StrbReg.encode x
  | .strhReg x => LoadStore.StrhReg.encode x
  | .addImm x => AddSubImm.Add.data.encode x
  | .subsImm x => AddSubImm.Subs.data.encode x
  | .subImm x => AddSubImm.Sub.data.encode x
  | .movz x => MoveWide.Movz.data.encode x
  | .bl x => Branch.BL.encode x
  | .jump x => Branch.B.encode x
  | .adrp x => AddressRelative.Adrp.data.encode x
  | .csinc x => Conditional.Csinc.data.encode x
  | .cbz x => Branch.CBZ.encode x
  | .cbnz x => Branch.CBNZ.encode x
  | .tbz x => Branch.TBZ.encode x
  | .tbnz x => Branch.TBNZ.data.encode x
  | .mrs x => Mrs.encode x
  | .addsShift x => AddSubShift.Adds.data.encode x
  | .addsImm x => AddSubImm.Adds.data.encode x
  | .adc x => AddSubCarry.Adc.encode x
  | .adcs x => AddSubCarry.Adcs.encode x
  | .sbc x => AddSubCarry.Sbc.encode x
  | .sbcs x => AddSubCarry.Sbcs.encode x
  | .madd x => Multiply.Madd.encode x
  | .umulh x => Multiply.Umulh.encode x
  | .sbfm x => Bitfield.Sbfm.data.encode x
  | .bfm x => Bitfield.Bfm.data.encode x
  | .extr x => Extract.Extr.encode x
  | .csel x => Conditional.Csel.encode x
  | .csinv x => Conditional.Csinv.encode x
  | .csneg x => Conditional.Csneg.encode x
  | .eorShift x => LogicalShift.Eor.encode x
  | .eorImm x => LogicalImm.Eor.data.encode x
  | .orrImm x => LogicalImm.Orr.data.encode x
  | .andsShift x => LogicalShift.Ands.encode x
  | .bicsShift x => LogicalShift.Bics.encode x
  | .rev x => Reversal.Rev.encode x
  | .rbit x => Reversal.Rbit.encode x
  | .rev16 x => Reversal.Rev16.encode x
  | .lslv x => VariableShift.Lslv.encode x
  | .lsrv x => VariableShift.Lsrv.encode x
  | .asrv x => VariableShift.Asrv.encode x
  | .rorv x => VariableShift.Rorv.encode x
  | .movk x => MoveWide.Movk.data.encode x
  | .movn x => MoveWide.Movn.data.encode x
  | .ldrPost x => LoadStore.LdrImmPost.encode x
  | .strPost x => LoadStore.StrImmPost.encode x
  | .ldur x => LoadStore.Ldur.encode x
  | .ldrsbU x => LoadStore.LdrsbImmU.encode x
  | .ldrshU x => LoadStore.LdrshImmU.encode x
  | .ldrswU x => LoadStore.LdrswImmU.encode x
  | .ldurb x => LoadStore.Ldurb.encode x
  | .ldurh x => LoadStore.Ldurh.encode x
  | .ldursb x => LoadStore.Ldursb.encode x
  | .ldursh x => LoadStore.Ldursh.encode x
  | .ldursw x => LoadStore.Ldursw.encode x
  | .stur x => LoadStore.Stur.encode x
  | .stpPost x => LoadStore.StpPost.encode x
  | .ldpPre x => LoadStore.LdpPre.encode x
  | .msr x => Msr.encode x
  | .msrImm x => MsrImmediate.rawEncode x
  | .sb => System.Sb.encode ()
  | .strReg x => LoadStore.StrReg.encode x
  | .sturb x => LoadStore.Sturb.encode x
  | .sturh x => LoadStore.Sturh.encode x
  | .addExtend x => AddSubExtend.Add.encode x
  | .subExtend x => AddSubExtend.Sub.encode x
  | .subsExtend x => AddSubExtend.Subs.encode x
  | .addsExtend x => AddSubExtend.Adds.encode x
  | .umaddl x => Multiply.Umaddl.encode x
  | .smaddl x => Multiply.Smaddl.encode x
  | .msub x => Multiply.Msub.encode x
  | .ccmpReg x => Conditional.CcmpReg.encode x
  | .ccmpImm x => Conditional.CcmpImm.encode x
  | .ccmnImm x => Conditional.CcmnImm.encode x
  | .adr x => AddressRelative.Adr.encode x
  | .nop => System.Hint.encode ⟨0#4, 0#3, by decide +kernel⟩
  | .paciasp => System.Hint.encode ⟨3#4, 1#3, by decide +kernel⟩
  | .autiasp => System.Autia.encode ⟨1#1, 1#1⟩
  | .bti x => Branch.BTI.encode x
  | .br x => Branch.BR.encode x
  | .blr x => Branch.BLR.encode x
  | .strPre x => LoadStore.StrImmPre.encode x
  | .udiv x => Divide.Udiv.encode x
  | .sdiv x => Divide.Sdiv.encode x
  | .clz x => LeadingCount.Clz.encode x
  | .smulh x => Multiply.Smulh.encode x
  | .eonShift x => LogicalShift.Eon.encode x
  | .ldrPre x => LoadStore.LdrImmPre.encode x
  | .ldrbPre x => LoadStore.LdrbImmPre.encode x
  | .ldrhPre x => LoadStore.LdrhImmPre.encode x
  | .strbPre x => LoadStore.StrbImmPre.encode x
  | .strhPre x => LoadStore.StrhImmPre.encode x
  | .strhPost x => LoadStore.StrhImmPost.encode x
  | .ldpV x => SimdFpPair.LdpOffset.encode x
  | .ldpVPost x => SimdFpPair.LdpPost.encode x
  | .stpV x => SimdFpPair.StpOffset.encode x
  | .ldrVPost x => SimdFpImmediate.LdrPost.encode x
  | .strVPost x => SimdFpImmediate.StrPost.encode x
  | .strVReg x => SimdFpRegister.Str.encode x
  | .vec x => x.encode
  | .plain w => w
  | .more x => x.encode

/-- Instructions whose form can ask for a second decoding: no-retry is proved for the single word, not for the form. -/
def Op.single : Op → Bool
  | .nop | .paciasp | .autiasp => true
  | _ => false

/-- The byte, halfword and signed post-index forms, whose base register is written back. -/
def Op.postIndexed : Op → Bool
  | .ldrbPost _ | .ldrhPost _ | .ldrsbPost _ | .ldrshPost _ | .ldrswPost _ | .strbPost _ => true
  | _ => false

/-- The writeback register is not the transfer register. Other forms pass. -/
def Op.writebackSeparate : Op → Bool
  | .ldrbPost x => !LoadStore.LdrbImmPost.overlap x
  | .ldrhPost x => !LoadStore.LdrhImmPost.overlap x
  | .ldrsbPost x => !LoadStore.LdrsbImmPost.overlap x
  | .ldrshPost x => !LoadStore.LdrshImmPost.overlap x
  | .ldrswPost x => !LoadStore.LdrswImmPost.overlap x
  | .strbPost x => !LoadStore.StrbImmPost.overlap x
  | _ => true

theorem Op.load_separate {op : Op} {x : LoadStore.LdrbImmPost.Fields}
    (e : op = .ldrbPost x) (h : op.writebackSeparate = true) :
    LoadStore.LdrbImmPost.overlap x = false := by
  subst e
  simpa [Op.writebackSeparate] using h

theorem Op.loadHalf_separate {op : Op} {x : LoadStore.LdrhImmPost.Fields}
    (e : op = .ldrhPost x) (h : op.writebackSeparate = true) :
    LoadStore.LdrhImmPost.overlap x = false := by
  subst e
  simpa [Op.writebackSeparate] using h

theorem Op.loadSb_separate {op : Op} {x : LoadStore.LdrsbImmPost.Fields}
    (e : op = .ldrsbPost x) (h : op.writebackSeparate = true) :
    LoadStore.LdrsbImmPost.overlap x = false := by
  subst e
  simpa [Op.writebackSeparate] using h

theorem Op.loadSh_separate {op : Op} {x : LoadStore.LdrshImmPost.Fields}
    (e : op = .ldrshPost x) (h : op.writebackSeparate = true) :
    LoadStore.LdrshImmPost.overlap x = false := by
  subst e
  simpa [Op.writebackSeparate] using h

theorem Op.loadSw_separate {op : Op} {x : LoadStore.LdrswImmPost.Fields}
    (e : op = .ldrswPost x) (h : op.writebackSeparate = true) :
    LoadStore.LdrswImmPost.overlap x = false := by
  subst e
  simpa [Op.writebackSeparate] using h

theorem Op.store_separate {op : Op} {x : LoadStore.StrbImmPost.Fields}
    (e : op = .strbPost x) (h : op.writebackSeparate = true) :
    LoadStore.StrbImmPost.overlap x = false := by
  subst e
  simpa [Op.writebackSeparate] using h

/-- Signed word indices are relative to the beginning of the listing.
A call records the callee and the link separately. An indirect return
does not assert a statically known destination. -/
inductive Flow (α : Type) where
  | next (fall : α)
  | jump (target : α)
  | branch (taken fall : α)
  | call (target link : α)
  | indirect (rn : BitVec 5)
  -- Register branches carry no destination. The BLR link is not a successor.
  | jumpReg (rn : BitVec 5)
  | callReg (rn : BitVec 5) (link : α)
  | trap
  deriving DecidableEq

def Flow.map {α β : Type} (f : α → β) : Flow α → Flow β
  | .next i => .next (f i)
  | .jump i => .jump (f i)
  | .branch i j => .branch (f i) (f j)
  | .call i j => .call (f i) (f j)
  | .indirect r => .indirect r
  | .jumpReg r => .jumpReg r
  | .callReg r link => .callReg r (f link)
  | .trap => .trap

def Flow.backEdge (i : Nat) : Flow Int → Bool
  | .jump j | .branch j _ => decide (0 ≤ j ∧ j ≤ i)
  | _ => false

def Op.indices (i : Nat) : Op → Flow Int
  | .more (.brk _) => .trap
  | .br x => .jumpReg x.Rn
  | .blr x => .callReg x.Rn (i + 1)
  | .ret x => .indirect x.Rn
  | .jump x => .jump (i + x.toInt)
  | .bl x => .call (i + x.toInt) (i + 1)
  | .condBranch x => .branch (i + x.imm19.toInt) (i + 1)
  | .cbz x => .branch (i + x.imm19.toInt) (i + 1)
  | .cbnz x => .branch (i + x.imm19.toInt) (i + 1)
  | .tbz x => .branch (i + x.imm14.toInt) (i + 1)
  | .tbnz x => .branch (i + x.imm14.toInt) (i + 1)
  | _ => .next (i + 1)

/-- Use the same branch address calculation as the Table step rules. -/
def Op.destinations (pc : BitVec 64) : Op → Flow (BitVec 64)
  | .more (.brk _) => .trap
  | .br x => .jumpReg x.Rn
  | .blr x => .callReg x.Rn (pc + 4)
  | .ret x => .indirect x.Rn
  | .jump x => .jump (Table.destination pc x)
  | .bl x => .call (Table.destination pc x) (pc + 4)
  | .condBranch x => .branch (Table.destination pc x.imm19) (pc + 4)
  | .cbz x => .branch (Table.destination pc x.imm19) (pc + 4)
  | .cbnz x => .branch (Table.destination pc x.imm19) (pc + 4)
  | .tbz x => .branch (Table.destination pc x.imm14) (pc + 4)
  | .tbnz x => .branch (Table.destination pc x.imm14) (pc + 4)
  | _ => .next (pc + 4)

structure Text where
  entry : BitVec 64
  count : Nat
  words : Nat → BitVec 32
  op : Nat → Op
  flow : Nat → Flow Int

def Text.addr (t : Text) (j : Int) := t.entry + BitVec.ofInt 64 (4 * j)

def Text.byte (t : Text) (i : Nat) :=
  (t.words (i / 4)).extractLsb' (8 * (i % 4)) 8

def Text.check (t : Text) (i : Nat) : Bool :=
  decide (classifyForm (t.words i) = some (t.op i).form) &&
  decide ((t.op i).encode = t.words i) &&
  decide ((t.op i).indices i = t.flow i) &&
  decide ((t.op i).destinations (t.addr i) = (t.flow i).map t.addr)

structure Text.ValidAt (t : Text) (i : Nat) : Prop where
  classified : classifyForm (t.words i) = some (t.op i).form
  encoded : (t.op i).encode = t.words i
  indices : (t.op i).indices i = t.flow i
  targets : (t.op i).destinations (t.addr i) = (t.flow i).map t.addr

theorem Text.valid {t : Text} (h : (List.range t.count).all t.check = true)
    {i : Nat} (hi : i < t.count) : t.ValidAt i := by
  have hc := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact ⟨hc.1.1.1,hc.1.1.2,hc.1.2,hc.2⟩

/-- Reuse a bound listing with a caller's byte representation. -/
theorem imageAs {s : State} {base : BitVec 64} {n : Nat} {f g : Nat → BitVec 8}
    (h : CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CodeImg s base n f)
    (eq : ∀ i : Fin n, f i = g i) :
    CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.CodeImg s base n g := by
  intro i hi
  obtain ⟨byte,rest⟩ := h i hi
  exact ⟨byte.trans (congrArg some (eq ⟨i,hi⟩)),rest⟩

/-- A finite static path records concrete edges, without making any
claim about the register test that would take a conditional branch. -/
structure Site where
  text : Text
  index : Nat

def Site.pc (s : Site) := s.text.addr s.index

def Site.outgoing (s : Site) := (s.text.flow s.index).map s.text.addr

def Site.reaches (s t : Site) : Bool :=
  decide (s.index < s.text.count ∧ t.index < t.text.count) &&
  match s.outgoing with
  | .next a | .jump a | .call a _ => a == t.pc
  | .branch a b => a == t.pc || b == t.pc
  | .trap | .indirect _ | .jumpReg _ | .callReg _ _ => false

def returnsViaLR (s : Site) : Bool :=
  decide (s.index < s.text.count ∧ s.outgoing = .indirect 30)

def pathCheck : List Site → Bool
  | [] => false
  | [s] => returnsViaLR s
  | s :: t :: rest => s.reaches t && pathCheck (t :: rest)

/-- Every interior pair in a checked path follows the static map. -/
theorem path_edge {xs : List Site} (h : pathCheck xs = true)
    {i : Nat} {s t : Site} (a : xs[i]? = some s) (b : xs[i+1]? = some t) :
    s.reaches t = true := by
  induction xs generalizing i with
  | nil => simp at a
  | cons x xs ih =>
    cases xs with
    | nil => simp at b
    | cons y ys =>
      rw [pathCheck, Bool.and_eq_true] at h
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at a
        simp at b
        subst s; subst t
        exact h.1
      | succ i =>
        exact ih h.2 (i := i) (by simpa using a) (by simpa using b)

/-- Static call nesting for a proposed itinerary. A link is the address
following BL. Checking RET against this stack does not prove the value
of LR at runtime. That obligation belongs to the step proof. -/
def nestedPath (links : List (BitVec 64)) : List Site → Bool
  | [] => false
  | [s] => links.isEmpty && returnsViaLR s
  | s :: t :: rest =>
    decide (s.index < s.text.count) &&
    match s.outgoing with
    | .call dest link => dest == t.pc && nestedPath (link :: links) (t :: rest)
    | .indirect rn =>
      match links with
      | [] => false
      | link :: more => rn == 30 && link == t.pc && nestedPath more (t :: rest)
    | _ => s.reaches t && nestedPath links (t :: rest)

/-- The initial site and the next n sites. -/
def chain (f : Nat → Site) (k n : Nat) : List Site :=
  f k :: (List.range' (k + 1) n).map f

theorem chain_checked {f : Nat → Site} {k n : Nat}
    (step : ∀ i, k ≤ i → i < k + n → (f i).reaches (f (i+1)) = true)
    (last : returnsViaLR (f (k + n)) = true) : pathCheck (chain f k n) = true := by
  induction n generalizing k with
  | zero => exact last
  | succ n ih =>
    have h := ih (k := k + 1) (fun i lo hi => step i (by omega) (by omega))
      (by rw [show k + 1 + n = k + (n + 1) by omega]; exact last)
    have eq : chain f k (n+1) = f k :: chain f (k+1) n := by
      simp only [chain, List.range'_succ, List.map_cons]
    rw [eq]
    unfold chain at h ⊢
    rw [pathCheck, Bool.and_eq_true]
    exact ⟨step k (by omega) (by omega),h⟩

end CertiFFI.Card.Walk.Listing
end
