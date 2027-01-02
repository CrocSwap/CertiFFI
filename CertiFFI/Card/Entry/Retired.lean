/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.Site
public import CertiFFI.Card.Walk.Listing
public import CertiFFI.Card.Walk.OpStepLoadReg
public import CertiFFI.Card.Interrupt.Allowed

@[expose] public noncomputable section
namespace CertiFFI.Card.Entry
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Interrupt CertiFFI.Card.Rules.Release.Export
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard.SealStep
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Forms.Impl.Forms
open IsaWitness.Std.UserView CertiFFI.Card.Rules.Release.Export
open KitMem S3RebuildCfg SvebM1b CycleKeepsUser
set_option autoImplicit false

/-- Address operands are interpreted on the incoming register vector. -/
inductive AccessIndex where
  | reg (rm : BitVec 5)
  | extended (rm : BitVec 5) (opt : BitVec 3) (shift : Nat)

def AccessIndex.offset (ix : AccessIndex) (g : Vector (BitVec 64) 31) : VA :=
  match ix with
  | .reg rm => IsaWitness.Release.Export.KitL1.rd64G rm g
  | .extended rm opt shift => regOffsetG rm opt shift g

structure Access where
  rn : BitVec 5
  offset : BitVec 64
  size : Nat
  write : Bool
  /-- An indexed address uses the incoming register and its encoded extension instead of an immediate. -/
  index : Option AccessIndex := none

def Access.addr (d : Access) (s : State) : VA :=
  baseOf s.regs.gpr s.regs.SP_EL0 d.rn +
    match d.index with
    | none => d.offset
    | some ix => ix.offset s.regs.gpr

/-- Unsupported forms are distinct from instructions without a data access. -/
inductive Shape where
  | unsupported
  | noData
  | memory (d : Access)

def indexedByte (rn rm rt : BitVec 5) (opt : BitVec 3) (scale : BitVec 1)
    (write : Bool) : Shape :=
  if opt = 3#3 ∧ scale = 0#1 ∧ rn.toNat ≠ 31 ∧ rm.toNat < 31 ∧ rt.toNat ≠ 31 then
    .memory ⟨rn,0,1,write,some (.reg rm)⟩
  else if opt.getLsbD 1 = true ∧ rn.toNat ≠ 31 ∧ rm.toNat < 31 ∧ (rt.toNat ≠ 31 ∨ write = true) then
    -- A 32-bit index (UXTW, SXTW), and the two rare spellings of a 64-bit one (LSL #0, SXTX). An index of bytes is never shifted.
    -- A store of the zero register (STRB WZR) stands here for each kind of index.
    .memory ⟨rn,0,1,write,some (.extended rm opt 0)⟩
  else .unsupported

def Shape.vectorPair (opc : BitVec 2) (rn : BitVec 5) (imm : BitVec 7)
    (post write : Bool) : Shape :=
  match SimdFpPair.pairSize opc with
  | none => .unsupported
  | some sz =>
    .memory ⟨rn, if post then 0 else SimdFpPair.pairOffset sz imm,
      2 * sz.transfer.bytes, write, none⟩

def Shape.vectorPost (high : BitVec 1) (size : BitVec 2) (rn : BitVec 5)
    (write : Bool) : Shape :=
  match SimdFpUnsigned.transferSize high size with
  | none => .unsupported
  | some sz => .memory ⟨rn,0,sz.bytes,write,none⟩

/-- A vector access at a fixed distance: `imm` bytes from the base register, or at the base register itself with `post`. -/
def Shape.vectorAt (high : BitVec 1) (size : BitVec 2) (rn : BitVec 5) (off : IsaWitness.Forms.Impl.LdstKit.VectorTransferSize → BitVec 64)
    (write : Bool) : Shape :=
  match SimdFpUnsigned.transferSize high size with
  | none => .unsupported
  | some sz => .memory ⟨rn, off sz, sz.bytes, write, none⟩

open Sail ArmFull ArmFull.Functions in
def vecShape : Listing.VecOp → Shape
  | .ldrU x => Shape.vectorAt x.high x.size x.rn (SimdFpUnsigned.offset · x.imm) false
  | .strU x => Shape.vectorAt x.high x.size x.rn (SimdFpUnsigned.offset · x.imm) true
  | .ldur x => Shape.vectorAt x.high x.size x.rn (fun _ => sign_extend x.imm 64) false
  | .stur x => Shape.vectorAt x.high x.size x.rn (fun _ => sign_extend x.imm 64) true
  | .ldrPre x => Shape.vectorAt x.high x.size x.rn (fun _ => sign_extend x.imm 64) false
  | .strPre x => Shape.vectorAt x.high x.size x.rn (fun _ => sign_extend x.imm 64) true
  | .ldrReg x =>
    if SimdFpRegister.optionInvalid x.optionBits then .unsupported else
    match SimdFpUnsigned.transferSize x.high x.size with
    | none => .unsupported
    | some sz => .memory ⟨x.rn,0,sz.bytes,false,some (.extended x.rm x.optionBits
        (IsaWitness.Forms.Impl.LdstKit.registerShift sz (x.scaleBit == 1#1)))⟩
  | .ldpPre x => if SimdFpPair.duplicates x.rt x.rt2 then .unsupported else Shape.vectorPair x.opc x.rn x.imm false false
  | .stpPre x => Shape.vectorPair x.opc x.rn x.imm false true
  | .stpPost x => Shape.vectorPair x.opc x.rn x.imm true true

open IsaWitness.Forms.Impl.LdstKit in
def Shape.multiple (rn : BitVec 5) (sz : StructureSize) (fmt : Option StructureShape)
    (write : Bool) : Shape :=
  match fmt with
  | some f => .memory ⟨rn,0,f.repeats * (sz.elements * f.registers) * sz.lane.bytes,write,none⟩
  | none => .unsupported

open IsaWitness.Forms.Impl.LdstKit in
def Shape.lanes {load : Bool} (rn : BitVec 5) (count : Nat)
    (fmt : Option (SingleStructureFormat load)) : Shape :=
  match fmt with
  | some (.lane l _) => .memory ⟨rn,0,count * l.bytes,!load,none⟩
  | _ => .unsupported

open IsaWitness.Forms.Impl.LdstKit in
def Shape.repeated (rn : BitVec 5) (count : Nat)
    (fmt : Option (SingleStructureFormat true)) : Shape :=
  match fmt with
  | some (.replicate sz) => .memory ⟨rn,0,count * sz.lane.bytes,false,none⟩
  | _ => .unsupported

def moreShape : Listing.MoreOp → Shape
  | .prfmImm _ => .noData
  | .prfmReg _ => .noData
  | .umsubl _ => .noData
  | .ldrsbPre x => .memory ⟨x.Rn,LoadStore.LdrsbImmPre.offset x,1,false,none⟩
  | .ldrshPre x => .memory ⟨x.Rn,LoadStore.LdrshImmPre.offset x,2,false,none⟩
  | .ldrswPre x => .memory ⟨x.Rn,LoadStore.LdrswImmPre.offset x,4,false,none⟩
  | .ldpswOffset x => .memory ⟨x.Rn,LoadStore.LdpswOffset.offset x,8,false,none⟩
  | .ldpswPre x => .memory ⟨x.Rn,LoadStore.LdpswPre.offset x,8,false,none⟩
  | .ldpswPost x => .memory ⟨x.Rn,0,8,false,none⟩
  | .ldar x => .memory ⟨x.Rn,0,IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.Ordered.LDAR.dsz x),false,none⟩
  | .ldarb x => .memory ⟨x.Rn,0,1,false,none⟩
  | .ldarh x => .memory ⟨x.Rn,0,2,false,none⟩
  | .stlr x => .memory ⟨x.Rn,0,IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.Ordered.STLR.dsz x),true,none⟩
  | .stlrb x => .memory ⟨x.Rn,0,1,true,none⟩
  | .stlrh x => .memory ⟨x.Rn,0,2,true,none⟩
  | .ldapr x => .memory ⟨x.Rn,0,IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.Ordered.LDAPR.dsz x),false,none⟩
  | .dmb _ => .noData
  | .isb _ => .noData
  | .brk _ => .unsupported
  | .ld1 x => Shape.multiple x.rn (SimdStructure.memorySize x.q x.size) (SimdStructure.Ld1.operands x) false
  | .ld1MultiplePost x => Shape.multiple x.rn (SimdStructure.memorySize x.q x.size) (SimdStructure.Ld1MultiplePost.operands x) false
  | .ld1Lane x => Shape.lanes x.rn 1 (SimdStructure.Ld1Lane.operands x)
  | .ld1LanePost x => Shape.lanes x.rn 1 (SimdStructure.Ld1LanePost.operands x)
  | .ld1R x => Shape.repeated x.rn 1 (SimdStructure.Ld1Lane.operands x)
  | .ld1RPost x => Shape.repeated x.rn 1 (SimdStructure.Ld1LanePost.operands x)
  | .ld2 x => Shape.multiple x.rn (SimdStructure.memorySize x.q x.size) (SimdStructure.Ld2.operands x) false
  | .ld2MultiplePost x => Shape.multiple x.rn (SimdStructure.memorySize x.q x.size) (SimdStructure.Ld2MultiplePost.operands x) false
  | .ld2Lane x => Shape.lanes x.rn 2 (SimdStructure.Ld2Lane.operands x)
  | .ld2LanePost x => Shape.lanes x.rn 2 (SimdStructure.Ld2LanePost.operands x)
  | .ld2R x => Shape.repeated x.rn 2 (SimdStructure.Ld2Lane.operands x)
  | .ld2RPost x => Shape.repeated x.rn 2 (SimdStructure.Ld2LanePost.operands x)
  | .ld3 x => Shape.multiple x.rn (SimdStructure.memorySize x.q x.size) (SimdStructure.Ld3.operands x) false
  | .ld3MultiplePost x => Shape.multiple x.rn (SimdStructure.memorySize x.q x.size) (SimdStructure.Ld3MultiplePost.operands x) false
  | .ld3Lane x => Shape.lanes x.rn 3 (SimdStructure.Ld3Lane.operands x)
  | .ld3LanePost x => Shape.lanes x.rn 3 (SimdStructure.Ld3LanePost.operands x)
  | .ld3R x => Shape.repeated x.rn 3 (SimdStructure.Ld3Lane.operands x)
  | .ld3RPost x => Shape.repeated x.rn 3 (SimdStructure.Ld3LanePost.operands x)
  | .ld4 x => Shape.multiple x.rn (SimdStructure.memorySize x.q x.size) (SimdStructure.Ld4.operands x) false
  | .ld4MultiplePost x => Shape.multiple x.rn (SimdStructure.memorySize x.q x.size) (SimdStructure.Ld4MultiplePost.operands x) false
  | .ld4Lane x => Shape.lanes x.rn 4 (SimdStructure.Ld4Lane.operands x)
  | .ld4LanePost x => Shape.lanes x.rn 4 (SimdStructure.Ld4LanePost.operands x)
  | .ld4R x => Shape.repeated x.rn 4 (SimdStructure.Ld4Lane.operands x)
  | .ld4RPost x => Shape.repeated x.rn 4 (SimdStructure.Ld4LanePost.operands x)
  | .st1 x => Shape.multiple x.rn (SimdStructure.memorySize x.q x.size) (SimdStructure.St1.operands x) true
  | .st1MultiplePost x => Shape.multiple x.rn (SimdStructure.memorySize x.q x.size) (SimdStructure.St1MultiplePost.operands x) true
  | .st1Lane x => Shape.lanes x.rn 1 (SimdStructure.St1Lane.operands x)
  | .st1LanePost x => Shape.lanes x.rn 1 (SimdStructure.St1LanePost.operands x)
  | .st2 x => Shape.multiple x.rn (SimdStructure.memorySize x.q x.size) (SimdStructure.St2.operands x) true
  | .st2MultiplePost x => Shape.multiple x.rn (SimdStructure.memorySize x.q x.size) (SimdStructure.St2MultiplePost.operands x) true
  | .st2Lane x => Shape.lanes x.rn 2 (SimdStructure.St2Lane.operands x)
  | .st2LanePost x => Shape.lanes x.rn 2 (SimdStructure.St2LanePost.operands x)
  | .st3 x => Shape.multiple x.rn (SimdStructure.memorySize x.q x.size) (SimdStructure.St3.operands x) true
  | .st3MultiplePost x => Shape.multiple x.rn (SimdStructure.memorySize x.q x.size) (SimdStructure.St3MultiplePost.operands x) true
  | .st3Lane x => Shape.lanes x.rn 3 (SimdStructure.St3Lane.operands x)
  | .st3LanePost x => Shape.lanes x.rn 3 (SimdStructure.St3LanePost.operands x)
  | .st4 x => Shape.multiple x.rn (SimdStructure.memorySize x.q x.size) (SimdStructure.St4.operands x) true
  | .st4MultiplePost x => Shape.multiple x.rn (SimdStructure.memorySize x.q x.size) (SimdStructure.St4MultiplePost.operands x) true
  | .st4Lane x => Shape.lanes x.rn 4 (SimdStructure.St4Lane.operands x)
  | .st4LanePost x => Shape.lanes x.rn 4 (SimdStructure.St4LanePost.operands x)

def shape : Listing.Op → Shape
  | .more x => moreShape x
  | .vec x => vecShape x
  -- The kind follows from the word alone. A load or a branch written as `.plain` is unsupported.
  | .plain w => if (IsaWitness.Std.Cycle.classifyForm w).any IsaWitness.Std.Cycle.registerOnly then .noData else .unsupported
  | .ldpV x => if SimdFpPair.duplicates x.rt x.rt2 then .unsupported
      else Shape.vectorPair x.opc x.rn x.imm false false
  | .ldpVPost x => if SimdFpPair.duplicates x.rt x.rt2 then .unsupported
      else Shape.vectorPair x.opc x.rn x.imm true false
  | .stpV x => Shape.vectorPair x.opc x.rn x.imm false true
  | .ldrVPost x => Shape.vectorPost x.high x.size x.rn false
  | .strVPost x => Shape.vectorPost x.high x.size x.rn true
  | .strVReg x =>
    if SimdFpRegister.optionInvalid x.optionBits then .unsupported else
    match SimdFpUnsigned.transferSize x.high x.size with
    | none => .unsupported
    | some sz => .memory ⟨x.rn,0,sz.bytes,true,some (.extended x.rm x.optionBits
        (IsaWitness.Forms.Impl.LdstKit.registerShift sz (x.scaleBit == 1#1)))⟩
  | .ldrhReg x => .memory ⟨x.Rn,0,
      IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrhReg.dsz x),false,some (.extended x.Rm x.opt (LoadStore.LdrhReg.shiftOf x))⟩
  | .ldrsbReg x => .memory ⟨x.Rn,0,
      IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrsbReg.dsz x),false,some (.extended x.Rm x.opt (LoadStore.LdrsbReg.shiftOf x))⟩
  | .ldrshReg x => .memory ⟨x.Rn,0,
      IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrshReg.dsz x),false,some (.extended x.Rm x.opt (LoadStore.LdrshReg.shiftOf x))⟩
  | .ldrswReg x => .memory ⟨x.Rn,0,
      IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrswReg.dsz x),false,some (.extended x.Rm x.opt (LoadStore.LdrswReg.shiftOf x))⟩
  | .strhReg x => .memory ⟨x.Rn,0,
      IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.StrhReg.dsz x),true,some (.extended x.Rm x.opt (LoadStore.StrhReg.shiftOf x))⟩
  | .strReg x => .memory ⟨x.Rn,0,
      IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.StrReg.dsz x),true,some (.extended x.Rm x.opt (LoadStore.StrReg.shiftOf x))⟩
  | .sturb x => .memory ⟨x.Rn,LoadStore.Sturb.offset x,
      IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.Sturb.dsz x),true,none⟩
  | .sturh x => .memory ⟨x.Rn,LoadStore.Sturh.offset x,
      IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.Sturh.dsz x),true,none⟩
  | .ldrsbU x => .memory ⟨x.Rn,LoadStore.LdrsbImmU.offset x,
      IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrsbImmU.dsz x),false,none⟩
  | .ldrshU x => .memory ⟨x.Rn,LoadStore.LdrshImmU.offset x,
      IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrshImmU.dsz x),false,none⟩
  | .ldrswU x => .memory ⟨x.Rn,LoadStore.LdrswImmU.offset x,
      IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrswImmU.dsz x),false,none⟩
  | .ldurb x => .memory ⟨x.Rn,LoadStore.Ldurb.offset x,
      IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.Ldurb.dsz x),false,none⟩
  | .ldurh x => .memory ⟨x.Rn,LoadStore.Ldurh.offset x,
      IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.Ldurh.dsz x),false,none⟩
  | .ldursb x => .memory ⟨x.Rn,LoadStore.Ldursb.offset x,
      IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.Ldursb.dsz x),false,none⟩
  | .ldursh x => .memory ⟨x.Rn,LoadStore.Ldursh.offset x,
      IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.Ldursh.dsz x),false,none⟩
  | .ldursw x => .memory ⟨x.Rn,LoadStore.Ldursw.offset x,
      IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.Ldursw.dsz x),false,none⟩
  | .ldrReg x => .memory ⟨x.Rn,0,IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrReg.dsz x),
      false,some (.extended x.Rm x.opt (LoadStore.LdrReg.shiftOf x))⟩
  | .stur x => .memory ⟨x.Rn,LoadStore.Stur.offset x,
      IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.Stur.dsz x),true,none⟩
  | .ldrbReg x => indexedByte x.Rn x.Rm x.Rt x.opt x.S false
  | .strbReg x => indexedByte x.Rn x.Rm x.Rt x.opt x.S true
  -- Post-indexed instructions access the old base. The encoded offset
  -- changes the register only after this access.
  | .ldrPost x => .memory ⟨x.Rn,0,
      IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrImmPost.dsz x),false,none⟩
  | .strPost x => .memory ⟨x.Rn,0,
      IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.StrImmPost.dsz x),true,none⟩
  | .strPre x => .memory ⟨x.Rn,LoadStore.StrImmPre.offset x,
      IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.StrImmPre.dsz x),true,none⟩
  | .ldrPre x => .memory ⟨x.Rn,LoadStore.LdrImmPre.offset x,
      IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrImmPre.dsz x),false,none⟩
  | .ldrbPre x => .memory ⟨x.Rn,LoadStore.LdrbImmPre.offset x,
      IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrbImmPre.dsz x),false,none⟩
  | .ldrhPre x => .memory ⟨x.Rn,LoadStore.LdrhImmPre.offset x,
      IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrhImmPre.dsz x),false,none⟩
  | .strbPre x => .memory ⟨x.Rn,LoadStore.StrbImmPre.offset x,
      IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.StrbImmPre.dsz x),true,none⟩
  | .strhPre x => .memory ⟨x.Rn,LoadStore.StrhImmPre.offset x,
      IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.StrhImmPre.dsz x),true,none⟩
  | .strhPost x => .memory ⟨x.Rn,0,
      IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.StrhImmPost.dsz x),true,none⟩
  | .ldrhPost x => .memory ⟨x.Rn,0,2,false,none⟩
  | .ldrsbPost x => .memory ⟨x.Rn,0,1,false,none⟩
  | .ldrshPost x => .memory ⟨x.Rn,0,2,false,none⟩
  | .ldrswPost x => .memory ⟨x.Rn,0,4,false,none⟩
  | .ldrbPost x => .memory ⟨x.Rn,0,1,false,none⟩
  | .strbPost x => .memory ⟨x.Rn,0,1,true,none⟩
  | .stpPost x => .memory ⟨x.Rn,0,
      2 * IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.StpPost.dsz x),true,none⟩
  | .ldur x => .memory ⟨x.Rn,LoadStore.Ldur.offset x,
      IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.Ldur.dsz x),false,none⟩
  | .ldrhU x => .memory ⟨x.Rn,LoadStore.LdrhImmU.offset x,2,false,none⟩
  | .strhU x => .memory ⟨x.Rn,LoadStore.StrhImmU.offset x,2,true,none⟩
  | .ldrbU x => .memory ⟨x.Rn,LoadStore.LdrbImmU.offset x,1,false,none⟩
  | .strbU x => .memory ⟨x.Rn,LoadStore.StrbImmU.offset x,1,true,none⟩
  | .stpPre x => .memory ⟨x.Rn,LoadStore.StpPre.offset x,
      2 * IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.StpPre.dsz x),true,none⟩
  | .ldpPre x => .memory ⟨x.Rn,LoadStore.LdpPre.offset x,
      2 * IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdpPre.dsz x),false,none⟩
  | .ldpPost x => .memory ⟨x.Rn,0,
      2 * IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdpPost.dsz x),false,none⟩
  | .lslv _ | .asrv _ | .rorv _ | .csneg _ => .noData
  | .cbnz _ | .tbz _ | .tbnz _ => .noData
  | .udiv _ | .sdiv _ | .clz _ | .smulh _ | .eonShift _
  | .addExtend _ | .subExtend _ | .addsExtend _ | .subsExtend _ | .umaddl _ | .smaddl _ | .msub _ | .adr _ | .nop
  | .paciasp | .autiasp | .bti _
  | .ccmpReg _ | .ccmpImm _ | .ccmnImm _ => .noData
  | .adc _ | .sbc _ | .sbcs _ | .addShift _ | .subsShift _ | .addsImm _
  | .rbit _ | .rev16 _ | .andsImm _ => .noData
  | .bicsShift _ | .andsShift _ | .bfm _ | .csel _ | .csinv _ | .eorImm _ | .extr _ | .lsrv _
  | .madd _ | .orn _ | .orrImm _ | .rev _ | .umulh _ => .noData
  | .movk _ | .movn _ | .addsShift _ | .adcs _ | .sbfm _ => .noData
  | .stp x => .memory ⟨x.Rn,LoadStore.StpOffset.offset x,
      2 * IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.StpOffset.dsz x),true,none⟩
  | .ldp x => .memory ⟨x.Rn,LoadStore.LdpOffset.offset x,
      2 * IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdpOffset.dsz x),false,none⟩
  | .ldrU x => .memory ⟨x.Rn,LoadStore.LdrImmU.offset x,
      IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrImmU.dsz x),false,none⟩
  | .strU x => .memory ⟨x.Rn,LoadStore.StrImmU.offset x,
      IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.StrImmU.dsz x),true,none⟩
  | .addImm _ | .subsImm _ | .csinc _ | .adrp _ | .bic _ | .condBranch _ | .cbz _ | .jump _
  | .eorShift _ | .movz _ | .ubfm _
  | .andImm _ | .andShift _ | .orr _ | .subImm _ | .subShift _ | .ret _ | .bl _ => .noData
  | _ => .unsupported

structure Access.Read (p : RunStep) (addr : VA) (n : Nat) : Prop where
  readable : ∀ j < n, (el0ReadByte? (seeReset p.pre) (addr + BitVec.ofNat 64 j)).isSome
  normal : ∀ j < n, IsaWitness.Release.Export.ReadReadyView.NormalLeaf
    (seeReset p.pre) (addr + BitVec.ofNat 64 j)
  clean : Replay.CleanSpan p addr n

structure Access.Valid (E : Env) (P : VA → Prop) (p : RunStep) (d : Access)
    (align : Nat) : Prop where
  stack : stackOK p.pre.regs.SP_EL0 d.rn
  positive : 0 < align
  span : SpanAt P (d.addr p.pre) d.size align
  permission : if d.write then WriteNormalOK E p.pre (d.addr p.pre) d.size else
    Access.Read p (d.addr p.pre) d.size

/-- Both consumers use this projection at the same pre-state. -/
theorem Access.Valid.normalAt {E : Env} {P : VA → Prop} {p : RunStep} {d : Access}
    {align : Nat} (h : d.Valid E P p align) (v : Entry.Site) (env : v.env = E)
    (atPre : v.current = p.pre) : Holds v (.normal (d.addr p.pre) d.size) := by
  have perm := h.permission
  split at perm
  · apply v.normalOfWindow
    change WriteNormalOK v.env v.current _ _
    rw [env,atPre]
    exact perm
  · refine ⟨h.span.low,?_⟩
    rw [atPre]
    exact perm.normal

open IsaWitness.Std.Cycle.Proof
open IsaWitness.Release.Export.FormInventory (fullInventory)

/-- The form-wide check remains mandatory except for exact HINT #0, PACIASP and AUTIASP.
At those rows require the no-retry property at the actual reset pre-state. -/
def RetrySafe (s : State) (op : Listing.Op) : Prop :=
  match op with
  | .nop | .paciasp | .autiasp => ∀ t, ¬ NoTargetRetryV2 Rat fullInventory (seeReset s) t
  | _ => IsaWitness.Release.Export.CardNoRetry.NonRaiserWord op.encode = true

theorem RetrySafe.of_word {s : State} {op : Listing.Op}
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord op.encode = true) : RetrySafe s op := by
  unfold RetrySafe
  split
  · rw [show IsaWitness.Release.Export.CardNoRetry.NonRaiserWord Listing.Op.nop.encode = false by decide +kernel] at nr
    contradiction
  · rw [show IsaWitness.Release.Export.CardNoRetry.NonRaiserWord Listing.Op.paciasp.encode = false by decide +kernel] at nr
    contradiction
  · rw [show IsaWitness.Release.Export.CardNoRetry.NonRaiserWord Listing.Op.autiasp.encode = false by decide +kernel] at nr
    contradiction
  · exact nr

theorem RetrySafe.ordinary {s : State} {op : Listing.Op} (h : RetrySafe s op)
    (ne : ¬ op.single = true) : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord op.encode = true := by
  unfold RetrySafe at h
  split at h
  · exact absurd rfl ne
  · exact absurd rfl ne
  · exact absurd rfl ne
  · exact h

/-- At a word whose form can ask for a second decoding, the property holds for this visit. -/
theorem RetrySafe.visit {s : State} {op : Listing.Op} (h : RetrySafe s op) (e : op.single = true) :
    ∀ t, ¬ NoTargetRetryV2 Rat fullInventory (seeReset s) t := by
  unfold Listing.Op.single at e
  split at e
  · exact h
  · exact h
  · exact h
  · cases e

structure Retired (E : Env) (P : VA → Prop) (p : RunStep) (op : Listing.Op) (align : Nat) : Prop where
  code : E.code p.pre.regs._PC op.encode
  cursor : Cursor E.code p.pre p.pre.regs._PC op.encode
  plain : op.encode.extractLsb' 12 20 ≠ 0xD69F0#20
  nr : RetrySafe p.pre op
  access : match shape op with
    | .unsupported => False
    | .noData => True
    | .memory d => d.Valid E P p align

abbrev AccessPlan := VA → Option (Listing.Op × Nat)

structure Recorded (plan : AccessPlan) (E : Env) (P : VA → Prop) (n : Nat) (s t : State) : Prop where
  run : SysRun E n s t
  visits : ∀ main k, ∃ xs ks os, PathOf (cycleEdge main) k s xs ks os k t ∧
    xs.length = n ∧ ∀ p ∈ xs, Within E p ∧ Walks (seeReset s) (seeReset p.pre) ∧ ∃ op align,
      plan p.pre.regs._PC = some (op,align) ∧ Retired E P p op align

end CertiFFI.Card.Entry
end
