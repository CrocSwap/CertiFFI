/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.Site
public import CertiFFI.Card.Walk.Listing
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

structure Access where
  rn : BitVec 5
  offset : BitVec 64
  size : Nat
  write : Bool

def Access.addr (d : Access) (s : State) : VA :=
  baseOf s.regs.gpr s.regs.SP_EL0 d.rn + d.offset

/-- Unsupported forms are distinct from instructions without a data access. -/
inductive Shape where
  | unsupported
  | noData
  | memory (d : Access)

def shape : Listing.Op → Shape
  -- Post-indexed instructions access the old base. The encoded offset
  -- changes the register only after this access.
  | .ldrPost x => .memory ⟨x.Rn,0,
      IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrImmPost.dsz x),false⟩
  | .strPost x => .memory ⟨x.Rn,0,
      IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.StrImmPost.dsz x),true⟩
  | .ldrbPost x => .memory ⟨x.Rn,0,1,false⟩
  | .strbPost x => .memory ⟨x.Rn,0,1,true⟩
  | .stpPost x => .memory ⟨x.Rn,0,
      2 * IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.StpPost.dsz x),true⟩
  | .ldur x => .memory ⟨x.Rn,LoadStore.Ldur.offset x,
      IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.Ldur.dsz x),false⟩
  | .ldrbU x => .memory ⟨x.Rn,LoadStore.LdrbImmU.offset x,1,false⟩
  | .strbU x => .memory ⟨x.Rn,LoadStore.StrbImmU.offset x,1,true⟩
  | .stpPre x => .memory ⟨x.Rn,LoadStore.StpPre.offset x,
      2 * IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.StpPre.dsz x),true⟩
  | .ldpPost x => .memory ⟨x.Rn,0,
      2 * IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdpPost.dsz x),false⟩
  | .adc _ | .sbc _ | .sbcs _ | .addShift _ | .subsShift _ | .addsImm _
  | .andsShift _ | .bfm _ | .csel _ | .csinv _ | .eorImm _ | .extr _ | .lsrv _
  | .madd _ | .orn _ | .orrImm _ | .rev _ | .umulh _ => .noData
  | .movk _ | .movn _ | .addsShift _ | .adcs _ | .sbfm _ => .noData
  | .stp x => .memory ⟨x.Rn,LoadStore.StpOffset.offset x,
      2 * IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.StpOffset.dsz x),true⟩
  | .ldp x => .memory ⟨x.Rn,LoadStore.LdpOffset.offset x,
      2 * IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdpOffset.dsz x),false⟩
  | .ldrU x => .memory ⟨x.Rn,LoadStore.LdrImmU.offset x,
      IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.LdrImmU.dsz x),false⟩
  | .strU x => .memory ⟨x.Rn,LoadStore.StrImmU.offset x,
      IsaWitness.Forms.Impl.LdstKit.dbytes (LoadStore.StrImmU.dsz x),true⟩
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

structure Retired (E : Env) (P : VA → Prop) (p : RunStep) (op : Listing.Op) (align : Nat) : Prop where
  code : E.code p.pre.regs._PC op.encode
  cursor : Cursor E.code p.pre p.pre.regs._PC op.encode
  plain : op.encode.extractLsb' 12 20 ≠ 0xD69F0#20
  nr : CardNoRetry.NonRaiserWord op.encode = true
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
