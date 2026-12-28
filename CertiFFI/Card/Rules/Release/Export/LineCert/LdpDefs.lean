/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.Release.Export.SvebLdpReadDefs
public import IsaWitness.Release.Export.SvebSiteFrameDefs
public import IsaWitness.Cycle.Export.UserReadMapping
public import IsaWitness.Cycle.Export.InstructionData.Proof.S3V2.SeeRetryInv
public import IsaWitness.Forms.Export.Inventory
public import IsaWitness.ModelIface.Arch.Interface.S3Fetch
public import IsaWitness.ModelIface.Arch.Interface.S3ProfileOff
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Restore
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Step.Export.InstructionData.FlatAccess
public import IsaWitness.ModelIface.Step.Interface.S3ExecChain
public import IsaWitness.ModelIface.Step.Interface.S3ExecSet
public import IsaWitness.ModelIface.Step.Interface.S3MemHelpers
public import IsaWitness.ModelIface.Step.Interface.S3Undef
public import IsaWitness.ModelIface.Step.Interface.UserEndFrame
public import IsaWitness.Release.Interface.NormalLeaf

open IsaWitness.Release.Export.SvebM1b (pair16)
open IsaWitness.Release.Export.SvebM1b (PlannedReadPost)
@[expose] public section
open IsaWitness.ModelIface.Model

open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Cycle.Proof.User
open IsaWitness.Release.Export.SvebM1b
open IsaWitness.Forms.Impl
namespace CertiFFI.Card.Rules.Release.Export.LineCert
set_option linter.unusedSectionVars false
set_option autoImplicit false

/-- The LDP site facts at `u` for `w = encode x` reading `lo`, `hi`. -/
def siteLdp (w : BitVec 32) (x : Forms.LoadStore.LdpOffset.Fields) (lo hi : BitVec 64)
    (u : State) : Prop :=
  ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn w) →
    btiFault { s0 with regs := (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex
      s0.regs) } = false ∧
    featureAt s0.regs .FEAT_LSE2 = true ∧
    IsaWitness.Forms.Impl.LdstKit.bigEnd
      (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s0.regs) = false ∧
    (∀ (st t1 : State) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)),
      st.regs = Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s0.regs →
      st.mem = s0.mem →
      PlannedReadPost st (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn s0.regs
          + Forms.LoadStore.LdpOffset.offset x) (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) v t1 →
      v.extractLsb' 0 64 = lo ∧ v.extractLsb' 64 64 = hi) ∧
    ∀ (st : State) (D : AccessDescriptor),
      st.regs = Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s0.regs →
      st.mem = s0.mem →
      IsaWitness.Std.Leak.ReadReady st (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 x.Rn s0.regs
          + Forms.LoadStore.LdpOffset.offset x)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D
          (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s0.regs))
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) true

/-- **The view facts of an LDP site** at the cycle start `u`, for the 16 bytes at `va` holding
`lo`, `hi` (little-endian): read/descriptor separation, the bytes EL0-readable with those values,
a Normal leaf per byte, and no wrap below bit 55 (the example’s `LdpView`). -/
def LdpView (va lo hi : BitVec 64) (u : State) : Prop :=
  IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint u ∧
  (∀ i < 16, Translate.el0ReadByte? u (va + BitVec.ofNat 64 i) =
    some ((pair16 lo hi).extractLsb' (8 * i) 8)) ∧
  (∀ i < 16, IsaWitness.Release.Export.ReadReadyView.NormalLeaf u (va + BitVec.ofNat 64 i)) ∧
  va.toNat + 16 ≤ 2 ^ 55

section Ldp
end Ldp
end CertiFFI.Card.Rules.Release.Export.LineCert
