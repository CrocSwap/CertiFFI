/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.KitLdpPostDefs
public import CertiFFI.Card.Rules.Release.Export.SvebLdpReadDefs
public import IsaWitness.Forms.Export.InstructionData.PairAccess
public import IsaWitness.Cycle.Interface.Outcome
public import IsaWitness.ModelIface.Step.Export.InstructionData.FlatAccess

@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Mem.Store IsaWitness.Forms.Impl
open CertiFFI.Card.Rules.Release.Export.SvebM1b

namespace CertiFFI.Card.Rules.Release.Export.LineCert
set_option autoImplicit false

/-- The LDP post-index site facts at `u` for `w = encode x` reading `lo`, `hi` at `baseVal Rn`. -/
def siteLdpPost (w : BitVec 32) (x : Forms.LoadStore.LdpPost.Fields) (lo hi : BitVec 64) (u :
    State) : Prop :=
  ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn w) →
    btiFault { s0 with regs := (Register.SEE.set Forms.LoadStore.LdpPost.form.seeIndex s0.regs) }
        = false ∧
    (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set
        Forms.LoadStore.LdpPost.form.seeIndex s0.regs) = false) ∧
    featureAt s0.regs .FEAT_LSE2 = true ∧
    IsaWitness.Forms.Impl.LdstKit.bigEnd (Register.SEE.set Forms.LoadStore.LdpPost.form.seeIndex s0.regs) =
        false ∧
    (∀ (st t1 : State) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)),
      st.regs = Register.SEE.set Forms.LoadStore.LdpPost.form.seeIndex s0.regs → st.mem = s0.mem →
      PlannedReadPost st (CertiFFI.Card.Rules.Release.Export.KitLdpPost.baseVal x.Rn s0.regs) (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) v t1 →
      v.extractLsb' 0 64 = lo ∧ v.extractLsb' 64 64 = hi) ∧
    ∀ (st : State) (D : AccessDescriptor), st.regs = Register.SEE.set
        Forms.LoadStore.LdpPost.form.seeIndex s0.regs → st.mem = s0.mem →
      IsaWitness.Std.Leak.ReadReady st (CertiFFI.Card.Rules.Release.Export.KitLdpPost.baseVal x.Rn s0.regs)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D (Register.SEE.set
            Forms.LoadStore.LdpPost.form.seeIndex s0.regs))
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) true

/-- The LDP offset site facts at `u` for `w = encode x` reading `lo`, `hi`, any base. -/
def siteLdpB (w : BitVec 32) (x : Forms.LoadStore.LdpOffset.Fields) (lo hi : BitVec 64) (u :
    State) : Prop :=
  ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn w) →
    btiFault { s0 with regs := (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s0.regs)
        } = false ∧
    (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set
        Forms.LoadStore.LdpOffset.form.seeIndex s0.regs) = false) ∧
    featureAt s0.regs .FEAT_LSE2 = true ∧
    IsaWitness.Forms.Impl.LdstKit.bigEnd (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s0.regs) =
        false ∧
    (∀ (st t1 : State) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)),
      st.regs = Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s0.regs → st.mem = s0.mem →
      PlannedReadPost st (CertiFFI.Card.Rules.Release.Export.KitLdpPost.baseVal x.Rn s0.regs + Forms.LoadStore.LdpOffset.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) v t1 →
      v.extractLsb' 0 64 = lo ∧ v.extractLsb' 64 64 = hi) ∧
    ∀ (st : State) (D : AccessDescriptor), st.regs = Register.SEE.set
        Forms.LoadStore.LdpOffset.form.seeIndex s0.regs → st.mem = s0.mem →
      IsaWitness.Std.Leak.ReadReady st (CertiFFI.Card.Rules.Release.Export.KitLdpPost.baseVal x.Rn s0.regs +
          Forms.LoadStore.LdpOffset.offset x)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false (Forms.LoadStore.LdpOffset.tc x) D
            (Register.SEE.set Forms.LoadStore.LdpOffset.form.seeIndex s0.regs))
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) true

/-- The STP pre-index site facts at `u` for `w = encode x`, any base. -/
def siteStpPre (w : BitVec 32) (x : Forms.LoadStore.StpPre.Fields) (u : State) : Prop :=
  ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn w) →
    btiFault { s0 with regs := (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s0.regs) } =
        false ∧
    (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set
        Forms.LoadStore.StpPre.form.seeIndex s0.regs) = false) ∧
    featureAt s0.regs .FEAT_LSE2 = true ∧
    IsaWitness.Forms.Impl.LdstKit.bigEnd (Register.SEE.set Forms.LoadStore.StpPre.form.seeIndex s0.regs) =
        false ∧
    ∀ (st : State) (D : AccessDescriptor), st.regs = Register.SEE.set
        Forms.LoadStore.StpPre.form.seeIndex s0.regs → st.mem = s0.mem →
      IsaWitness.Std.Leak.WriteReady st (CertiFFI.Card.Rules.Release.Export.KitLdpPost.baseVal x.Rn st.regs +
          Forms.LoadStore.StpPre.offset x)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false (Forms.LoadStore.StpPre.tc x) D st.regs)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) true false ∧
      isAligned (CertiFFI.Card.Rules.Release.Export.KitLdpPost.baseVal x.Rn st.regs + Forms.LoadStore.StpPre.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 / 2) = true ∧
      inQuantity16 (CertiFFI.Card.Rules.Release.Export.KitLdpPost.baseVal x.Rn st.regs + Forms.LoadStore.StpPre.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)

/-- The STP offset site facts at `u` for `w = encode x`, any base. -/
def siteStpOff (w : BitVec 32) (x : Forms.LoadStore.StpOffset.Fields) (u : State) : Prop :=
  ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn w) →
    btiFault { s0 with regs := (Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex s0.regs)
        } = false ∧
    (x.Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set
        Forms.LoadStore.StpOffset.form.seeIndex s0.regs) = false) ∧
    featureAt s0.regs .FEAT_LSE2 = true ∧
    IsaWitness.Forms.Impl.LdstKit.bigEnd (Register.SEE.set Forms.LoadStore.StpOffset.form.seeIndex s0.regs) =
        false ∧
    ∀ (st : State) (D : AccessDescriptor), st.regs = Register.SEE.set
        Forms.LoadStore.StpOffset.form.seeIndex s0.regs → st.mem = s0.mem →
      IsaWitness.Std.Leak.WriteReady st (CertiFFI.Card.Rules.Release.Export.KitLdpPost.baseVal x.Rn st.regs +
          Forms.LoadStore.StpOffset.offset x)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false (Forms.LoadStore.StpOffset.tc x) D st.regs)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) true false ∧
      isAligned (CertiFFI.Card.Rules.Release.Export.KitLdpPost.baseVal x.Rn st.regs + Forms.LoadStore.StpOffset.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 / 2) = true ∧
      inQuantity16 (CertiFFI.Card.Rules.Release.Export.KitLdpPost.baseVal x.Rn st.regs + Forms.LoadStore.StpOffset.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)

end CertiFFI.Card.Rules.Release.Export.LineCert
