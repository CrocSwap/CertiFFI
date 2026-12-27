/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.Site.Store
public import CertiFFI.Card.Walk.Site.PairCycle
public import CertiFFI.Card.Walk.Site.StpOffF
public import CertiFFI.Card.Rules.Release.Export.KitStpW

@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.Pair32
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.LineCert
open CertiFFI.Card.Rules.Release.Export.KitMem CertiFFI.Card.Rules.Release.Export.KitStore
open IsaWitness.Release IsaWitness.Release.Export CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open CertiFFI.Card.Walk.Site
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export
open IsaWitness.Std.Mem.Store IsaWitness.Forms.Impl
set_option autoImplicit false

/-- The 32-bit STP offset site facts at `u` for `w = encode x` (`LineCert.siteStpOff` with
`pbytes2 32`), any base. -/
def siteStpOffW (w : BitVec 32) (x : Forms.LoadStore.StpOffset.Fields) (u : State) : Prop :=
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
      IsaWitness.Std.Leak.WriteReady st (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn st.regs +
          Forms.LoadStore.StpOffset.offset x)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false (Forms.LoadStore.StpOffset.tc x) D st.regs)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 32) true false ∧
      isAligned (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn st.regs + Forms.LoadStore.StpOffset.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 32 / 2) = true ∧
      inQuantity16 (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn st.regs + Forms.LoadStore.StpOffset.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 32)


def siteStpOffWHalf (w : BitVec 32) (x : Forms.LoadStore.StpOffset.Fields) (u : State) : Prop :=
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
      IsaWitness.Std.Leak.WriteReady st (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn st.regs +
          Forms.LoadStore.StpOffset.offset x)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false (Forms.LoadStore.StpOffset.tc x) D st.regs)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 32) true false ∧
      isAligned (IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn st.regs + Forms.LoadStore.StpOffset.offset x)
          (IsaWitness.Forms.Impl.LdstKit.pbytes2 32 / 2) = true

end CertiFFI.Card.Walk.Pair32
