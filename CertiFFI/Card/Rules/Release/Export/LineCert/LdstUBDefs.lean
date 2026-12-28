/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.Release.Export.KitLdpPostDefs
public import IsaWitness.Release.Export.KitStoreUSpDefs
public import IsaWitness.Release.Export.SvebLdpReadDefs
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

open IsaWitness.Release.Export.SvebM1b (PlannedReadPost)
@[expose] public section
open IsaWitness.ModelIface.Model

open IsaWitness.Release.Export.KitLdpPost

open IsaWitness.Release.Export.KitStore
open IsaWitness.Std IsaWitness.Std.Cycle

open IsaWitness.Release.Export.SvebM1b
open IsaWitness.Std.Mem.Store
namespace CertiFFI.Card.Rules.Release.Export.LineCert
set_option linter.unusedSectionVars false
set_option autoImplicit false

/-- The single-load site facts at `u` for word `w`, any base: no BTI fault, no SP alignment
fault for `Rn = 31`, and every planned read of the `dbytes dsz` bytes at `baseVal Rn + off` is
ready. -/
def siteLoadUB (w : BitVec 32) (see : Int) (dsz : Nat) (Rn : BitVec 5) (off : BitVec 64)
    (u : State) : Prop :=
  ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn w) →
    btiFault { s0 with regs := Register.SEE.set see s0.regs } = false ∧
    (Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set see s0.regs) = false) ∧
    ∀ (st : State) (Dc : AccessDescriptor),
      st.regs = Register.SEE.set see s0.regs → st.mem = s0.mem →
      IsaWitness.Std.Leak.ReadReady st (IsaWitness.Release.Export.KitLdpPost.baseVal Rn s0.regs + off)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false (Rn.toNat != 31) Dc
          (Register.SEE.set see s0.regs))
        (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) false

/-- The single-load value at `u` for word `w`, any base: every planned read of the `dbytes dsz`
bytes at `baseVal Rn + off` loads `val` (after `loadVal dsz regsz sg`). -/
def loadBindsB (w : BitVec 32) (see : Int) (dsz regsz : Nat) (sg : Bool) (Rn : BitVec 5)
    (off val : BitVec 64) (u : State) : Prop :=
  ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn w) →
    ∀ (st t1 : State) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.dbytes dsz * 8)),
      st.regs = Register.SEE.set see s0.regs → st.mem = s0.mem →
      PlannedReadPost st (IsaWitness.Release.Export.KitLdpPost.baseVal Rn s0.regs + off)
        (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) v t1 →
      IsaWitness.Forms.Impl.LdstKit.loadVal dsz regsz sg (Sail.BitVec.castWidth v) = val

/-- The single-store site facts at `u` for word `w`, any base: no BTI fault, no SP alignment
fault for `Rn = 31`; the write of `dbytes dsz` bytes at `storeVAB Rn off` is ready and naturally
aligned. -/
def siteStoreUB (w : BitVec 32) (see : Int) (dsz : Nat) (Rn : BitVec 5) (off : BitVec 64)
    (u : State) : Prop :=
  ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn w) →
    btiFault { s0 with regs := Register.SEE.set see s0.regs } = false ∧
    (Rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (Register.SEE.set see s0.regs) = false) ∧
    ∀ (st : State) (Dc : AccessDescriptor),
      st.regs = Register.SEE.set see s0.regs → st.mem = s0.mem →
      IsaWitness.Std.Leak.WriteReady st (IsaWitness.Release.Export.KitStore.storeVAB Rn off st.regs)
        (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false (Rn.toNat != 31) Dc st.regs)
        (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) false false ∧
      isAligned (IsaWitness.Release.Export.KitStore.storeVAB Rn off st.regs)
        (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) = true

section LdstUB
end LdstUB
end CertiFFI.Card.Rules.Release.Export.LineCert
