/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.LdrRegKitDefs
public import IsaWitness.Release.Export.SvebLdpReadDefs
public import IsaWitness.ModelIface.Step.Export.InstructionData.FlatAccess
public import IsaWitness.Cycle.Interface.Outcome
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0

open IsaWitness.Release.Export.SvebM1b (PlannedReadPost)
@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.KitLoadReg
set_option autoImplicit false

/-- The register-offset load site facts at `u` for word `w` (`Rn ≠ SP`): no BTI fault, and every
planned read of the `dbytes dsz` bytes at `X[Rn] + regOff Rm ext sh` is ready. -/
def siteLoadR (w : BitVec 32) (see : Int) (dsz : Nat) (Rn Rm : BitVec 5) (ext : ExtendType)
    (sh : Nat) (u : State) : Prop :=
  ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn w) →
    btiFault { s0 with regs := Register.SEE.set see s0.regs } = false ∧
    ∀ (st : State) (Dc : AccessDescriptor),
      st.regs = Register.SEE.set see s0.regs → st.mem = s0.mem →
      IsaWitness.Std.Leak.ReadReady st
        (IsaWitness.Std.Forms.AddSubShift.rd64 Rn s0.regs + regOff Rm ext sh s0.regs)
        (IsaWitness.Std.Mem.accGPR0 .MemOp_LOAD false false true Dc
          (Register.SEE.set see s0.regs))
        (IsaWitness.Std.LdstKit.dbytes dsz) false

/-- The register-offset load value at `u` for word `w`: every planned read of the `dbytes dsz`
bytes at `X[Rn] + regOff Rm ext sh` loads `val` (after `loadVal dsz regsz sg`). -/
def loadBindsR (w : BitVec 32) (see : Int) (dsz regsz : Nat) (sg : Bool) (Rn Rm : BitVec 5)
    (ext : ExtendType) (sh : Nat) (val : BitVec 64) (u : State) : Prop :=
  ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn w) →
    ∀ (st t1 : State) (v : BitVec (IsaWitness.Std.LdstKit.dbytes dsz * 8)),
      st.regs = Register.SEE.set see s0.regs → st.mem = s0.mem →
      PlannedReadPost st
        (IsaWitness.Std.Forms.AddSubShift.rd64 Rn s0.regs + regOff Rm ext sh s0.regs)
        (IsaWitness.Std.LdstKit.dbytes dsz) v t1 →
      IsaWitness.Std.LdstKit.loadVal dsz regsz sg (Sail.BitVec.castWidth v) = val

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
