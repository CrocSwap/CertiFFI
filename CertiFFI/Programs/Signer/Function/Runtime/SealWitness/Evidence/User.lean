/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Evidence.Objects
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Evidence.Text
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Evidence.Extract
public section
namespace CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
open ProgramWitness ArchWitness OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open OSWitness.Standard.SealHardware OSWitness.Standard.V1ProcessFrame OSWitness.Deploy
open CertiFFI.Card.OS.Standard.Call IsaWitness.Std OSWitness.Linux.SealK
open CertiFFI.Programs.Signer.Function.Card.LessThanBit LinkConsumers
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
open IsaWitness.Std.UserView.Abi (View read64)
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std.Cycle

theorem user {s : State} {pa pb ret : VA}
    (sys : CardEntryS (addr record Facts.lessThanBitOff) pa pb s)
    (pc : s.regs._PC = addr record Facts.lessThanBitOff)
    (a : s.regs.gpr[0] = pa) (b : s.regs.gpr[1] = pb) (lr : s.regs.gpr[30] = ret)
    (out : ¬ SvebM1b.InLine (addr record Facts.lessThanBitOff) 35 ret)
    (low : ret.toNat < 2^55)
    (ha : pa.toNat + 40 ≤ 0x50000000) (hb : pb.toNat + 40 ≤ 0x50000000)
    (bt : s.regs.PSTATE.BTYPE = 0#2)
    (path : Walks (seeReset state) (seeReset s))
    (code : ∀ i < 140, let p := addr record Facts.lessThanBitOff + BitVec.ofNat 64 i
      userMem s p = some (virtualByte p))
    (present : ∀ p, p = pa ∨ p = pb → ∀ i < 32, (userMem s (p + 8 + BitVec.ofNat 64 i)).isSome) :
    ∃ a0 a1 a2 a3 b0 b1 b2 b3, CardEntryU a0 a1 a2 a3 b0 b1 b2 b3
      (addr record Facts.lessThanBitOff) pa pb ret record.base comparatorImage (userSide s) := by
  obtain ⟨a0,a1,a2,a3,hA⟩ := limbs s pa (present pa (.inl rfl))
  obtain ⟨b0,b1,b2,b3,hB⟩ := limbs s pb (present pb (.inr rfl))
  have executable := textAt path (fun i hi =>
    (code i (by rw [codeBytes_length] at hi; exact hi)).trans (congrArg some (comparatorBytes i hi)))
  have el : s.regs.PSTATE.EL = 0#2 := sys.run.el0
  have il : s.regs.PSTATE.IL = 0#1 := sys.run.hnoIllegal
  exact ⟨a0,a1,a2,a3,b0,b1,b2,b3,(IsaWitness.Release.Export.SvebAbiView.abiView_pc s sys.run.el0).trans pc,a,b,lr,
    fun h => out ⟨0,by decide,by simp [h]⟩,out,low,executable,rfl,rfl,hA,hB,by omega,by omega,
    by decide +kernel,by decide +kernel,by simp [userSide,userRegs,el,bt],by simp [userSide,userRegs,el,il]⟩

end CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
end
