/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunClz
public import CertiFFI.Card.Walk.OpStepLogic

/-! The step of CLZ. It counts the zero bits in front of the highest set bit; for 0 that is the whole width. -/
@[expose] public noncomputable section
open IsaWitness.Release.Export.KitL1 (extraKept_writeX64S flagWrite_hW gprVec gprVec_projRegs hWf_keep userNZCV writeX64_gprA writeX64_kept)
open IsaWitness.Release.Export.SvebM1b (btiCases_shape)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.TwoRunClz
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
namespace CertiFFI.Card.Walk
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.SvebM1b
open Sail ArmFull ArmFull.Functions KitL1

private theorem clz {s : State} {pc : BitVec 64} {w : BitVec 32}
    (r : Ready s pc w) (g : RegGuard s w) (x : LeadingCount.Clz.Fields)
    (cf : classifyForm w = some LeadingCount.Clz.form)
    (enc : LeadingCount.Clz.encode x = w) :
    ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
      RegPost s t w x.Rd.toNat (clzV (gprVec (projRegs s)) x) (userNZCV (projRegs s)) := by
  refine regForm r g _ LeadingCount.Clz.data rfl cf
    LeadingCount.Clz.form.seeIndex [] LeadingCount.sites
    (fun reg => AddSubShift.writeX64 x.Rd
      (LeadingCount.result false (LeadingCount.Clz.operands x) reg) reg)
    (IsaWitness.Forms.Impl.GprResult.footprint x.Rd) x enc ?_
    (fun reg => flagWrite_hW false _ _ 0#4 reg) x.Rd.toNat
    (fun u => clzV (gprVec u) x)
    (fun m _ => by
      change (AddSubShift.writeX64 x.Rd
        (LeadingCount.result false (LeadingCount.Clz.operands x) m.regs) m.regs).gpr = _
      rw [clzV_value, gprVec_projRegs, writeX64_gprA])
    userNZCV
    (hWf_keep _ (fun reg => (writeX64_kept _ _ reg).1))
    (fun reg => (writeX64_kept _ _ reg).2)
    (fun reg => extraKept_writeX64S _ _ reg)
  exact btiCases_shape _ _ _ x _ _ _ (clz_program x) Rat

namespace OpStep
open CertiFFI.Card.Walk.Region

theorem stepClzTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : LeadingCount.Clz.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LeadingCount.Clz.form)
    (enc : LeadingCount.Clz.encode x = w) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rd.toNat (clzV g x)) sp fl V) :=
  contractOfRegKeepTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    obtain ⟨t, hc, hel, rp⟩ := clz cur.ready (regGuardOf cur hw nr) x cf enc
    rw [gprVec_of_atState hSt] at rp
    exact ⟨t, hc, hel, rp⟩

end OpStep
end CertiFFI.Card.Walk
end
