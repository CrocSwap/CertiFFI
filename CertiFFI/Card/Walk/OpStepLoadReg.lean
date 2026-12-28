/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.OpStepMem
public import CertiFFI.Card.Walk.RegOffset

@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.OpStep
open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk
open CertiFFI.Card.Walk.Region
open KitMem S3Rebuild S3RebuildCfg SvebM1b CycleKeepsUser
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Forms.Impl.Forms.LoadStore
open IsaWitness.Forms.Impl.LdstKit (dbytes pbytes2 storeData loadVal)
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step
open KitLoadReg
set_option autoImplicit false
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

/-- Read and extend the index from the snapshot before writing the destination. -/
def regOffsetG (rm : BitVec 5) (opt : BitVec 3) (shift : Nat)
    (g : Vector (BitVec 64) 31) : BitVec 64 :=
  AddSubExtend.regValue (AddSubExtend.kind opt) shift (IsaWitness.Release.Export.KitL1.rd64G rm g)

theorem stepLdrRegTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : LdrReg.Fields) (d : BitVec (dbytes (LdrReg.dsz x) * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdrReg.form)
    (enc : LdrReg.encode x = w)
    (rt : x.Rt.toNat ≠ 31)
    (opt : x.opt.getLsbD 1 = true)
    (rn : x.Rn.toNat ≠ 31) (rm : x.Rm.toNat ≠ 31)
    (addr : baseOf g sp x.Rn + regOffsetG x.Rm x.opt (LdrReg.shiftOf x) g = b)
    (sz : Table.Width (dbytes (LdrReg.dsz x)))
    (al : Mem.Store.isAligned b (dbytes (LdrReg.dsz x)) = true)
    (read : ReadOK s₀ V b (dbytes (LdrReg.dsz x)) d) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rt.toNat
        (loadVal (LdrReg.dsz x) (LdrReg.regsz x) false (Sail.BitVec.castWidth d))) sp fl V) :=
  contractOfLoadTimed good det mem nextMem hw hnext fun s _ cur hSt => by
    have offset : regOff x.Rm (AddSubExtend.kind x.opt) (LdrReg.shiftOf x) (seeReset s).regs =
        regOffsetG x.Rm x.opt (LdrReg.shiftOf x) g := by
      rw [← hSt.2.1]
      rfl
    obtain ⟨t, hc, hel, lp⟩ := ldrReg cur.ready x cf enc opt rn rt rm d cur.bt (by
      rw [offset]
      exact loadView_of_atState cur hw nr hSt addr (fun h => (rn h).elim) sz read al)
    exact ⟨t, hc, hel, lp.toLoad⟩

end CertiFFI.Card.Walk.OpStep
end
