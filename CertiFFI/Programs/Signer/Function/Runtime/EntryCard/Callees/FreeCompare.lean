/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.FreeTable
public import CertiFFI.Card.Walk.Control
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.FreeFlags
public import CertiFFI.Card.Walk.MemoryDecode
public import CertiFFI.Card.Walk.Decode
public import CertiFFI.Card.Walk.Thread
public import CertiFFI.Card.Walk.Terminal
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.FreeSetup

public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open SvebM1b KitL1 S3RebuildCfg CycleKeepsUserSplitPL
namespace FreeSite
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
variable {r : LaunchRecord} {P : VA → Prop} {e : FreeObj.Ent} {k : LinuxK} {s : State}

theorem step2 (x : XF r P e k s) : (freeTable e).Block s 2 1 := by
  walk_reg x.valid
  · exact pcAdd (by decide) (by decide +kernel)
  · rw [Vector.setIfInBounds_eq_of_size_le (by decide)]
    exact gpSame (fun _ => rfl)
  · intro v fl
    have hf := negative (tagCmp (x8At2 e) 247#32 (Nat.lt_of_lt_of_le x.ok.tag (by decide))
      (by decide) fl)
    constructor <;> intro hidx <;> try exact absurd hidx (by decide)
    exact hf.1

theorem step4 (x : XF r P e k s) : (freeTable e).Block s 4 1 := by
  walk_reg x.valid
  · exact pcAdd (by decide) (by decide +kernel)
  · rw [Vector.setIfInBounds_eq_of_size_le (by decide)]
    exact gpSame (fun _ => rfl)
  · intro v fl
    have hf := negative (tagCmp (x8At4 e) 245#32 (Nat.lt_of_lt_of_le x.ok.tag (by decide))
      (by decide) fl)
    constructor <;> intro hidx <;> try exact absurd hidx (by decide)
    exact hf.2.1

theorem step6 (x : XF r P e k s) : (freeTable e).Block s 6 1 := by
  walk_reg x.valid
  · exact pcAdd (by decide) (by decide +kernel)
  · rw [Vector.setIfInBounds_eq_of_size_le (by decide)]
    exact gpSame (fun _ => rfl)
  · intro v fl
    have hf := negative (tagCmp (x8At6 e) 246#32 (Nat.lt_of_lt_of_le x.ok.tag (by decide))
      (by decide) fl)
    constructor <;> intro hidx <;> try exact absurd hidx (by decide)
    exact hf.2.2

theorem step20 (x : XF r P e k s) : (freeTable e).Block s 20 1 := by
  walk_reg x.valid
  · exact pcAdd (by decide) (by decide +kernel)
  · rw [Vector.setIfInBounds_eq_of_size_le (by decide)]
    exact gpSame (fun _ => rfl)
  · intro v fl
    exact ownerEq (g := e.gAt 20) (by rw [x8At20,x9At20,x.ok.owner]) fl

theorem step26 (x : XF r P e k s) : (freeTable e).Block s 26 1 := by
  walk_reg x.valid
  · exact pcAdd (by decide) (by decide +kernel)
  · change (e.gAt 26).setIfInBounds 8
      ((IsaWitness.ModelIface.Model.AddWithCarry ((e.gAt 26)[9].setWidth 32)
        (~~~1#32) 1#1).1.setWidth 64) = _
    rw [x9At26,BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq]
    erw [awc_sub32 e.used 1#32]
    rfl
  · intro v fl
    apply usedNZ x.ok.used2
    have eq : (e.gAt 26)[9].setWidth 32 = e.used := by
      rw [x9At26,BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq]
    rw [← eq]
    exact fl

end FreeSite
end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
end
