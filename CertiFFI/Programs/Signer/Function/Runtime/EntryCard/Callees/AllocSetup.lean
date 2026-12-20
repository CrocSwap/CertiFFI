/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.AllocWrap
public import CertiFFI.Card.Walk.Decode

public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open SvebM1b KitL1 S3RebuildCfg CycleKeepsUserSplitPL
namespace AllocSite
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
variable {r : LaunchRecord} {P : VA → Prop} {e : Alloc.Ent} {k : LinuxK} {s : State}
theorem pcNext {i : Nat} (hi : i+1 < 27) :
    (allocTable e).pc i + 4#64 = (allocTable e).pc (i+1) := by
  change e.pcAt i + 4#64 = e.pcAt (i+1)
  rw [pcAt_lt e (by omega),pcAt_lt e hi,BitVec.add_assoc,← BitVec.ofNat_add]
  simp [Nat.mul_add]

theorem step2 (x : XA r P e k s) : (allocTable e).Block s 2 1 := by
  walk_reg x.valid
  · exact pcNext (by decide)
  · change (e.gAt 2).setIfInBounds 29 (e.fp + 0#64) = _
    rw [BitVec.add_zero]
    rfl

theorem step4 (x : XA r P e k s) : (allocTable e).Block s 4 1 := by
  walk_reg x.valid
  · exact pcNext (by decide)
  · change (e.gAt 4).setIfInBounds 1 (((e.gAt 4)[0].setWidth 32).setWidth 64) = _
    rw [x0At4]
    rfl

theorem step5 (x : XA r P e k s) : (allocTable e).Block s 5 1 := by
  walk_reg x.valid
  · exact pcNext (by decide)
  · change (e.gAt 5).setIfInBounds 19 (((e.gAt 5)[0].setWidth 32).setWidth 64) = _
    rw [x0At5]
    rfl

end AllocSite
end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
end
