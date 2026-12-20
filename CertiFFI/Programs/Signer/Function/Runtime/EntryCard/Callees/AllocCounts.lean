/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.AllocWrap
public import CertiFFI.Card.Walk.Decode
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.AllocSetup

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

theorem step11 (x : XA r P e k s) : (allocTable e).Block s 11 1 := by
  walk_reg x.valid
  · exact pcNext (by decide)
  · change (e.gAt 11).setIfInBounds 9 ((e.gAt 11)[8] + (e.gAt 11)[9]) = _
    rw [x8At11,x9At11]
    rfl

theorem step12 (x : XA r P e k s) : (allocTable e).Block s 12 1 := by
  walk_reg x.valid
  · exact pcNext (by decide)
  · change (e.gAt 12).setIfInBounds 11 ((e.gAt 12)[11] + 1#64) = _
    rw [x11At12]
    rfl

theorem step21 (x : XA r P e k s) : (allocTable e).Block s 21 1 := by
  walk_reg x.valid
  · exact pcNext (by decide)
  · change (e.gAt 21).setIfInBounds 8 (((e.gAt 21)[10].setWidth 32 + 1#32).setWidth 64) = _
    rw [x10At21,BitVec.setWidth_setWidth_of_le e.used (by decide : 32 ≤ 64),BitVec.setWidth_eq]
    rfl

end AllocSite
end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
end
