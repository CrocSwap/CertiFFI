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
private theorem eqMask {a b : BitVec 64} (h : (a == b) = true) : a = b :=
  eq_of_beq h

theorem step6 (x : XA r P e k s) : (allocTable e).Block s 6 1 := by
  walk_reg x.valid
  · exact pcNext (by decide)
  · change (e.gAt 6).setIfInBounds 8 ((e.gAt 6)[8] + 0#64) = _
    rw [x8At6,BitVec.add_zero]
    rfl

theorem step7 (x : XA r P e k s) : (allocTable e).Block s 7 1 := by
  walk_reg x.valid
  · exact pcNext (by decide)
  · change (e.gAt 7).setIfInBounds 9 ((e.gAt 7)[1] + 7#64) = _
    rw [x1At7]
    rfl

theorem step8 (x : XA r P e k s) : (allocTable e).Block s 8 1 := by
  walk_reg x.valid
  · exact pcNext (by decide)
  · change (e.gAt 8).setIfInBounds 10 ((e.gAt 8)[8] + 32#64) = _
    rw [x8At8]
    rfl

theorem step9 (x : XA r P e k s) : (allocTable e).Block s 9 1 := by
  walk_reg x.valid
  · exact pcNext (by decide)
  · erw [maskX _ _ _ (by decide)]
    change (e.gAt 9).setIfInBounds 9 ((e.gAt 9)[9] &&& _) = _
    rw [x9At9]
    apply congrArg ((e.gAt 9).setIfInBounds 9)
    change (_ &&& _) = (_ &&& 0x1fffffff8#64)
    congr 1
    apply eqMask
    decide +kernel

end AllocSite
end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
end
