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
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.FreeObj.Adrp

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

open IsaWitness.Forms.Impl.Forms
private theorem copyX (g : Vector (BitVec 64) 31) (rm rd : BitVec 5) (lt : rm.toNat < 31) :
    (LogicalShift.result .LogicalOp_ORR false
      (LogicalShift.Orr.operands ⟨1,0,rm,0,31,rd⟩) (onGpr g)).1 =
      g[rm.toNat] := by
  change 0#64 ||| (rd64G rm g <<< (0 : Nat)) = _
  rw [BitVec.shiftLeft_zero,BitVec.zero_or]
  simp only [rd64G,ite_eq_right (Nat.ne_of_lt lt),Vector.getElem?_eq_getElem lt,Option.getD_some]


theorem step9 (x : XF r P e k s) : (freeTable e).Block s 9 1 := by
  walk_reg x.valid
  · exact pcAdd (by decide) (by decide +kernel)
  · change (e.gAt 9).setIfInBounds 8 (pageOf (e.b + FreeObj.mfEntry) +
      AddressRelative.displacement true FreeObj.adrpX8O) = _
    rw [pageOf_add _ _ x.ok.bAl, BitVec.add_assoc]
    rw [show pageOf FreeObj.mfEntry + AddressRelative.displacement true FreeObj.adrpX8O =
      pageOf FreeObj.mapSlot by decide +kernel]
    rfl
  · intro v _
    exact FreeObj.Conds.off (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem step13 (x : XF r P e k s) : (freeTable e).Block s 13 1 := by
  walk_reg x.valid
  · exact pcAdd (by decide) (by decide +kernel)
  · erw [copyX _ _ _ (by decide)]
    change (e.gAt 13).setIfInBounds 1 (e.gAt 13)[0] = _
    rw [x0At13]
    rfl
  · intro v _
    exact FreeObj.Conds.off (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem step14 (x : XF r P e k s) : (freeTable e).Block s 14 1 := by
  walk_reg x.valid
  · exact pcAdd (by decide) (by decide +kernel)
  · erw [maskX _ _ _ (by decide)]
    change (e.gAt 14).setIfInBounds 9 ((e.gAt 14)[9] &&& _) = _
    rw [x9At14]
    apply congrArg ((e.gAt 14).setIfInBounds 9)
    change (_ &&& _) = (_ &&& 0x3ffffffff8#64)
    congr 1
    apply eq_of_beq
    decide +kernel
  · intro v _
    exact FreeObj.Conds.off (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end FreeSite
end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
end
