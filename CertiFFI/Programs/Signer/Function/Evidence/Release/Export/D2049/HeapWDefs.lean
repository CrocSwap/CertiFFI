/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdstU
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.LineCertS3
public import CertiFFI.Card.Rules.Release.Export.LineCert.HeapLdp

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.HeapW
set_option autoImplicit false
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.LineCertS3 (s0 x0F site1 regs1 fin1 x1F cb)
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Release CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.S3RebuildStart
open CertiFFI.Card.Rules.Release.Export.SveV1Closed
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.LineCertS3 (WithS3Facts s4F cclF pnsF)
open CertiFFI.Card.Rules.Release.Export.LineCert ( Ready)
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness (regsK)
open CertiFFI.Card.Rules.Release.Export.LineCert (SiteH MemDep MemOnly)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness (stK regsK)
open CertiFFI.Card.Rules.Release.Export.LineCert (siteReg siteRet siteBl siteLdp LdpView Ready)
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.Export.CardCycle CertiFFI.Card.Rules.Release.Export.CardNoRetry
open CertiFFI.Card.Rules.Release.Export.CardCycle

/-- The heap slot: the low byte of word 0's LDP pair at `stK true` (VA `0x48`). -/
abbrev slot : BitVec 64 := 0x48#64

/-- The heap predicate: the slot holds `0` in the EL0 read view (a concurrency `HoldsAt`
shape: memory-only, on the low-VA footprint `{slot}`). -/
abbrev heapH : Nat → State → Prop := fun _ s => Translate.el0ReadByte? s slot = some 0#8

/-- The exit heap fact: the slot still holds `0` after the line. -/
abbrev heapFin : State → Prop := fun t => Translate.el0ReadByte? t slot = some 0#8

/-- The footprint `{slot}`. -/
abbrev heapF : Nat → BitVec 64 → Prop := fun _ va => va = slot

/-- The line's site with read/descriptor separation (`HeapLdp.hstep_of_ldp`'s side condition). -/
abbrev siteR : Nat → State → Prop :=
  SiteH site1 (fun _ u => IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint u)

/-- The two-word line's sites. -/
abbrev siteL (real : Type) [SailReal real] : Nat → State → Prop := fun k u =>
  (k = 0 → LineCert.siteLdp (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 0) x0F 0 0 u ∧ u = s0) ∧
  (k = 1 → LineCert.siteLdp (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 1) x1F 1 0 u ∧
    ∃ t0, UserCycle real IsaWitness.Release.Export.FormInventory.fullInventory s0 t0 ∧ u = seeReset t0) ∧
  IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint u

/-- The two-word line's register predicate: the entry file, then X8 and X11 loaded with `0`. -/
abbrev regsL : Nat → Vector (BitVec 64) 31 → Prop := fun k g =>
  (k = 0 → g = regsK.gpr) ∧ (k = 1 → g = (regsK.gpr.setIfInBounds 8 0).setIfInBounds 11 0)

/-- The exit: X9 and X10 also loaded (with `1`, `0`). -/
abbrev finL : State → Prop := fun t =>
  t.regs.gpr = (((regsK.gpr.setIfInBounds 8 0).setIfInBounds 11 0).setIfInBounds 9 1).setIfInBounds
    10 0

/-- D2305 witness kind of `w_line_run_H`. -/
def w_line_run_H_kind : String := "synthesized"

/-- D2305 witness kind of `w_hstep_of_ldp`. -/
def w_hstep_of_ldp_kind : String := "synthesized"

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.HeapW
