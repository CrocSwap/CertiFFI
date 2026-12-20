/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.AllocTable
public import CertiFFI.Card.Walk.Return
public import CertiFFI.Card.Walk.System
public import CertiFFI.Programs.Signer.Function.Card.LessThanBitFrame

/-! D2712. From a returned walk of the warm allocation's table and its last row to the
contract's conclusion. -/
public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.CalleeSummary (AbiFrame SysFrame Resumes)
open CertiFFI.Card.Rules.Release.Export.SvebM1b (ExtraKept)
open CertiFFI.Card.Walk
open CertiFFI.Card (CardFrame PreservedV1)
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open OSWitness.Standard.SealStep
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
attribute [local instance] SveV1Closed.step_StepFacts SveV1Closed.modelFacts_ForArch

/-- The ABI frame and the extra kept registers preserve the user side's saved registers. -/
theorem preserved {s t : State} (hs : s.regs.PSTATE.EL = 0#2) (abi : AbiFrame s t)
    (ex : ExtraKept s.regs t.regs) : PreservedV1 (userSide s) (userSide t) := by
  obtain ⟨hG, hsp, ht⟩ := abi
  obtain ⟨hfc, hdit, hss, htr, htro⟩ := ex
  refine ⟨fun i h1 _ => hG i.val i.isLt h1, hsp, hfc, ?_, ?_, htr, htro⟩
  · show (if (t.regs.PSTATE.EL == 0#2) = true then t.regs.PSTATE.DIT else _) =
      (if (s.regs.PSTATE.EL == 0#2) = true then s.regs.PSTATE.DIT else _)
    rw [ht, hs]
    exact hdit
  · show (if (t.regs.PSTATE.EL == 0#2) = true then t.regs.PSTATE.SSBS else _) =
      (if (s.regs.PSTATE.EL == 0#2) = true then s.regs.PSTATE.SSBS else _)
    rw [ht, hs]
    exact hss

/-- An unchanged kernel and a low-byte frame give the card frame. -/
theorem cardFrame {r : LaunchRecord} {k : LinuxK} {s t : State} {W : VA → Prop}
    (hs : s.regs.PSTATE.EL = 0#2) (abi : AbiFrame s t) (ex : ExtraKept s.regs t.regs)
    (frame : KitMem.OwnWritesView s t W) :
    CardFrame r.os.space Low W 0 k (userSide s) k (userSide t) := by
  refine ⟨preserved hs abi ex, fun va lo out _ => ?_⟩
  have e : (userSide t).mem va = (userSide s).mem va := frame va lo out
  simp only [AddrSpaceSpec.content, e]

variable {r : LaunchRecord} {P : VA → Prop} {e : Alloc.Ent} {k : LinuxK} {s t : State}

/-- The return site of an admitted entry. -/
theorem XA.site (x : XA r P e k s) : (allocTable e).ReturnSite s where
  lr := show e.g0[30] = s.regs.gpr[30] by rw [x.entry.gpr]
  aligned := x.link.1
  low := x.link.2.1
  clear := by
    intro j hj
    have lo : e.g0[30].toNat + 4 ≤ 2 ^ 55 := x.link.2.1
    show ¬ KitMem.TagClosed e.foot (e.g0[30] + BitVec.ofNat 64 j)
    exact Table.clearOfUntagged (fun v hv => footUntagged x.ok hv)
      (by unfold KitMem.Untagged; bv_omega) (x.link.2.2.2 j hj)

/-- D2712 (a) for the warm allocation, from a returned walk and its last row. -/
theorem XA.returned (x : XA r P e k s) (ret : (allocTable e).Returned s t)
    (gpr : t.regs.gpr = e.gAt 27) (sp : t.regs.SP_EL0 = e.spAt 27)
    (view : ∀ q, KitMem.Untagged q → el0ReadByte? (seeReset t) q = e.viewAt 27 q) :
    confined r.main Alloc.warmLen e.g0[30] e.Region (fun _ => e.foot) (allocPost r e k s) k s := by
  obtain ⟨xs, ks, os, path, len, each, writes⟩ := ret.run.bounded r.main k
  have abi : AbiFrame s t := by
    refine ⟨fun i h hi => ?_, ?_, ret.el⟩
    · rw [gpr, x.entry.gpr]; exact AllocSite.saved e i h hi
    · rw [sp, x.entry.sp]; rfl
  have fr := ret.run.frame
  refine ⟨xs, ks, os, t, path, Nat.le_of_eq len, ⟨ret.el, ret.pc⟩,
    fun st mem => ⟨fun h => (each st mem).1 h.2, (each st mem).2⟩, ?_, writes⟩
  refine ⟨?_, view, ⟨abi, ret.run.sys, ret.bt, ret.quiet, ret.resumes, ret.run.vec, ret.run.extra,
    ret.run.walk, ?_⟩, cardFrame x.env.level abi ret.run.extra fr⟩
  · rw [gpr]; exact AllocSite.x0At27 e
  · intro q lo out
    rw [SvebM1b.el0_seeReset, SvebM1b.el0_seeReset]
    exact fr q lo out

/-- The contract follows from a returned walk with its last row at every admitted entry. -/
theorem allocProgress_of
    (walk : ∀ (r : LaunchRecord) (P : VA → Prop) (e : Alloc.Ent) (k : LinuxK) (s : State),
      XA r P e k s → ∃ t, (allocTable e).Returned s t ∧ (allocTable e).Row 27 t) :
    AllocProgress := by
  intro r P e k s x
  obtain ⟨t, ret, row⟩ := walk r P e k s x
  exact x.returned ret row.gpr row.sp row.view

end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
end
