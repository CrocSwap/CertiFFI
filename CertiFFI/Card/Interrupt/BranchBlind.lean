/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.BranchExec

/-! The branch programs under a kernel at EL2. The top byte of a target is handled by `TCR_EL2`,
so no step looks at `TCR_EL1`. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms
open IsaWitness.Forms.Impl.Forms.Branch
open IsaWitness.Std.Regime (bit55)
set_option autoImplicit false
set_option maxRecDepth 40000

namespace Blind

private theorem kept (l : Loc) (r : Regs) : l.copy r r = r :=
  IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts.agree_refl (l := l) (r := r) l (.head _)

/-- Under a kernel at EL2 the choice about the top byte reads bits of `TCR_EL2` only. -/
private theorem topByte (r : Regs) (target : BitVec 64) (host : hostOn r = true) :
    usesTopByte r target =
      ((if bit55 target then Sail.BitVec.extractLsb (Register.TCR_EL2.get r) 38 38
          else Sail.BitVec.extractLsb (Register.TCR_EL2.get r) 37 37) == 1#1 &&
        (!featureAt r .FEAT_PAuth ||
          (if bit55 target then Sail.BitVec.extractLsb (Register.TCR_EL2.get r) 52 52
            else Sail.BitVec.extractLsb (Register.TCR_EL2.get r) 51 51) == 0#1)) := by
  let pick (on : Bool) : Bool :=
    let tcr := if on then Register.TCR_EL2.get r else Register.TCR_EL1.get r
    (if on then (if bit55 target then Sail.BitVec.extractLsb tcr 38 38 else Sail.BitVec.extractLsb tcr 37 37)
      else (if bit55 target then Sail.BitVec.extractLsb tcr 38 38 else Sail.BitVec.extractLsb tcr 37 37)) == 1#1 &&
      (!featureAt r .FEAT_PAuth ||
        (if on then (if bit55 target then Sail.BitVec.extractLsb tcr 52 52 else Sail.BitVec.extractLsb tcr 51 51)
          else (if bit55 target then Sail.BitVec.extractLsb tcr 52 52 else Sail.BitVec.extractLsb tcr 51 51)) == 0#1)
  exact (show usesTopByte r target = pick (hostOn r) from rfl).trans (congrArg pick host)

theorem address (r : Regs) (v w target : BitVec 64) (host : hostOn r = true) :
    normalizedAddress (guestSet v w r) target = normalizedAddress r target := by
  have same : usesTopByte (guestSet v w r) target = usesTopByte r target :=
    (topByte _ target ((hostOn_guestSet v w r).trans host)).trans (topByte r target host).symm
  unfold normalizedAddress
  rw [same]

theorem target (addr : BitVec 64) : Blind (writeTarget addr) := by
  refine .setRegs (fun _ _ _ _ _ _ _ _ l hl => ?_) .done
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl <;> simp [Loc.copy]

theorem taken (tg : BitVec 64) (kind : BranchType) (c : Bool) : Blind (branchProg tg kind c) := by
  have next (addr : BitVec 64) : Blind (IsaWitness.Forms.Impl.SimdAccess.testRegs
      (fun r => featureAt r .FEAT_SPE)
      (.call (fun _ => .profile (.speBranch tg kind c true)) fun _ => writeTarget addr)
      (writeTarget addr)) :=
    .test (fun _ _ _ _ => rfl) (.call (fun _ _ _ _ => rfl) fun _ => target addr) (target addr)
  refine .setRegs (fun _ _ _ _ _ _ _ _ l hl => ?_) (.skip (fun _ _ _ _ => rfl)
    (.peek (fun r v w host => address r v w tg host) fun addr =>
      .test (fun _ _ _ _ => rfl) (.call (fun _ _ _ _ => rfl) fun _ => next addr) (next addr)))
  simp only [List.mem_singleton] at hl
  subst hl
  simp [Loc.copy,Register.Branchtypetaken]

theorem notTaken : Blind Cond.notTaken :=
  .test (fun _ _ _ _ => rfl) (.choose fun _ => .call (fun _ _ _ _ => rfl) fun _ => .done) .done

theorem jump (imm : BitVec 26) : Blind (B.program imm) :=
  .peek (fun _ _ _ _ => rfl) fun _ => taken _ _ _

theorem compare (x : CBZ.Fields) : Blind (CBZ.exec.prog x) :=
  .test (fun _ _ _ _ => rfl) (.peek (fun _ _ _ _ => rfl) fun _ => taken _ _ _) notTaken

theorem compareNonzero (x : CBNZ.Fields) : Blind (CBNZ.exec.prog x) :=
  .test (fun _ _ _ _ => rfl) (.peek (fun _ _ _ _ => rfl) fun _ => taken _ _ _) notTaken

theorem bitTest (value b5 : BitVec 1) (b40 rt : BitVec 5) (imm : BitVec 14) :
    Blind (BitTest.program value b5 b40 rt imm) :=
  .test (fun _ _ _ _ => rfl) (.peek (fun _ _ _ _ => rfl) fun _ => taken _ _ _) notTaken

theorem cond (x : BCond.Fields) : Blind (BCond.exec.prog x) :=
  .bump (.test (fun _ _ _ _ => rfl) (.peek (fun _ _ _ _ => rfl) fun _ => taken _ _ _) notTaken)

theorem link (imm : BitVec 26) : Blind (BL.program imm) := by
  have rest : Blind (BL.linkAndBranch imm) := by
    refine .peek (fun _ _ _ _ => rfl) fun addr => .setRegs (fun _ r _ _ _ _ _ _ l hl => ?_)
      (.peek (fun _ _ _ _ => rfl) fun _ => taken _ _ _)
    simp only [List.mem_singleton] at hl
    subst hl
    exact kept (.gpr 30) (Register.R30.set addr r)
  exact .skip (fun _ _ _ _ => rfl) (.test (fun _ _ _ _ => rfl)
    (.peek (fun _ _ _ _ => rfl) fun _ => .call (fun _ _ _ _ => rfl) fun _ => rest) rest)

theorem ret (x : RET.Fields) : Blind (RET.exec.prog x) := by
  have done (addr : BitVec 64) : Blind (Return.tail addr) := by
    refine .setRegs (fun _ _ _ _ _ _ _ _ l hl => ?_) (taken _ _ _)
    simp only [List.mem_singleton] at hl
    subst hl
    simp [Loc.copy,Register.BTypeNext]
  refine .bump (.peek (fun _ _ _ _ => rfl) fun _ => .skip (fun _ _ _ _ => rfl)
    (.test (fun _ _ _ _ => rfl) (.call (fun _ _ _ _ => rfl) fun addr => .bump
      (.setRegs (fun _ r _ _ _ _ _ _ l hl => ?_) (done addr))) (done _)))
  simp only [List.mem_singleton] at hl
  subst hl
  exact kept (.bBitVec_64 .GCSPR_EL0) (IsaWitness.Forms.Impl.Memory.advanceEl0GcsRegs r)

end Blind
end CertiFFI.Card.Interrupt
end
