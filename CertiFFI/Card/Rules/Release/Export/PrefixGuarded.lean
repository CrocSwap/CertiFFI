/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.V.Fetch
public import IsaWitness.UserView.Interface.SveV1.V

public section
namespace CertiFFI.Card.Rules.Release.Export.PrefixGuarded
open IsaWitness.Std IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions Cycle UserView
set_option autoImplicit false

open IsaWitness.ModelIface.Step.S3ExecChain (userMidFp)

private theorem copyGuard (r t : Regs) (l : Loc) (hl : l ∈ userMidFp) :
    Register.InGuardedPage.get (l.copy r t) = Register.InGuardedPage.get t := by
  simp only [userMidFp, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem restoredGuard (r t : Regs) (fp : Footprint) (sub : ∀ l ∈ fp, l ∈ userMidFp)
    (eq : fp.restore r t = r) :
    Register.InGuardedPage.get t = Register.InGuardedPage.get r := by
  induction fp generalizing t with
  | nil => exact congrArg Register.InGuardedPage.get eq
  | cons l ls ih =>
    exact (copyGuard r t l (sub l (.head _))).symm.trans
      (ih (l.copy r t) (fun k hk => sub k (.tail _ hk)) eq)

private theorem fetchRegs_guard (m : State) (pc : BitVec 64) :
    Register.InGuardedPage.get (fetchRegs m pc) = fetchGuarded m pc := by
  simp [fetchRegs, Register.InGuardedPage, Regs.ref_Bool]

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [fa : IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [ec : IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]

/-- When the instruction executes, `InGuardedPage` is the guarded bit of the page it was fetched
from, read in the state at the start of the cycle. -/
theorem prefixGuarded (s4 : Cycle.s4_fetchInstr_stmt)
    {s f x : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : FetchHyp s c acc) (reach : ReachExec s f x drawn w) :
    Register.InGuardedPage.get x.regs = fetchGuarded s s.regs._PC := by
  obtain ⟨m, rf, fetch, mid⟩ := reach
  obtain ⟨fr, ready, _, mr, mm, _, cfg, _⟩ := fetchInstrOk fa.singleAlt s4 H rf fetch
  obtain ⟨y, run, _, _, _, _, _, restore⟩ := ec.userMid_step f .__A64 w ready
  have e := (EStateM.Result.ok.inj (run.symm.trans mid)).2
  subst y
  have pc : m.regs._PC = s.regs._PC := by rw [mr]; rfl
  have mem : Translate.memOf m = Translate.memOf s := by
    first | exact mm | (funext a; simp only [Translate.memOf, mm]) | (unfold Translate.memOf; rw [mm])
  rw [restoredGuard f.regs x.regs _ (fun _ h => h) restore, fr, fetchRegs_guard, pc]
  simp only [fetchGuarded, el0FetchGuarded?, cfg, mem]

end CertiFFI.Card.Rules.Release.Export.PrefixGuarded
