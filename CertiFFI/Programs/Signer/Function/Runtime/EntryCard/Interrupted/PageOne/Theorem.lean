/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.Machine
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.ReturnRound
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.RecordedRun
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.ReturnCycle
public import CertiFFI.Card.Bridge.Std.MemModel.Variant

/-! The pair `mov x0, x1; ret`, interrupted any number of times between its instructions. -/

open IsaWitness.Release.Export.S3RebuildCfg (avoidLocs_sub rebuildAvoid rebuildLocs rebuildLocs_end rebuildLocs_reach rebuildLocs_sub)
open IsaWitness.Release.Export.SvebM1b (calls_of_btiL)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.SvebM1b (formAvoidsOkPL_of_checkL)
@[expose] public noncomputable section
open CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Interrupt.Entry.Interrupted

open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open Sail ArmFull ArmFull.Functions
open IsaWitness.Forms.Impl
open IsaWitness.Release.Export.FormInventory (fullInventory)
open OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 300000
open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
local notation "I₀" => (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2)
  (V := IsaWitness.Release.Export.FormInventory.quiet))

attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Facts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecSet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecChain
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Fetch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_EndOfDecode
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_UserEndFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3Undef
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3ProfileOff
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Interrupt
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3SyncEnd
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr
open IsaWitness.Release.Export.CodeFetchView (codeWord)
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open S3Rebuild IsaWitness.Release.Export.S3RebuildCfg.CfgCarry

local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  IsaWitness.Release.s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl
open Forms.LogicalShift S3RebuildStart CycleKeepsUserOk
open IsaWitness.Release.Export.CodeFetchView (CodeAtPC)

open CertiFFI.Programs.Signer.Runtime.Seal
open CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Walk CertiFFI.Card.Interrupt
open OSWitness.Standard OSWitness.Linux
open IsaWitness.Std (State)
open IsaWitness.Chip
open IsaWitness.Forms.Impl.Forms
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)

open CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
open IsaWitness.Cycle.Proof.User.Translation (ReadDescDisjoint)

open CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join (kernel record)
open CertiFFI.Programs.Signer.Runtime (SignerFootprint)
open IsaWitness.Std.Regime IsaWitness.Release.Export.Assumptions

open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Standard OSWitness.Deploy
open OSWitness.Standard.SealStep OSWitness.Deploy.MemLink OSWitness.Standard.SealHardware
open IsaWitness.Std.MemModel CertiFFI.Card.Interrupt
open CertiFFI.Programs.Signer.Runtime.Seal.Evidence

open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety

open CertiFFI.Card.Interrupt (Interrupts)

theorem backOf {s1 t : State} (mov : SailCycleV42 Rat sB s1) (e : Evaluated s1 t) : Back s1 t := by
  obtain ⟨stand, _, view, keys, irq⟩ := pageReturn mov e
  exact ⟨e.resume, view, keys, irq, stand⟩

/-- What the caller and the system provide holds at the start state. -/
theorem entryHolds : Interrupted.Entry P kernel sB where
  core := ⟨_, startCore⟩
  chip := by rw [sB_reset]; exact sB_chip
  os := by rw [sB_reset]; exact sB_os
  «run» := by rw [sB_reset]; exact sB_run
  host := by
    rw [sB_reset]
    have hc : CertiFFI.Card.Interrupt.Entry.HostCfg (seeReset sB) := by
      rw [sB_mk]; exact host _
    rw [sB_reset] at hc; exact hc
  access := sB_access

/-- The conditions of page one on the machine, from the shared construction. -/
theorem physicalOf {D : DeploymentConstraints record.os} {M : RealSys} {C : ChipMemConfig}
    (m : Machine record D P controls M C) : Interrupted.Physical record P D M C sB :=
  ⟨m.shape, m.isa, m.labels, m.c2, m.single, m.y⟩

/-- The state after the return differs from the interrupted one only in hidden records. -/
theorem sameUser {s1 t : State} (mov : SailCycleV42 Rat sB s1) (e : Evaluated s1 t) :
    userSide t = userSide s1 := (pageReturn mov e).2.2.1
/-! ## The state after the return is not the interrupted one -/
open CertiFFI.Card.Rules.Release.Export.SvebM1b in
section
def eLocs : List Loc := rebuildLocs ++ [.bBitVec_1 .EventRegister]
def eAvoid : List Loc := rebuildAvoid ++ [.bBitVec_1 .EventRegister]
theorem eSub : ∀ l ∈ eLocs, l ∈ eAvoid := by
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · exact List.mem_append_left _ (rebuildLocs_sub l h)
  · exact List.mem_append_right _ h
theorem eReach : ∀ l ∈ eLocs,
    ∀ x ∈ IsaWitness.Std.Cycle.InstrFrame.prefixFp ++ IsaWitness.Std.Cycle.InstrFrame.fetchFp ++
    IsaWitness.ModelIface.Step.S3ExecChain.userMidFp, x.overlaps l = false := by
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · exact rebuildLocs_reach l h
  · cases List.mem_singleton.mp h; decide +kernel
theorem eEnd : ∀ l ∈ eLocs, ∀ x ∈ IsaWitness.Std.Cycle.InstrFrame.endFp, x.overlaps l = false := by
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · exact rebuildLocs_end l h
  · cases List.mem_singleton.mp h; decide +kernel
theorem movAvoidsE : FormAvoidsOkPL @scallPT userPcall fullInventory eAvoid movWord :=
  formAvoidsOkPL_of_checkL (by decide +kernel) (calls_of_btiL (by decide +kernel))
/-- `mov` does not touch the event register. -/
theorem keepsEvent {s1 : State} (mov : SailCycleV42 Rat sB s1) :
    s1.regs.bank_BitVec_1 .EventRegister = sB.regs.bank_BitVec_1 .EventRegister := by
  obtain ⟨t, cyc, _, post⟩ := movCycle (tid :=
    0) startAt sB_ret startFacts (fun j hj => covers j (by omega))
  have e : t = s1 := by
    unfold SailCycleV42 at cyc mov
    rw [cyc] at mov
    cases mov; rfl
  subst e
  obtain ⟨c, a, f, B⟩ := startAt.ready.start
  have ag : Agree eLocs (seeReset sB).regs t.regs :=
    IsaWitness.Release.Export.TwoRunCycleKeep.cycle_keeps_outside eReach eEnd B
      (fun l hl => List.mem_append_left _ (avoidLocs_sub l hl)) eSub movAvoidsE post.cycle
  rw [sB_reset] at ag
  have h := congrArg (fun r : Regs => r.bank_BitVec_1 .EventRegister)
    (ag (.bBitVec_1 .EventRegister) (List.mem_append_right _ (by simp)))
  simpa [Loc.copy] using h.symm
end

/-- After the kernel's return the state is a different one: the return sets the event register. -/
theorem differs {s1 t : State} (mov : SailCycleV42 Rat sB s1) (e : Evaluated s1 t) : t ≠ s1 := by
  intro same
  obtain ⟨elr, spsr, sp, regs⟩ := e.regs
  have k := keepsEvent mov
  have w : ∀ (r : Regs) ed,
    (AfterReturn.written r elr spsr sp ed).bank_BitVec_1 .EventRegister = 1#1 :=
    fun _ _ => rfl
  rw [← same, regs, w, sB_regs] at k
  have no : (1#1 : BitVec 1) ≠ s0.regs.bank_BitVec_1 .EventRegister := by decide +kernel
  exact no k

/-- The features of the start state. -/
def features : ArmFull.Feature → Bool := featureAt sB.regs
/-- The deployment constraints as a closed term: the V1 deployment with the start state's features,
the empty program path, the empty buffer list, and every run admitted. -/
def D₀ : DeploymentConstraints record.os :=
  CertiFFI.Programs.Signer.Runtime.signerD record [] (fun _ => []) features (fun _ => True)

theorem startX1 : sB.regs.gpr[1] = 42#64 := by
  have g : sB.regs.gpr = Vector.ofFn pairX := by rw [sB_regs]; exact s0_gpr
  have h1 : (Vector.ofFn pairX)[1] = pairX ⟨1, by decide⟩ := Vector.getElem_ofFn _
  simp only [g]; exact h1

/-- The four added bytes lie in the declared memory. -/
theorem eretDeclared : ∀ j < 4, P (0x510800#64 + BitVec.ofNat 64 j) := by
  intro j hj
  apply CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join.inFoot
  have b : (List.range 4).all (fun j => decide
    ((0x510800#64 + BitVec.ofNat 64 j).toNat < 0x50000000)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp b j (List.mem_range.mpr hj))

/-- `sB` meets the entry conditions, with X1 = 42.

There is one machine that meets every condition of the claim. On it, for every `n`, `mov x0, x1; ret`
is interrupted `n` times between its two instructions and returns. The end agrees with `dst`, and X0 is
the X1 of the call. Here `dst` is the end of the uninterrupted run of both instructions from `sB`. That
run is in the statement.

`s1` and `t` are states of this run. The step after `mov` begins in `s1`, and every interrupt step ends
in `t`. So the first interrupt changes the machine's state (`t ≠ s1`) and not the user's side of it.
From the second interrupt on, the return leaves the same state `t` that the interrupt met.

`P` is the signer's declared memory `SignerFootprint record`. `P`, `record`, `kernel` and `sB` are the
same terms in the entry conditions, in the machine, in the runs and in the final comparison.

The four ERET bytes at 0x510800 lie INSIDE `P` (`eretDeclared`): the program may read them, and they are
part of `sB`. `Interrupted.Entry` (`entryHolds`) contains `AccessOK` for `P` and the kernel at `sB`. That
is for the memory with these bytes (`sB_access`, true for every declared set).

Artificial:
- the four added bytes, which are not in the shipped program;
- there is no interrupt handler, only entry and return;
- the clearing of the pending interrupt is chosen;
- the deployment `D₀` admits every run, with an empty program path and an empty buffer list. -/
theorem interrupted :
    Interrupted.Entry P kernel sB ∧ sB.regs._PC = pcA ∧ sB.regs.gpr[1] = 42#64 ∧
    ∃ s1 t : State, SailCycleV42 Rat sB s1 ∧ t ≠ s1 ∧ userSide t = userSide s1 ∧
    ∃ M : RealSys, Interrupted.Physical record P D₀ M IsaWitness.Chip.GB10.MemModel.gb10MemConfig sB
      ∧ ∃ dst : State,
      CertiFFI.Card.Walk.Region.Run Pair.env 2 sB dst ∧ dst.regs._PC = Pair.env.ret ∧
        CertiFFI.Card.Walk.OpStep.atSnap sB (Pair.result sB) dst ∧ ∀ n,
      ∃ xs ks ls u, RealPath M kernel sB xs ks ls kernel u ∧ Fetches xs ls ∧
        arrivals xs (ls.map Prod.snd) = n ∧ Interrupts n [.user] [.user] xs (ls.map Prod.snd) ∧
        CardReturned entry u ∧ (∀ st ∈ xs, ¬ CardReturned entry st.pre) ∧
          u.regs.gpr[0] = sB.regs.gpr[1] ∧
        CertiFFI.Card.Interrupt.Entry.Same P kernel dst kernel u ∧
        attempts (fun _ _ => False) xs (ls.map Prod.snd) ∧
        xs[1]?.map RunStep.pre = some s1 ∧
        ∀ a ∈ List.zip xs (ls.map Prod.snd), ∀ e, a.2 = .entry e → a.1.post = t := by
  obtain ⟨s1, mov⟩ := afterMov.1
  obtain ⟨t, e⟩ := pageOneReturns mov
  obtain ⟨M, m, runs⟩ := joint D₀ IsaWitness.Chip.GB10.MemModel.gb10MemConfig mov (backOf mov e)
  obtain ⟨dst, ran, log, ret, snap⟩ := Pair.recorded
  have all := Interrupted.interrupted (r := record) (P :=
    P) Pair.safe trivial Pair.atStart Pair.declared
    (fun _ h => h.elim) Pair.retries entryHolds log ret
  have phys := physicalOf m
  refine ⟨entryHolds, sB_pc, startX1, s1, t, mov, differs mov e, sameUser mov e, M, phys, dst, ran,
    ret, snap, fun n => ?_⟩
  obtain ⟨xs, ks, ls, u, path, fetch, count, turns, back, first, value, begins, ends⟩ := runs n
  obtain ⟨same, wrote⟩ := all D₀ M _ phys xs ks ls kernel u path fetch back first
  exact ⟨xs, ks, ls, u, path, fetch, count, turns, back, first, value.trans startX1.symm, same,
    wrote, begins, ends⟩
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne
