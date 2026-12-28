/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0TableProjections
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ReplayDispatch
open IsaWitness.Release.TwoRun.StoreFrame (Destination)
@[expose] public noncomputable section
attribute [local instance] CertiFFI.Programs.Signer.Function.Card.CTKernel.Load.signed
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.TableRecorded
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Entry CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.KitMem CertiFFI.Card.Rules.Release.TwoRun.StoreFrame
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine OSWitness.Linux
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open CT0Recorded CT0Route CT0ScIsZero
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

abbrev env := imageEnv Shared.layout Shared.args Shared.image
abbrev base := Shared.base CtTableSelect.listing
abbrev leaf := Shared.base CtFeCmov.listing

theorem world (plan : AccessPlan) (P : VA → Prop) : World env plan P :=
  ⟨imageEnv_safe (Shared.system 0).disjoint,imageEnv_det (Shared.system 0).disjoint⟩

theorem sameBase : Shared.base CtGeCmov.listing = base := by decide +kernel

theorem feCode (i : Nat) (hi : i < CtFeCmov.count) :
    env.code (fp leaf i) (CtFeCmov.words i) := by
  exact Shared.code CtFeCmov.listing (by
    rw [← Shared.complete]
    exact List.mem_iff_get.mpr ⟨⟨0,by decide⟩,rfl⟩) i hi

theorem fePut {c : Context} (hc : c.base = Shared.base) (i : Nat) (hi : i < CtFeCmov.count) :
    tablePlan c (fp leaf i) = some (CtFeCmov.operands i,8) := by
  change i < CtFeCmov.listing.count at hi
  have h := tableBound hc (l := CtFeCmov.listing) (.tail _ (.head _)) i hi
  rw [Context.pc,ite_eq_right (Nat.ne_of_lt hi),hc] at h
  exact h

theorem geCode (i : Nat) (hi : i < CtGeCmov.count) :
    env.code (gp base i) (CtGeCmov.words i) := by
  rw [← sameBase]
  exact Shared.code CtGeCmov.listing (by
    rw [← Shared.complete]
    exact List.mem_iff_get.mpr ⟨⟨23,by decide⟩,rfl⟩) i hi

theorem gePut {c : Context} (hc : c.base = Shared.base) (i : Nat) (hi : i < CtGeCmov.count) :
    tablePlan c (gp base i) = some (CtGeCmov.operands i,8) := by
  change i < CtGeCmov.listing.count at hi
  have h := tableBound hc (l := CtGeCmov.listing) (.head _) i hi
  rw [Context.pc,ite_eq_right (Nat.ne_of_lt hi),hc] at h
  rw [← sameBase]
  exact h

theorem tsCode (i : Nat) (hi : i < CtTableSelect.count) :
    env.code (CtTableSelectBlocks.pcAt base i) (CtTableSelect.words i) := by
  exact Shared.code CtTableSelect.listing (by
    rw [← Shared.complete]
    exact List.mem_iff_get.mpr ⟨⟨25,by decide⟩,rfl⟩) i hi

theorem tsPut {c : Context} (hc : c.base = Shared.base) (i : Nat) (hi : i < CtTableSelect.count) :
    tablePlan c (CtTableSelectBlocks.pcAt base i) = some (CtTableSelect.operands i,8) := by
  change i < CtTableSelect.listing.count at hi
  have h := tableBound hc (l := CtTableSelect.listing) (.tail _ (.tail _ (.head _))) i hi
  rw [Context.pc,ite_eq_right (Nat.ne_of_lt hi),hc] at h
  exact h

theorem tableCode {c : Context} (hc : c.base = Shared.base) :
    TableCode env (tablePlan c) base leaf := by
  have tc : CtTableSelectBlocks.CodeAt env base :=
    ⟨fun i hi => tsCode i (by simp [CtTableSelectBlocks.blockIndices] at hi; unfold CtTableSelect.count; omega),
      fun i hi => ⟨_,tsCode i hi⟩⟩
  have gc : CtGeCmovBlocks.CodeAt env base :=
    ⟨fun i hi => geCode i (by simp [CtGeCmovBlocks.blockIndices] at hi; unfold CtGeCmov.count; omega),
      fun i hi => ⟨_,geCode i hi⟩⟩
  refine ⟨tc,tsPut hc,?_,⟨feCode,gc,fePut hc,gePut hc,?_,?_,?_,?_⟩,?_,
    tsCode 40 (by decide),by decide +kernel,by decide +kernel⟩
  · exact ⟨tsCode 21 (by decide),⟨_,geCode 0 (by decide)⟩,continues_of_ok (by decide +kernel),
      by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨geCode 7 (by decide),⟨_,feCode 0 (by decide)⟩,continues_of_ok (by decide +kernel),
      by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨geCode 11 (by decide),⟨_,feCode 0 (by decide)⟩,continues_of_ok (by decide +kernel),
      by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · exact ⟨feCode 25 (by decide),⟨_,geCode 8 (by decide)⟩,by decide +kernel⟩
  · exact ⟨feCode 25 (by decide),⟨_,geCode 12 (by decide)⟩,by decide +kernel⟩
  · exact ⟨geCode 22 (by decide),⟨_,tsCode 22 (by decide)⟩,by decide +kernel⟩

theorem linked {c : Context} (hc : c.base = Shared.base) (P : VA → Prop)
    {a : State} (start : At env (CtTableSelectBlocks.pcAt base 0) a)
    (pre : entryPre env P base leaf a) (init : Setup c.r0 (seeReset a))
    (priv : ∀ q, P q → TagClosed env.writes q →
      Destination (fun pa => ¬ c.sec pa) (seeReset a) q 1) :
    ∃ z, Run env 1320 a z ∧ z.regs._PC = env.ret ∧ Recorded (tablePlan c) env P 1320 a z ∧
      (∀ main k, ReturningRows env P a main k) ∧ Views env P (tablePlan c) a c := by
  obtain ⟨z,r,stop,log⟩ := tableSound (world _ _) (tableCode hc) start pre
  exact ⟨z,r,stop,log,project trivial log stop Shared.k (tableCovered c) (CT0ReplayPlan.tableReplay c) init priv⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.TableRecorded
end
