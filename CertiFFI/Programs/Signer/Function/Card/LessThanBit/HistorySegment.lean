/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.HistoryEnv
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.HistoryWindow
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferJoin
public import CertiFFI.Programs.Signer.Function.Deploy.ContractClaims
public import CertiFFI.Programs.Signer.Function.Deploy.TrustVGNC

/-! From the current suffix state to the pre-action endpoint.
The step into i+1 uses the prior system facts at i. Memory, translation
and fetch scope are checked at the actual endpoint after the environment. -/
public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
open CertiFFI.Programs.Signer.Function.Deploy
open OSWitness.Contract OSWitness.Standard OSWitness.Deploy OSWitness.Deploy.MemLink
open OSWitness.Machine OSWitness.Linux
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false

variable {vvar vdso : OSWitness.Machine.VA}
  {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
  {real : Type} [Sail.SailReal real] {D : DeploymentConstraints (linuxOS vvar vdso fa)}
  {tidOf : Nat → Nat} {main : Nat} {s0 a b : State} {kS ka kb : LinuxK}
  {seq : List RunStep} {ks vs : List LinuxK} {x : RealRun} {i0 i : Nat}
  {F : OSWitness.Machine.VA → Prop} {base pa pb ret : BitVec 64}
  {cyc : List RunStep → Nat → RunStep → Prop}

theorem segEnds_predT
    (run : SeqRunKFromWith (linuxOS vvar vdso fa) real D tidOf cyc main s0 kS seq ks)
    (view : SuffixViewAt (linuxOS vvar vdso fa) real D tidOf main x s0 kS seq ks vs)
    (prior : ∀ s, InWindowS main s0 seq i0 ret i → sufPrev main s0 seq i = some s →
      s.regs.PSTATE.EL = 0#2 → CardEntryS base pa pb s)
    (lo : i0 ≤ i) (win : InWindowS main s0 seq i0 ret (i + 1))
    (ends : SegEnds main s0 seq ks i ka a kb b)
    (changed : ka ≠ kb ∨ b.mem ≠ a.mem →
      (∀ va, F va → ¬ ka.lazyFree va) ∧
      (∀ r, ka.rseqReg (tidOf main) = some r → ∀ va, F va →
        ¬ InBuffersT (linuxRseq r.1).kernelFields va) ∧
      (∀ va, F va → ∀ w, VvarByte ka w → ¬ TagAlias w va))
    (ram : DataMemoryBacked (seeReset b))
    (rdd : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset b))
    (leafA : ∀ j < 32, (Translate.el0ReadByte? (seeReset b) (pa + 8 + BitVec.ofNat 64 j)).isSome →
      IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset b) (pa + 8 + BitVec.ofNat 64 j))
    (leafB : ∀ j < 32, (Translate.el0ReadByte? (seeReset b) (pb + 8 + BitVec.ofNat 64 j)).isSome →
      IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset b) (pb + 8 + BitVec.ofNat 64 j))
    (resident : ResidentX base pa pb b) :
    PredT (linuxOS vvar vdso fa) F base pa pb ka a kb b := by
  intro el
  have mainStep := run.2.2.2.2.1
  have chain := segEnds_chain mainStep view ends
  have prev := (segEnds_positions mainStep ends).2.1
  have current : InWindowS main s0 seq i0 ret i :=
    ⟨lo, fun j s start before hs => win.2 j s start (by omega) hs⟩
  have el0 : a.regs.PSTATE.EL = 0#2 := by
    obtain ⟨_, regs⟩ := envChain_regs chain
    rw [regs] at el; exact el
  have entry := prior a current prev el0
  refine ⟨EntryTransfer.at_segment entry chain ram rdd leafA leafB, resident, ?_⟩
  by_cases same : ka = kb ∧ b.mem = a.mem
  · obtain ⟨rfl, hm⟩ := same
    rw [PendFacts.userSide_of_pend (envChain_regs chain) hm]
    exact viewKept_same ⟨rfl, rfl⟩
  · obtain ⟨lazy, rseq, sep⟩ := changed (by
      by_cases eq : ka = kb
      · exact .inr fun hm => same ⟨eq, hm⟩
      · exact .inl eq)
    exact segEnds_viewKept run ends lazy rseq sep

/-- The guarded deployment route uses the same pre-action endpoint and
the original window sets. Write permission remains part of RangeOK. -/
theorem segEnds_predW {W : WinSpec} {u : UserSide}
    (run : SeqRunKFromWith (linuxOS vvar vdso fa) real D tidOf cyc main s0 kS seq ks)
    (ends : SegEnds main s0 seq ks i ka a kb b)
    (lazy : ∀ va, W.F u va → ¬ ka.lazyFree va)
    (rseq : ∀ r, ka.rseqReg (tidOf main) = some r → ∀ va, W.F u va →
      ¬ InBuffersT (linuxRseq r.1).kernelFields va)
    (sep : ∀ va, W.F u va → ∀ w, VvarByte ka w → ¬ TagAlias w va)
    (regs : SysCfgR b) (mem : SysCfgM b)
    (ranges : RangeOK (W.Rd u) (W.Rx u) (W.Rw u) b) :
    PredW (linuxOS vvar vdso fa) W u ka a kb b :=
  fun _ => ⟨regs, mem, ranges, segEnds_viewKept run ends lazy rseq sep⟩

/-- Specialize a family window at its fixed entry. -/
theorem family_predicate {O : OSContract} {E : Type} {Entry : E → UserSide → Prop}
    {lb : BitVec 64} {off : Nat} {retOf : E → OSWitness.Machine.VA}
    {Rd Rx Rw footprint : E → OSWitness.Machine.VA → Prop} {e : E} {u : UserSide}
    {Sys : E → State → Prop} {k l : O.K}
    (repack : GRepack Rd Rx Rw Sys)
    (good : PredW O (gWin lb off Entry retOf Rd Rx Rw footprint e) u k a l b) :
    PredTG O footprint Sys e k a l b := by
  intro el
  obtain ⟨regs, mem, ranges, kept⟩ := good el
  exact ⟨repack e b regs mem ranges, kept⟩

/-- Use the action selected by this suffix view. The record after the
step belongs to the action, while the predicate reads its input record. -/
theorem ownStepW_at_segment {s' : State} {k' : LinuxK}
    {P : LinuxK → State → LinuxK → State → Prop}
    (view : SuffixViewAt (linuxOS vvar vdso fa) real D tidOf main x s0 kS seq ks vs)
    (prev : sufPrev main s0 seq i = some a) (post : (threadStates seq main)[i]? = some s')
    (before : vs[i]? = some ka) (after : vs[i + 1]? = some k')
    (good : ∀ l p, SegEnds main s0 seq ks i ka a l p → P ka a l p) :
    OwnStepW (linuxOS vvar vdso fa) P real D (tidOf main) ka a k' s' := by
  have ha : (s0 :: threadStates seq main)[i]? = some a := by cases i <;> exact prev
  obtain ⟨l, p, chain, ends, action⟩ := view.2.2.2.2.2.1 i a s' ka k' ha post before after
  exact ⟨l, p, chain, good l p ends, action⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.History
end
