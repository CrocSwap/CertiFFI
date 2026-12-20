/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.EntryCT0Run
public import CertiFFI.Programs.Signer.Function.Card.EntryCT0Obs
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Actual
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Initial
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.TraceBinding

/-! # CT0 entry card, part (b): actual runs, and the contract

Each actual first return of an X entry is classified against its uninterrupted reference
(`simulateC`). Every retiring step is one Sail cycle from a state synchronised with comparator word
`j`. `RetireAcc A` says that such a cycle logs the data accesses `A j pa pb`; it is B3 of D2781.
Then the program observations of every actual first return are the fixed list
`(start + 4j, A j pa pb)` for `j < 35`. This depends on the entry only through `pa`, `pb` and
the code line, which the two X entries share. -/

@[expose] public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.CT0
open OSWitness.Contract OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard OSWitness.Standard.SealStep OSWitness.Deploy.MemLink
open OSWitness.Standard.SealHardware
open IsaWitness.Std (State)
open IsaWitness.Std.Leak
open IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
open CertiFFI.Card.Rules.Std.Cycle (RunG)
open IsaWitness.Std.Cycle (UserCycle)
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open CertiFFI.Card.Interrupt (MachineProfile)
set_option autoImplicit false

/-- B3 of D2781 (b): a cycle from an actual state synchronised with comparator word `j` that
moves the user-view PC (a user cycle, or an exception step that retired before handoff) logs
exactly the data accesses `A j pa pb`. -/
def RetireAcc (A : Nat → BitVec 64 → BitVec 64 → List ProgItem) : Prop :=
  ∀ (r : LaunchRecord) (e : LArgs) (k : LinuxK) (s : State), (XL r e k s ∧ OnCore s) →
    InitialAccess r k s → ∀ (j : Nat), j < 35 → ∀ (p pn : State),
    RunG (UserCycle Rat Words.invNoLs64) j s p → RunG (UserCycle Rat Words.invNoLs64) (j + 1) s pn →
    ∀ (l : LinuxK) (a a' : State), entryConfig r (SignerFootprint r) (MachineProfile s) l a →
    userRegs p = userRegs a →
    (∀ v, TagClosed (SignerFootprint r) v → content l a v = content k p v ∨
      content l a v = content k pn v) →
    a.regs.PSTATE.EL = 0#2 → NoResidual.AtFetch a → SailCycleV42 Rat a a' →
    (userRegs a').pc ≠ a.regs._PC →
    (eventDelta a a').filterMap (fun ev => progItem (ObsItem.ofEvent ev)) = A j e.pa e.pb

/-- The word index of a PC on the line. -/
def wordIdx (start pc : BitVec 64) : Nat := (pc - start).toNat / 4

theorem wordIdx_at (start : BitVec 64) {j : Nat} (hj : j < 35) :
    wordIdx start (start + BitVec.ofNat 64 (4 * j)) = j := by
  unfold wordIdx
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  omega

private theorem pcOfEL {s : State} (el : s.regs.PSTATE.EL = 0#2) : (userRegs s).pc = s.regs._PC := by
  simp only [userRegs, IsaWitness.Std.UserView.projRegs, el, beq_self_eq_true, ite_true]

variable {r : LaunchRecord}

/-- One side: every actual first return has the fixed program observations. -/
theorem sideObs {A : Nat → BitVec 64 → BitVec 64 → List ProgItem} (acc : RetireAcc A)
    {e : LArgs} {k : LinuxK} {s : State} {M : RealSys} {D : DeploymentConstraints r.os}
    {C : IsaWitness.Std.MemModel.ChipMemConfig}
    (x : XL r e k s ∧ OnCore s) (access : InitialAccess r k s) (phys : Physical r D M C s)
    (top : Orig OEL0 OTT
      (ArmFull.Functions.__TopLevel (real := Rat) () : IsaWitness.Std.Kit.Closure.M Unit))
    {xs : List RunStep} {ls : List (Option CycleObs × V1ProcessFrame.Source)}
    (rf : RealFirst M k s e.ret xs ls) :
    progObs xs ls = (List.range 35).map
      (fun j => (ltbImg.start r.base + BitVec.ofNat 64 (4 * j), A j e.pa e.pb)) := by
  have live := phys.bind x.2 top
  obtain ⟨xl, _, chip⟩ := x
  obtain ⟨cfg, cover⟩ := xl.initial chip access
  obtain ⟨ks, l, t, path, fetch, done, first⟩ := rf
  have actual := live.project path fetch
  obtain ⟨ps, rk, ro, z, ref, -, ret, early, -⟩ := lessThanBit r e k s xl
  have moves := refMoves xl ref ret early
  obtain ⟨m, -, -⟩ := simulateC actual done first ref ret early moves
    ((coverage_iff_supported ref ret early).mp cover) cfg cfg ⟨rfl, fun _ _ => .inl rfl⟩
  obtain ⟨len, each⟩ := refIndexed xl ref ret early
  let F : RunStep → BitVec 64 × List ProgItem := fun p =>
    (p.pre.regs._PC, A (wordIdx (ltbImg.start r.base) p.pre.regs._PC) e.pa e.pb)
  have obs : ∀ p l st o q e', p ∈ ps →
      CommitAt r D (SignerFootprint r) (entryConfig r (SignerFootprint r) (MachineProfile s))
        k p l st o q e' → retireObs st.pre e' = F p := by
    intro p l st o q e' mem c
    obtain ⟨cfgSt, cand, fa, el, near, rret, ⟨m', same'⟩, -⟩ := c
    obtain ⟨j, hj', hp⟩ := List.mem_iff_getElem.mp mem
    have hj : j < 35 := len ▸ hj'
    obtain ⟨pre, post⟩ := each j hj'
    rw [hp] at pre post
    have pel : p.pre.regs.PSTATE.EL = 0#2 := runG_end_el pre xl.env.level
    have qel : p.post.regs.PSTATE.EL = 0#2 := runG_end_el post xl.env.level
    have stPC : st.pre.regs._PC = p.pre.regs._PC := by
      rw [← pcOfEL el, ← pcOfEL pel, near.regs]
    have pcj : p.pre.regs._PC = ltbImg.start r.base + BitVec.ofNat 64 (4 * j) :=
      (Comparator.prefix_at (hypOf xl) hj pre).1
    have retired : (userRegs e').pc ≠ st.pre.regs._PC := by
      rw [← same'.regs, pcOfEL qel, stPC]
      exact moves p mem
    have kind : o = .user ∨ ∃ t, o = .entry t := by
      cases o with
      | user => exact .inl rfl
      | entry t => exact .inr ⟨t, rfl⟩
      | _ => simp [retiredAt] at rret
    have cyc : SailCycleV42 Rat st.pre e' := by
      rcases cand with ⟨rfl, _, _, _, _, cy, _, _⟩ | ⟨ne, _, _, laws, _⟩
      · simp only [retiredAt, Option.some.injEq] at rret
        rw [← rret]; exact cy
      · rcases kind with rfl | ⟨t, rfl⟩
        · exact (ne rfl).elim
        · have ent : EntryStep Rat st.pre t := laws.2.1
          simp only [retiredAt] at rret
          split at rret
          · cases rret; exact ent.1
          · cases rret
    have bytes : ∀ v, TagClosed (SignerFootprint r) v →
        content l st.pre v = content k p.pre v ∨ content l st.pre v = content k p.post v := by
      intro v hv
      rcases near.bytes v hv with h | ⟨p', rest, eq, h⟩
      · exact .inl h
      · cases eq; exact .inr h
    have trace := acc r e k s ⟨xl, _, chip⟩ access j hj p.pre p.post pre post l st.pre e' cfgSt
      near.regs bytes el (fa kind) cyc retired
    simp only [retireObs, F, trace, stPC, pcj, wordIdx_at _ hj]
  rw [progObs_of_cmatch m obs]
  have pcs := refPCs xl ref ret early
  have hF : F = (fun pc => (pc, A (wordIdx (ltbImg.start r.base) pc) e.pa e.pb)) ∘
      (fun st => st.pre.regs._PC) := rfl
  rw [hF, ← List.map_map, pcs, List.map_map]
  apply List.map_congr_left
  intro j hj
  have hj : j < 35 := List.mem_range.mp hj
  simp only [Function.comp, wordIdx_at _ hj]

/-- **CT0 (b)** given B3. -/
theorem ct0Actual {A : Nat → BitVec 64 → BitVec 64 → List ProgItem} (acc : RetireAcc A)
    (va : ∀ j pa pb, ∀ it ∈ A j pa pb, it.va.isSome)
    {k₁ k₂ : LinuxK} {s₁ s₂ : State} {e₁ e₂ : LArgs} (X : CT0X r k₁ k₂ s₁ s₂ e₁ e₂) :
    ∀ (M : RealSys) (D : DeploymentConstraints r.os)
      (C : IsaWitness.Std.MemModel.ChipMemConfig),
    Physical r D M C s₁ → Physical r D M C s₂ →
    Orig OEL0 OTT
      (ArmFull.Functions.__TopLevel (real := Rat) () : IsaWitness.Std.Kit.Closure.M Unit) →
    ∀ xs₁ ls₁ xs₂ ls₂, RealFirst M k₁ s₁ e₁.ret xs₁ ls₁ → RealFirst M k₂ s₂ e₂.ret xs₂ ls₂ →
      progObs xs₁ ls₁ = progObs xs₂ ls₂ ∧ ∀ o ∈ progObs xs₁ ls₁, ∀ it ∈ o.2, it.va.isSome := by
  intro M D C ph₁ ph₂ top xs₁ ls₁ xs₂ ls₂ rf₁ rf₂
  rw [sideObs acc X.left X.access.1 ph₁ top rf₁, sideObs acc X.right X.access.2 ph₂ top rf₂,
    X.pa, X.pb]
  refine ⟨rfl, ?_⟩
  intro o ho it hit
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp ho
  exact va j _ _ it hit

/-- **CT0**, given B3: the contract for every X pair. -/
theorem ct0Contract {A : Nat → BitVec 64 → BitVec 64 → List ProgItem} (acc : RetireAcc A)
    (va : ∀ j pa pb, ∀ it ∈ A j pa pb, it.va.isSome)
    {k₁ k₂ : LinuxK} {s₁ s₂ : State} {e₁ e₂ : LArgs} :
    CT0Contract r k₁ k₂ s₁ s₂ e₁ e₂ :=
  fun X => ⟨ct0Uninterrupted X, ct0Actual acc va X⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.CT0
end
