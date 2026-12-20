/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.EntryCT0
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Witness
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.FreeObjState
public import IsaWitness.Cycle.Proof.S3V2.StraddleWriteP
public import IsaWitness.Cycle.Proof.User.Translation.FetchReadAgree

/-! D2781. Non-vacuity of the CT0 entry card: one X pair whose secrets differ. The first
entry is the generated seal route's comparator entry. The second is the same state with one
limb byte of `a` changed in place: a memory-only edit on a writable data page, carried over as a
`Step.Hop` (the D2712 pattern), so every entry fact transfers. -/
public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.CT0
open Seal Seal.ProgramWitness Seal.ArchWitness Seal.Evidence Seal.Evidence.Join
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open IsaWitness.Std (State)
open IsaWitness.Std.Cycle IsaWitness.Std.Translate
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

attribute [local instance] SveV1Closed.step_StepFacts SveV1Closed.modelFacts_ForArch
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_PropsWalk

/-- The state `s` with the byte at physical address `q` set to `b`. -/
@[expose] noncomputable def poke (s : State) (q : Nat) (b : BitVec 8) : State :=
  { s with mem := IsaWitness.Std.Mem.Store.storeBytes s.mem q (n := 1) b }

theorem poke_regs (s : State) (q : Nat) (b : BitVec 8) : (poke s q b).regs = s.regs := rfl

/-- A memory-only edit leaves every translation configuration unchanged. -/
theorem poke_cfg (s : State) (q : Nat) (b : BitVec 8) (va : BitVec 64) :
    cfgAt (poke s q b) va = cfgAt s va :=
  S3RebuildCfg.cfgAt_of_agree (a := s) (b := poke s q b)
    (fun l _ => IsaWitness.Std.UserView.LocAlg.copy_self l _) va

/-- A one-byte store to an EL0-writable PA of a data-backed state is a hop. -/
theorem poke_hop {s : State} (backed : DataMemoryBacked s) {va : BitVec 64} {q : Nat}
    {u : Option LeafUpdate}
    (w : el0Write? s va = some (q, u)) (b : BitVec 8) : Step.Hop s (poke s q b) := by
  unfold el0Write? at w
  cases hc : cfgAt s va with
  | none => simp [hc] at w
  | some c =>
    simp only [hc, Option.bind_eq_bind, Option.bind_some] at w
    obtain ⟨at', nG, gp, alts⟩ := IsaWitness.Cycle.Proof.User.Translation.okResult_some w
    refine ⟨?_, fun v => poke_cfg s q b v⟩
    exact IsaWitness.Std.Cycle.Proof.S3V2Surge.takenInv_store' backed
      (S3RebuildMem.takenInv_refl s) hc rfl rfl (by rw [alts]; exact List.mem_singleton_self _)
      rfl (n := 1) b (fun i hi => by omega) rfl rfl


/-! ## Translation results along walks -/

/-- Every hop keeps each translation configuration. -/
theorem walks_cfg {s t : State} (p : CertiFFI.Card.Walk.Walks s t) (v : BitVec 64) :
    cfgAt t v = cfgAt s v := by
  induction p with
  | refl => rfl
  | snoc _ hop ih => exact (hop.2 v).trans ih

/-- Along walks, a walk reads the same descriptor addresses. -/
theorem walks_reads {s t : State} (p : CertiFFI.Card.Walk.Walks s t) {v : BitVec 64} {c : Cfg}
    (hc : cfgAt s v = some c) (acc : Access) :
    (translate c (memOf t) acc v).reads = (translate c (memOf s) acc v).reads := by
  induction p with
  | refl => rfl
  | snoc front hop ih =>
    have hc' := (walks_cfg front v).trans hc
    exact (IsaWitness.Std.Cycle.Proof.S3V2Surge.takenInv_translate' hop.1 hc' acc).1.trans ih

/-- Along walks, every successful outcome was already a successful outcome at the start. -/
theorem walks_ok {s t : State} (p : CertiFFI.Card.Walk.Walks s t) {v : BitVec 64} {c : Cfg}
    (hc : cfgAt s v = some c) (acc : Access) :
    ∀ alt' ∈ (translate c (memOf t) acc v).alts, ∀ pa attrs nG gp,
      alt'.outcome = .ok pa attrs nG gp →
      ∃ alt ∈ (translate c (memOf s) acc v).alts, alt.outcome = .ok pa attrs nG gp := by
  induction p with
  | refl => exact fun alt h pa attrs nG gp o => ⟨alt, h, o⟩
  | snoc front hop ih =>
    intro alt' h pa attrs nG gp o
    have hc' := (walks_cfg front v).trans hc
    obtain ⟨alt, h1, o1⟩ :=
      (IsaWitness.Std.Cycle.Proof.S3V2Surge.takenInv_translate' hop.1 hc' acc).2 alt' h pa attrs nG gp o
    exact ih alt h1 pa attrs nG gp o1

/-- Along walks, a successful translation result has the start's physical address. -/
theorem walks_okResult {s t : State} (p : CertiFFI.Card.Walk.Walks s t) {v : BitVec 64} {c : Cfg}
    (hc : cfgAt s v = some c) (acc : Access) {q : Nat} {u : Option LeafUpdate}
    (h : okResult (translate c (memOf t) acc v) = some (q, u)) :
    ∃ attrs nG gp, ∃ alt ∈ (translate c (memOf s) acc v).alts, alt.outcome = .ok q attrs nG gp := by
  obtain ⟨at', nG, gp, alts⟩ := IsaWitness.Cycle.Proof.User.Translation.okResult_some h
  obtain ⟨alt, h1, o1⟩ := walks_ok p hc acc _ (by rw [alts]; exact List.mem_singleton_self _) q at' nG gp rfl
  exact ⟨at', nG, gp, alt, h1, o1⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.CT0
end
