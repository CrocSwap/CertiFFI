/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.FreeObj
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.AllocWitness

/-! D2712. A machine state at the entry of the direct free: the witness's initial state with the
PC at `lean_free_object` and `X0` at a heap block. Its translation, memory and system facts are
those of the initial state, carried over one memory-preserving hop. -/
public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
open Seal Seal.ProgramWitness Seal.ArchWitness Seal.Evidence Seal.Evidence.Join
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.ModelIface.Model S3Rebuild S3RebuildCfg ArmFull ArmFull.Functions
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- A register file with its PC and general registers replaced. -/
@[expose] def editRegs (r : Regs) (pc : BitVec 64) (g : Vector (BitVec 64) 31) : Regs :=
  { r with _PC := pc, gpr := g }

/-- A state with its PC and general registers replaced. -/
@[expose] def edit (s : State) (pc : BitVec 64) (g : Vector (BitVec 64) 31) : State :=
  { s with regs := editRegs s.regs pc g }

theorem edit_mem (s : State) (pc : BitVec 64) (g : Vector (BitVec 64) 31) :
    (edit s pc g).mem = s.mem := rfl
theorem edit_tags (s : State) (pc : BitVec 64) (g : Vector (BitVec 64) 31) :
    (edit s pc g).tags = s.tags := rfl

/-- Replacing the PC and general registers changes no other location. -/
theorem copy_edit (l : Loc) (r : Regs) (pc : BitVec 64) (g : Vector (BitVec 64) 31)
    (h1 : ∀ i, l ≠ .gpr i) (h2 : l ≠ .field .«_PC») :
    l.copy r (editRegs r pc g) = editRegs r pc g := by
  cases l with
  | gpr i => exact absurd rfl (h1 i)
  | field f => cases f <;> first | rfl | exact absurd rfl h2
  | pstate f => cases f <;> rfl
  | vlow i =>
    have maskedSelf {n : Nat} (m z : BitVec n) : (z &&& ~~~m) ||| (z &&& m) = z := by
      ext j hj
      simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]
      cases m[j] <;> simp
    simp only [Loc.copy, editRegs, maskedSelf]; simp
  | _ => simp [Loc.copy, editRegs, IsaWitness.Std.UserView.LocAlg.regmap_set_self]

theorem agree_edit {ls : List Loc} (r : Regs) (pc : BitVec 64) (g : Vector (BitVec 64) 31)
    (h1 : ∀ i, Loc.gpr i ∉ ls) (h2 : Loc.field .«_PC» ∉ ls) :
    Agree ls r (editRegs r pc g) :=
  fun l hl => copy_edit l r pc g (fun i e => h1 i (e ▸ hl)) (fun e => h2 (e ▸ hl))

theorem seeReset_edit (s : State) (pc : BitVec 64) (g : Vector (BitVec 64) 31) :
    seeReset (edit s pc g) = edit (seeReset s) pc g := rfl

theorem takenInv_edit (s : State) (pc : BitVec 64) (g : Vector (BitVec 64) 31) :
    TakenInv s (edit s pc g) :=
  ⟨rfl, fun _ hn => (hn rfl).elim,
    fun _ _ _ _ _ _ => ⟨fun _ _ _ => rfl, id, fun _ => rfl, .inr rfl⟩, fun _ ht => ht⟩

attribute [local instance] SveV1Closed.step_StepFacts SveV1Closed.modelFacts_ForArch
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_PropsWalk

local notation "L" => (layout Places.p585.pc)

/-- The entry of `lean_free_object` at the witness's load base. -/
@[expose] def freePC : VA := BitVec.ofNat 64 bias + FreeObj.foEntry
/-- The block: a zero-header heap word of the thread's page. -/
@[expose] def freeBlock : VA := 0x20030040#64
/-- The initial registers with `X0` at the block. -/
@[expose] noncomputable def freeGpr : Vector (BitVec 64) 31 := state.regs.gpr.setIfInBounds 0 freeBlock
/-- The entry state of the direct free. -/
@[expose] noncomputable def freeState : State := edit state freePC freeGpr

theorem freeReset : seeReset freeState = freeState := by
  unfold freeState
  rw [seeReset_edit, resetState]

theorem freeControls : Agree rebuildLocs (seeReset state).regs (seeReset freeState).regs := by
  rw [freeReset, resetState]
  exact agree_edit _ _ _ (by decide +kernel) (by decide +kernel)

theorem freeCfg (q : VA) : cfgAt freeState q = cfgAt state q := by
  have h := cfgAt_of_agree freeControls q
  rw [freeReset, resetState] at h
  exact h

theorem freeHop : Step.Hop (seeReset state) (seeReset freeState) := by
  rw [freeReset, resetState]
  exact ⟨takenInv_edit _ _ _, freeCfg⟩

theorem freeByte (q : VA) : el0ReadByte? (seeReset freeState) q = el0ReadByte? (seeReset state) q := by
  rw [freeReset, resetState]
  exact IsaWitness.Cycle.Proof.User.Translation.el0ReadByte_of_cfg freeCfg (edit_mem _ _ _) q

theorem freeContent {q : VA} (h : (pageClass (page q)).isSome = true) :
    el0ReadByte? (seeReset freeState) q = some (virtualByte q) :=
  (freeByte q).trans (Places.firstVisit.content q h)

theorem freeSep :
    IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset freeState) :=
  freeHop.rdd Places.firstVisit.track.sep

theorem freeAlias (va : VA) (n : Nat) : KitMem.WriteNoAlias (seeReset freeState) va n :=
  freeHop.wna (Places.firstVisit.track.pages.alias va n)

theorem freeWrite {q : VA} (h : ((pageClass (page q)).isSome && wr q) = true) :
    (el0Write? (seeReset freeState) q).isSome :=
  freeHop.writable (Places.firstVisit.track.pages.write q h)

theorem freeNormal {q : VA} (h : (pageClass (page q)).isSome = true) :
    IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset freeState) q :=
  SvebLeafFlags.normalLeaf_of_taken freeHop.1 freeHop.2 (Places.firstVisit.track.pages.normal q h)

theorem freeCode {p : VA} {n : Nat}
    (text : ∀ i < n, pageClass (page (p + BitVec.ofNat 64 i)) = some (false, true)) :
    Step.CodeImg (seeReset freeState) p n (fun i => virtualByte (p + BitVec.ofNat 64 i)) := by
  intro i hi
  have old := codeImage text i hi
  exact ⟨(freeByte _).trans old.1, freeHop.fetchable old.2.1, fun c hc => by
    rw [freeHop.2] at hc
    exact freeHop.fetchReads hc (old.2.2 c hc)⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
end
