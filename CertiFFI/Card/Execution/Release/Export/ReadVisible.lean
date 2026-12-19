/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Assumptions.Premises
public import IsaWitness.Cycle.Export.UserReadMap
public import CertiFFI.Card.Execution.Memory.Translation.AsyncSameDrawWrites
public import CertiFFI.Card.Execution.Memory.Translation.AsyncDomain
public import CertiFFI.Card.Execution.Memory.Translation.AsyncRange
public import CertiFFI.Card.Execution.Cycle.Export.AsyncProjection
public import IsaWitness.ModelIface.Step.Interface.S3Undef

@[expose] public noncomputable section
open CertiFFI.Card.Execution.Assumptions
open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.Translate IsaWitness.Std.Mem IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.User.Translation CertiFFI.Card.Execution.Proof.Translation IsaWitness.Std.Release CertiFFI.Card.Execution.Std.Release IsaWitness.Std.Leak
open IsaWitness.Cycle.Proof.User.Entry CertiFFI.Card.Execution.Proof.Entry

namespace CertiFFI.Card.Execution.Memory.Translation
set_option autoImplicit false
variable {s t : State}

theorem read_frame (cfg : ∀ x, cfgAt t x = cfgAt s x) (mem : t.mem = s.mem) :
    (ReadDescDisjoint s → ReadDescDisjoint t) ∧
    ∀ P, ReadPAInjOn s P → ReadPAInjOn t P := by
  have same : memOf t = memOf s := by funext a; simp only [memOf, mem]
  have eq (x) : Translate.el0ReadPA? t x = Translate.el0ReadPA? s x := by
    unfold Translate.el0ReadPA?
    rw [cfg, same]
  constructor
  · intro dis x y c p hc hp a ha
    rw [cfg] at hc
    rw [eq] at hp
    rw [same] at ha
    exact dis x y c p hc hp a ha
  · intro P inj x hx y p px py
    rw [eq] at px py
    exact inj x hx y p px py

theorem reset_read_address [u : IsaWitness.ModelIface.Step.S3Undef.Facts] (s : State) :
    (ReadDescDisjoint s → ReadDescDisjoint (resetSeeState s)) ∧
    ∀ P, ReadPAInjOn s P → ReadPAInjOn (resetSeeState s) P :=
  read_frame (u.see_cfgAt s seeResetValue) rfl

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  {ws : List (Nat × BitVec 8)}

theorem visible_read_walk (dis : ReadDescDisjoint s)
    (visible : ∀ w ∈ ws, ∃ x, Translate.el0ReadPA? s x = some w.1)
    (mem : t.mem = ws.foldl (fun m w => m.insert w.1 w.2) s.mem)
    (va : BitVec 64) (c : Cfg) (cfg : cfgAt s va = some c) (ac : Access)
    (d : Nat) (hd : d ∈ (translate c (memOf s) ac va).reads) :
    ∀ i < 8, t.mem.get? (d + i) = s.mem.get? (d + i) := by
  apply async_walk_outside mem _ va c cfg d (reads_subset_data c _ ac va hd)
  intro w hw y k hy
  obtain ⟨x, hx⟩ := visible w hw
  exact dis x y k w.1 hy hx

section
variable [ft : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]

theorem async_read_desc (regs : t.regs = s.regs)
    (keep : ∀ va c, cfgAt s va = some c →
      ∀ a ∈ (translate c (memOf s) readAccess va).reads,
        ∀ i < 8, t.mem.get? (a + i) = s.mem.get? (a + i))
    (dis : ReadDescDisjoint s) : (∀ x, cfgAt t x = cfgAt s x) ∧ ReadDescDisjoint t := by
  have cfg := fun x => ft.cfgAt_regs_only s t x regs
  refine ⟨cfg, ?_⟩
  intro x y c p hc hp a ha
  have eq : Translate.el0ReadPA? t x = Translate.el0ReadPA? s x := by
    unfold Translate.el0ReadPA?
    cases he : cfgAt s x with
    | none => simp [cfg, he]
    | some k => simp [cfg, he, async_translate keep he ⟨false, true, false, true⟩]
  rw [eq] at hp
  rw [cfg] at hc
  rw [async_translate keep hc] at ha
  exact dis x y c p hc hp a ha

theorem read_descriptor_frame (regs : t.regs = s.regs)
    (mem : t.mem = ws.foldl (fun m w => m.insert w.1 w.2) s.mem)
    (away : ∀ w ∈ ws, ∀ va c, cfgAt s va = some c →
      ∀ a ∈ (translate c (memOf s) readAccess va).reads, ∀ i < 8, w.1 ≠ a + i)
    (dis : ReadDescDisjoint s) : ReadDescDisjoint t :=
  (async_read_desc regs (async_walk_outside mem away) dis).2

end

variable [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MpamIFetch.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
  {acc : AccessDescriptor} {c : Cfg} {canon inv : InventoryWitnesses}

theorem read_visible_start
    (h : L1CycleStartPremises357S canon inv s c acc) (regs : t.regs = s.regs)
    (mem : t.mem = ws.foldl (fun a w => a.insert w.1 w.2) s.mem)
    (dbg : Debug.Off t) (ram : DataMemoryBacked t)
    (dis : ReadDescDisjoint s) (visible : ∀ w ∈ ws, ∃ x, Translate.el0ReadPA? s x = some w.1)
    (code : CodeBytesKept s t c acc) :
    ∃ a, accessOf a true = accessOf acc true ∧ L1CycleStartPremises357S canon inv t c a := by
  have sc : InScope s s.regs._PC acc c := by cases h.runState.tr <;> assumption
  exact L1CycleStartPremises357S.of_local_memory h regs
    (visible_read_walk dis visible mem _ _ sc.cfg (accessOf acc true)) code dbg ram

end CertiFFI.Card.Execution.Memory.Translation
