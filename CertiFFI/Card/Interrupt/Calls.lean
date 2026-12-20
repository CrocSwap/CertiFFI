/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Mid
public import CertiFFI.Card.Interrupt.ReadWrite
public import CertiFFI.Card.Interrupt.ReferenceCalls
public import IsaWitness.Release.Export.TwoRunCallStart
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Frame.Internal.SeeScope

/-! The reference-call facts of every allowed memory call, from facts of the state the call runs
from: its control facts, its tables, and for each allowed address its configuration, the
presence of its walk and the backing of the byte it reaches. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Interrupt
open OSWitness.Machine
open IsaWitness.Std (State)
open IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.Forms.Impl.Mem (accGPR0)
open IsaWitness.Release.Export.TwoRunCallNodes IsaWitness.Release.Export.TwoRunCallProfile
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.KitMem
attribute [local instance] SveV1Closed.step_StepFacts SveV1Closed.modelFacts_ForArch
set_option autoImplicit false
set_option maxRecDepth 20000

/-- What a state supplies for the memory calls at the addresses of `P`. -/
structure CallFacts (P : VA → Prop) (s : State) (c : Cfg) : Prop where
  controls : Controls s c
  tables : Tables s
  cfg : ∀ v : VA, v.getLsbD 55 = false → cfgAt s v = some c
  walk : ∀ v : VA, v.getLsbD 55 = false → WalkPresent s c v
  read : ∀ v, TagClosed P v → ReadBackedAt s v 1
  write : ∀ v, TagClosed P v → WriteBacked s v 1

variable {P : VA → Prop} {s : State} {c : Cfg} {v : VA} {n al : Nat}

theorem SpanAt.base (sp : SpanAt P v n al) (pos : 0 < n) : TagClosed P v := by
  have h := sp.tagged pos
  rwa [show v + BitVec.ofNat 64 0 = v by simp] at h

theorem SpanAt.lowBase (sp : SpanAt P v n al) (pos : 0 < n) : v.getLsbD 55 = false := by
  have h := sp.lowByte pos
  rwa [show v + BitVec.ofNat 64 0 = v by simp] at h

theorem CallFacts.reads (h : CallFacts P s c) (sp : SpanAt P v n al) : ReadBackedAt s v n := by
  intro i hi q e
  refine h.read _ (sp.tagged hi) 0 (by omega) q ?_
  rwa [show v + BitVec.ofNat 64 i + BitVec.ofNat 64 0 = v + BitVec.ofNat 64 i by simp]

theorem CallFacts.writes (h : CallFacts P s c) (sp : SpanAt P v n al) : WriteBacked s v n := by
  intro i hi q e
  refine h.write _ (sp.tagged hi) 0 (by omega) q ?_
  rwa [show v + BitVec.ofNat 64 i + BitVec.ofNat 64 0 = v + BitVec.ofNat 64 i by simp]

theorem SpanAt.alignedAt (sp : SpanAt P v n al) :
    IsaWitness.Std.Mem.Store.isAligned v al = true := by
  unfold IsaWitness.Std.Mem.Store.isAligned
  simp [sp.aligned]

theorem SpanAt.half (sp : SpanAt P v n 8) : IsaWitness.Std.Mem.Store.isAligned v 4 = true := by
  unfold IsaWitness.Std.Mem.Store.isAligned
  have := sp.aligned
  simp; omega

/-- The facts at the state a memory call runs from: the decoder input's registers after its
`SEE` write, and its memory. Tags, events and counters are free. -/
theorem CallFacts.atCall {m : State} (h : CallFacts P m c) (see : Int)
    (g : s.regs = ArmFull.Register.SEE.set see m.regs) (sm : s.mem = m.mem) : CallFacts P s c := by
  have mo : memOf s = memOf m := by unfold memOf; rw [sm]
  have cfg : ∀ v, cfgAt s v = cfgAt m v := fun v =>
    (IsaWitness.Std.Translate.Proof.cfgAt_regs_only (IsaWitness.Std.Kit.Closure.WKeep.W ArmFull.Register.SEE see m) s v g).trans
      (IsaWitness.Std.UserView.SeeScope.cfgAt_See m see v)
  have walk : WalkFrame m s :=
    ⟨cfg, fun _ _ _ _ => by rw [mo], fun _ _ _ _ => by rw [mo], fun _ _ _ _ => by rw [mo],
      fun _ h => by rw [sm]; exact h,fun _ _ _ _ h => by rw [mo]; exact h⟩
  have backed : ∀ q, IsaWitness.Std.Cycle.BackedRam m q → IsaWitness.Std.Cycle.BackedRam s q :=
    fun q b => ⟨by rw [sm]; exact b.1, b.2⟩
  exact {
    controls := h.controls.atCall see g
    tables := walk.tables h.tables
    cfg := fun v t => (cfg v).trans (h.cfg v t)
    walk := fun v t ac data a ha i hi => by
      rw [mo] at ha
      rw [sm]
      exact h.walk v t ac data a ha i hi
    read := fun v t i hi q e => backed q (h.read v t i hi q (by rwa [walk.read] at e))
    write := fun v t i hi q e => backed q (h.write v t i hi q (by rwa [walk.write] at e)) }

/-- The facts from backed data memory and one lower-half address with the configuration. -/
theorem CallFacts.ofBacked {pc : VA} (controls : Controls s c) (tables : Tables s)
    (backed : IsaWitness.Std.Cycle.DataMemoryBacked s) (cfg : cfgAt s pc = some c)
    (lowPc : pc.getLsbD 55 = false) (read : ∀ v, TagClosed P v → ReadBackedAt s v 1)
    (write : ∀ v, TagClosed P v → WriteBacked s v 1) : CallFacts P s c where
  controls := controls
  tables := tables
  cfg := fun _ low => cfgLow cfg lowPc low
  walk := fun _ low => walkOfBacked backed (cfgLow cfg lowPc low)
  read := read
  write := write

variable [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]

/-- A scalar load. -/
theorem CallFacts.load (h : CallFacts P s c) (size : Replay.ScalarSize n) (sp : SpanAt P v n n)
    (tc : Bool) (D : ArmFull.AccessDescriptor) :
    Profile s v n (accGPR0 .MemOp_LOAD false false tc D s.regs) c ∧
      RamRead s c (accGPR0 .MemOp_LOAD false false tc D s.regs) v n := by
  have pos : 0 < n := by unfold Replay.ScalarSize at size; omega
  have wide : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by
    unfold Replay.ScalarSize at size; omega
  have qty := _root_.IsaWitness.Std.Mem.Store.inQuantity16_of_aligned wide sp.alignedAt
  have cfg := h.cfg v (sp.lowBase pos)
  exact ⟨profile h.controls cfg (h.walk v (sp.lowBase pos)) wide qty _ tc D,
    ramReadOf cfg qty (by omega) pos (accGPR0_gpr _ false tc D s.regs)
      (accGPR0_load false tc D s.regs) (h.reads sp) (sp.scalarAligned size)⟩

/-- A scalar store. -/
theorem CallFacts.store (h : CallFacts P s c) (size : Replay.ScalarSize n) (sp : SpanAt P v n n)
    (tc : Bool) (D : ArmFull.AccessDescriptor) :
    Profile s v n (accGPR0 .MemOp_STORE false false tc D s.regs) c ∧
      Ram s c (accGPR0 .MemOp_STORE false false tc D s.regs) v n := by
  have pos : 0 < n := by unfold Replay.ScalarSize at size; omega
  have wide : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by
    unfold Replay.ScalarSize at size; omega
  have qty := _root_.IsaWitness.Std.Mem.Store.inQuantity16_of_aligned wide sp.alignedAt
  have cfg := h.cfg v (sp.lowBase pos)
  exact ⟨profile h.controls cfg (h.walk v (sp.lowBase pos)) wide qty _ tc D,
    ramOf cfg qty (by omega) pos (accGPR0_gpr _ false tc D s.regs)
      (accGPR0_store false tc D s.regs) (h.writes sp) (sp.scalarAligned size)⟩

/-- A store pair of two 32-bit registers. -/
theorem CallFacts.storePairW (h : CallFacts P s c) (sp : SpanAt P v 8 8)
    (tc : Bool) (D : ArmFull.AccessDescriptor) :
    Profile s v 8 (accGPR0 .MemOp_STORE false false tc D s.regs) c ∧
      RamP s c (accGPR0 .MemOp_STORE false false tc D s.regs) v 8 := by
  have wide : (8 : Nat) = 1 ∨ (8 : Nat) = 2 ∨ (8 : Nat) = 4 ∨ (8 : Nat) = 8 ∨ (8 : Nat) = 16 :=
    .inr (.inr (.inr (.inl rfl)))
  have qty := _root_.IsaWitness.Std.Mem.Store.inQuantity16_of_aligned wide sp.alignedAt
  have cfg := h.cfg v (sp.lowBase (by omega))
  exact ⟨profile h.controls cfg (h.walk v (sp.lowBase (by omega))) wide qty _ tc D,
    ramPOf cfg qty (by omega) (by omega) (accGPR0_gpr _ false tc D s.regs)
      (accGPR0_store false tc D s.regs) (h.writes sp) sp.half⟩

/-- A load pair of two 64-bit registers inside one 16-byte quantity. -/
theorem CallFacts.loadPairIn (h : CallFacts P s c) (sp : SpanAt P v 16 8)
    (q : inQuantity16 v 16) (tc : Bool) (D : ArmFull.AccessDescriptor) :
    Profile s v 16 (accGPR0 .MemOp_LOAD false false tc D s.regs) c ∧ RamReadP s c (accGPR0 .MemOp_LOAD false false tc D s.regs) v 16 := by
  have cfg := h.cfg v (sp.lowBase (by omega))
  have al : IsaWitness.Std.Mem.Store.isAligned v (16 / 2) = true := sp.alignedAt
  exact ⟨profile h.controls cfg (h.walk v (sp.lowBase (by omega))) (.inr (.inr (.inr (.inr rfl)))) q
      _ tc D,
    ramReadPOf cfg q (by omega) (by omega) (accGPR0_gpr .MemOp_LOAD false tc D s.regs)
      (accGPR0_load false tc D s.regs) (h.reads sp) al⟩

/-- A load pair of two 64-bit registers across two 16-byte quantities. -/
theorem CallFacts.loadPairCross (h : CallFacts P s c) (sp : SpanAt P v 16 8)
    (q : ¬ inQuantity16 v 16) (tc : Bool) (D : ArmFull.AccessDescriptor) :
    Cross s v 16 (accGPR0 .MemOp_LOAD false false tc D s.regs) c ∧ CrossRamRead s c (accGPR0 .MemOp_LOAD false false tc D s.regs) v 16 := by
  have cfg := h.cfg v (sp.lowBase (by omega))
  have al : IsaWitness.Std.Mem.Store.isAligned v (16 / 2) = true := sp.alignedAt
  have gpr := accGPR0_gpr .MemOp_LOAD false tc D s.regs
  have eight : (8 : Nat) = 1 ∨ (8 : Nat) = 2 ∨ (8 : Nat) = 4 ∨ (8 : Nat) = 8 ∨ (8 : Nat) = 16 :=
    .inr (.inr (.inr (.inl rfl)))
  have high := sp.second
  refine ⟨cross h.controls cfg (h.walk v (sp.lowBase (by omega))) (.inr rfl) al q _ tc D, ?_⟩
  exact crossRamReadAt (n := 16) h.tables
    ⟨cfg, gpr, by decide,
      _root_.IsaWitness.Std.Mem.Store.inQuantity16_of_aligned eight sp.first.alignedAt⟩
    (by decide) (accGPR0_load false tc D s.regs) (h.reads sp.first)
    (scope h.controls (h.cfg _ (high.lowBase (by omega))) (h.walk _ (high.lowBase (by omega))) _ tc D)
    (_root_.IsaWitness.Std.Mem.Store.inQuantity16_of_aligned eight high.alignedAt)
    (h.reads high) h.controls.ready

/-- A load pair of two 64-bit registers: one of the two cases, chosen by the address alone. -/
theorem CallFacts.loadPair (h : CallFacts P s c) (sp : SpanAt P v 16 8)
    (tc : Bool) (D : ArmFull.AccessDescriptor) :
    (Profile s v 16 (accGPR0 .MemOp_LOAD false false tc D s.regs) c ∧ RamReadP s c (accGPR0 .MemOp_LOAD false false tc D s.regs) v 16) ∨
      (Cross s v 16 (accGPR0 .MemOp_LOAD false false tc D s.regs) c ∧ CrossRamRead s c (accGPR0 .MemOp_LOAD false false tc D s.regs) v 16) := by
  by_cases q : inQuantity16 v 16
  · exact .inl (h.loadPairIn sp q tc D)
  · exact .inr (h.loadPairCross sp q tc D)

/-- A store pair of two 64-bit registers inside one 16-byte quantity. -/
theorem CallFacts.storePairIn (h : CallFacts P s c) (sp : SpanAt P v 16 8)
    (q : inQuantity16 v 16) (tc : Bool) (D : ArmFull.AccessDescriptor) :
    Profile s v 16 (accGPR0 .MemOp_STORE false false tc D s.regs) c ∧ RamP s c (accGPR0 .MemOp_STORE false false tc D s.regs) v 16 := by
  have cfg := h.cfg v (sp.lowBase (by omega))
  have al : IsaWitness.Std.Mem.Store.isAligned v (16 / 2) = true := sp.alignedAt
  exact ⟨profile h.controls cfg (h.walk v (sp.lowBase (by omega))) (.inr (.inr (.inr (.inr rfl)))) q
      _ tc D,
    ramPOf cfg q (by omega) (by omega) (accGPR0_gpr .MemOp_STORE false tc D s.regs)
      (accGPR0_store false tc D s.regs) (h.writes sp) al⟩

/-- A store pair of two 64-bit registers across two 16-byte quantities. -/
theorem CallFacts.storePairCross (h : CallFacts P s c) (sp : SpanAt P v 16 8)
    (q : ¬ inQuantity16 v 16) (tc : Bool) (D : ArmFull.AccessDescriptor) :
    Cross s v 16 (accGPR0 .MemOp_STORE false false tc D s.regs) c ∧ CrossRam s c (accGPR0 .MemOp_STORE false false tc D s.regs) v 16 := by
  have cfg := h.cfg v (sp.lowBase (by omega))
  have al : IsaWitness.Std.Mem.Store.isAligned v (16 / 2) = true := sp.alignedAt
  have gpr := accGPR0_gpr .MemOp_STORE false tc D s.regs
  have eight : (8 : Nat) = 1 ∨ (8 : Nat) = 2 ∨ (8 : Nat) = 4 ∨ (8 : Nat) = 8 ∨ (8 : Nat) = 16 :=
    .inr (.inr (.inr (.inl rfl)))
  have high := sp.second
  refine ⟨cross h.controls cfg (h.walk v (sp.lowBase (by omega))) (.inr rfl) al q _ tc D, ?_⟩
  exact crossRamAt (n := 16) sp.first h.tables
    ⟨cfg, gpr, by decide,
      _root_.IsaWitness.Std.Mem.Store.inQuantity16_of_aligned eight sp.first.alignedAt⟩
    (by decide) (accGPR0_store false tc D s.regs) (h.writes sp.first)
    (scope h.controls (h.cfg _ (high.lowBase (by omega))) (h.walk _ (high.lowBase (by omega))) _ tc D)
    (_root_.IsaWitness.Std.Mem.Store.inQuantity16_of_aligned eight high.alignedAt)
    (h.writes high) h.controls.ready

/-- A store pair of two 64-bit registers: one of the two cases, chosen by the address alone. -/
theorem CallFacts.storePair (h : CallFacts P s c) (sp : SpanAt P v 16 8)
    (tc : Bool) (D : ArmFull.AccessDescriptor) :
    (Profile s v 16 (accGPR0 .MemOp_STORE false false tc D s.regs) c ∧ RamP s c (accGPR0 .MemOp_STORE false false tc D s.regs) v 16) ∨
      (Cross s v 16 (accGPR0 .MemOp_STORE false false tc D s.regs) c ∧ CrossRam s c (accGPR0 .MemOp_STORE false false tc D s.regs) v 16) := by
  by_cases q : inQuantity16 v 16
  · exact .inl (h.storePairIn sp q tc D)
  · exact .inr (h.storePairCross sp q tc D)

/-- The reference-call facts of a replay, from the facts of every state it can run a call from. -/
theorem Replay.ReferenceCalls.of {G : _ → Prop} {mem : _}
    (h : ∀ s : State, G s.regs → s.mem = mem → ∃ c, CallFacts P s c) :
    Replay.ReferenceCalls G mem P where
  load := fun s g m tc D _ _ size sp => (h s g m).elim fun c f => ⟨c, f.load size sp tc D⟩
  store := fun s g m tc D _ _ size sp => (h s g m).elim fun c f => ⟨c, f.store size sp tc D⟩
  loadPair := fun s g m tc D _ sp => (h s g m).elim fun c f => ⟨c, f.loadPair sp tc D⟩
  storePair := fun s g m tc D _ sp => (h s g m).elim fun c f => ⟨c, f.storePair sp tc D⟩
  storePairW := fun s g m tc D _ sp => (h s g m).elim fun c f => ⟨c, f.storePairW sp tc D⟩

end CertiFFI.Card.Interrupt
end
