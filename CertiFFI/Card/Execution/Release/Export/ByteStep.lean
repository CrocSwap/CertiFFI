/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.ByteProgress
public import IsaWitness.Release.Export.InstructionFacts.Instruction.Atomic.AtomicStoreByte
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.Leak.Flat.FlatCore

open IsaWitness.Std.Leak.StoreLoop (progress)
@[expose] public noncomputable section
open IsaWitness
open IsaWitness.Std
open IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Cycle.Proof.User.Translation (ReadDescDisjoint ReadPAInjOn)
open IsaWitness.Release.Instruction.Atomic IsaWitness.Std.Release
namespace CertiFFI.Card.Execution.Std.Leak.StoreLoop
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable [IsaWitness.ModelIface.Step.StepFacts]
  [asf : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [sl : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]
  [sp : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]

omit asf sl sp in
theorem prior_byte {s e : State} {va : BitVec 64} {c : Cfg} {acc : AccessDescriptor}
    (inv : TakenInv s e) (cfg : cfgAt s va = some c) (store : StoreAcc acc)
    {flag : Bool} {a : Alt} (ha : a ∈ (translate c (memOf e) (accessOf acc flag) va).alts)
    {pa : Nat} {attrs : Attrs} {ng gp : Bool} (ok : a.outcome = .ok pa attrs ng gp) :
    el0ReadPA? s va = some pa := by
  have data : (accessOf acc flag).fetch = false := by
    rcases store.gpr with h | h <;> unfold accessOf <;> rw [h] <;> rfl
  obtain ⟨b, hb, eq⟩ := (takenInv_translate' inv cfg _).2 a ha pa attrs ng gp ok
  have single : okResult (translate c (memOf s) (accessOf acc flag) va) = some (pa, b.update) := by
    rcases dataTranslation_cases c (memOf s) _ va data with ⟨d, _, _, _, _, one, _⟩ | bad
    · rw [one, List.mem_singleton] at hb
      subst d
      obtain ⟨out, upd⟩ := b
      change out = _ at eq
      subst out
      unfold okResult
      rw [one]
    · obtain ⟨_, _, fail⟩ := bad b hb
      rw [fail] at eq
      cases eq
  have act : accessOf acc flag = { fetch := false, read := false, write := true, aligned := flag }
    := by
    unfold accessOf at *
    rw [store.read, store.write]
    rcases store.gpr with h | h <;> rw [h] <;> rfl
  rw [act] at single
  obtain ⟨_, rd⟩ := FlatCore.okResult_write_read _ _ _ _ _ _ single
  simp [el0ReadPA?, cfg, rd]
variable [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [IsaWitness.ModelIface.Step.S3Straddle.Facts]
  [IsaWitness.ModelIface.Step.S3WriteP.Facts]
theorem write_step {s t u : State} {va : BitVec 64} {n i : Nat} {v : BitVec (n*8)}
    (h : progress s va true v i t) (back : DataMemoryBacked s)
    (sep : ReadDescDisjoint s) (low : va.toNat + n ≤ 2^55)
    (inj : ReadPAInjOn s (fun y => va.toNat ≤ y.toNat ∧ y.toNat < va.toNat + n))
    (hi : i < n) {c : Cfg} {a : AccessDescriptor}
    (cfg : cfgAt s (va + BitVec.ofNat 64 i) = some c) (store : StoreAcc a)
    {flag : Bool} {value : BitVec 8} (bytes : value.extractLsb' 0 8 = v.extractLsb' (8 * i) 8)
    (post : StorePost t (translate c (memOf t) (accessOf a flag) (va + BitVec.ofNat 64 i)) c.ee 1
      value u)
    (p : EventsPrefix t u) (tr : dataVATraceV2 (eventDelta t u) = [(some (va + BitVec.ofNat 64
      i).toNat, 1, true)]) :
    progress s va true v (i+1) u := by
  have nf : (accessOf a flag).fetch = false := by
    rcases store.gpr with g | g <;> unfold accessOf <;> rw [g] <;> rfl
  have inv := takenInv_storePost' back h.1 cfg nf (show (accessOf a flag).write = true from
    store.write)
    (by intro _ _ _ _ _ _ _ j hj; rw [show j = 0 by omega]; rfl) post
    (by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ht⟩ := post; exact ht)
  refine ⟨inv, h.2.1.trans p, log_step h p tr, ?_⟩
  intro q ql pa addr

  let x := va + BitVec.ofNat 64 i
  have nat : x.toNat = va.toNat + i := by
    simp only [x, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show i < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]
  obtain ⟨alt, ha, y, attrs, ng, gp, ok, _, mem, _⟩ := post
  have lane := prior_byte h.1 cfg store ha ok
  rw [mem]
  simp only [true_and]
  by_cases eq : q.toNat = x.toNat
  · have same : q = x := BitVec.eq_of_toNat_eq eq
    rw [same, lane] at addr
    rw [← Option.some.inj addr, ite_eq_left (by omega),
      show q.toNat - va.toNat = i by omega]
    exact (storeBytes_get_inside _ y (n := 1) value 0 (by decide)).trans (congrArg some bytes)
  · have out : ∀ j < 1, y + j ≠ pa := by
      intro j hj he
      rw [show j = 0 by omega, Nat.add_zero] at he
      subst y
      have al := inj x ⟨by omega, by omega⟩ q pa lane addr
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at al
      omega
    have away : OutsideLeafWrite alt.update pa := by
      intro upd hu j hj
      obtain ⟨_, rd, _⟩ := asf.walkUpdateIsFlags _ _ _ _ alt upd ha hu
      rw [(takenInv_translate' h.1 cfg _).1,
        sl.reads_acc_irrel c (memOf s) _ Release.readAccess x nf] at rd
      exact Ne.symm (sep q x c pa cfg addr upd.addr rd j hj)
    rw [Std.ExtHashMap.get?_eq_getElem?, sp.storeBytes_getElem?_out _ _ _ pa out,
      applyUpdate_get?_outside _ _ _ _ away, ← Std.ExtHashMap.get?_eq_getElem?,
      h.2.2.2 q ql pa addr]
    simp only [true_and]
    split <;> split <;> first | rfl | omega

end CertiFFI.Card.Execution.Std.Leak.StoreLoop
