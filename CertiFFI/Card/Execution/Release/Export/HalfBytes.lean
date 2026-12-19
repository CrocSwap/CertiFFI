/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.BytesAbortV3
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.Internal.PairTerminal
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.Internal.SimdHalvesTerminal
public import IsaWitness.Release.Export.InstructionFacts.Instruction.Atomic.AtomicCasAligned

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
namespace CertiFFI.Card.Execution.Std.Leak
open TypedMem StoreLoop
open IsaWitness.Cycle.Proof.User.Translation (data_backed_at_call)
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable [IsaWitness.ModelIface.Step.StepFacts]
  [asf : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [sl : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]
  [sp : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]

theorem pair_post_bytes [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] {s e t : State} {va :
  BitVec 64} {c : Cfg} {acc : AccessDescriptor}
    {n : Nat} {v : BitVec (8 * n)} (inv : TakenInv s e) (cfg : cfgAt s va = some c)
    (store : StoreAcc acc) (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (aligned : va.toNat % n = 0) (low : va.toNat + n ≤ 2^55) (sep : ReadDescDisjoint s)
    (inj : ReadPAInjOn s (fun y => va.toNat ≤ y.toNat ∧ y.toNat < va.toNat + n))
    {flag : Bool} (post : PairPost e (translate c (memOf e) (accessOf acc flag) va) c.ee n v t)
    {q : BitVec 64} (ql : q.toNat < 2^55) {p : Nat} (addr : el0ReadPA? s q = some p) :
    t.mem.get? p = if va.toNat ≤ q.toNat ∧ q.toNat < va.toNat + n then
      some (v.extractLsb' (8 * (q.toNat - va.toNat)) 8) else e.mem.get? p := by
  obtain ⟨a, ha, pa, attrs, ng, gp, ok, _, mem, _⟩ := post
  have zero := prior_byte inv cfg store ha ok
  have lane (i : Nat) (hi : i < n) :
      el0ReadPA? s (va + BitVec.ofNat 64 i) = some (pa + i) := by
    cases tr : okResult (translate c (memOf s) Release.readAccess va) with
    | none =>
      unfold Release.readAccess at tr
      simp [el0ReadPA?, cfg, tr] at zero
    | some pair =>
      obtain ⟨base, u⟩ := pair
      have eq : base = pa := by
        unfold Release.readAccess at tr
        simpa [el0ReadPA?, cfg, tr] using zero
      subst base
      obtain ⟨cfg', lane⟩ := translateLane width s va c Release.readAccess cfg aligned
        pa u tr i hi
      unfold Release.readAccess at lane
      simp [el0ReadPA?, cfg', lane]
  rw [mem]
  split
  · rename_i inside
    let i := q.toNat - va.toNat
    have hi : i < n := by unfold i; omega
    have eq : va + BitVec.ofNat 64 i = q := by
      apply BitVec.eq_of_toNat_eq
      rw [lane_toNat width va aligned i hi]
      unfold i
      omega
    have ptr := lane i hi
    rw [eq, addr] at ptr
    rw [Option.some.inj ptr]
    exact storeBytes_get_inside _ pa v i hi
  · rename_i outside
    have away : ∀ i < n, pa + i ≠ p := by
      intro i hi eq
      have h := lane i hi
      rw [eq] at h
      have small := lane_toNat width va aligned i hi
      have alias := inj _ (by dsimp only; rw [small]; omega) q p h addr
      rw [small, Nat.mod_eq_of_lt (show q.toNat < 2^56 by omega),
        Nat.mod_eq_of_lt (show va.toNat + i < 2^56 by omega)] at alias
      omega
    have untouched : OutsideLeafWrite a.update p := by
      intro u hu i hi
      obtain ⟨_, rd, _⟩ := asf.walkUpdateIsFlags _ _ _ _ a u ha hu
      have data : (accessOf acc flag).fetch = false := by
        rcases store.gpr with h | h <;> unfold accessOf <;> rw [h] <;> rfl
      rw [(takenInv_translate' inv cfg _).1,
        sl.reads_acc_irrel c (memOf s) _ Release.readAccess va data] at rd
      exact Ne.symm (sep q va c p cfg addr u.addr rd i hi)
    exact (sp.storeBytes_getElem?_out _ pa v p away).trans (applyUpdate_get?_outside _ _ _ p
      untouched)

variable
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [IsaWitness.ModelIface.Step.S3Straddle.Facts]
  [IsaWitness.ModelIface.Step.S3WriteP.Facts]

omit sl in
theorem pair_inv {sX e e' : State} (hB : DataMemoryBacked sX) (hI : TakenInv sX e)
    {va : BitVec 64} {c : Translate.Cfg} {acc : Translate.Access} (hcfg : Translate.cfgAt sX va =
      some c)
    (hf : acc.fetch = false) (hw : acc.write = true) {n : Nat} {v : BitVec (8 * n)}
    (hpage : ∀ alt ∈ (Translate.translate c (Translate.memOf e) acc va).alts, ∀ pa attrs nG gp,
      alt.outcome = .ok pa attrs nG gp → ∀ i < n, (pa + i) / 4096 = pa / 4096)
    (hpost : Mem.Store.PairPost e (Translate.translate c (Translate.memOf e) acc va) c.ee n v e')
    (htags : e'.tags = e.tags) :
    TakenInv sX e' := by
  obtain ⟨alt, halt, pa, attrs, nG, gp, hok, -, hmem, -⟩ := hpost
  let mid : State := { e with mem := Translate.applyUpdate c.ee e.mem alt.update }
  have hmid : TakenInv sX mid := by
    cases hu : alt.update with
    | none => exact takenInv_congr' (e := e) (by simp [mid, hu, Translate.applyUpdate]) rfl hI
    | some u =>
      exact takenInv_update_at' hI hcfg halt hu rfl (by simp [mid, hu])
  obtain ⟨alt0, h0, ho0⟩ := (takenInv_translate' hI hcfg acc).2 alt halt pa attrs nG gp hok
  exact takenInv_store' hB hmid hcfg hf hw h0 ho0 v (hpage alt halt pa attrs nG gp hok) htags hmem

end CertiFFI.Card.Execution.Std.Leak
