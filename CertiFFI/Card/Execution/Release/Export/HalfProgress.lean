/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.HalfBytes

open IsaWitness.Std.Leak.StoreLoop (finish progress start)
@[expose] public noncomputable section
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


  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [IsaWitness.ModelIface.Step.S3Straddle.Facts]
  [IsaWitness.ModelIface.Step.S3WriteP.Facts]
  [IsaWitness.ModelIface.Step.S3DataAbort.Facts]
  [ft : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]

namespace Halves

theorem low_progress {W : Footprint} {sX s x t : State} {va : BitVec 64}
    {acc : AccessDescriptor} {n k : Nat} {v : BitVec (n * 8)} {lo : BitVec (8 * k)}
    {c : Cfg} {flag : Bool} (back : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (cfg : cfgAt s va = some c) (store : StoreAcc acc)
    (width : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 ∨ k = 16) (al : va.toNat % k = 0)
    (lt : k < n) (sep : ReadDescDisjoint s) (low : va.toNat + n ≤ 2^55)
    (inj : ReadPAInjOn s (fun y => va.toNat ≤ y.toNat ∧ y.toNat < va.toNat + n))
    (bytes : ∀ j < k, lo.extractLsb' (8 * j) 8 = v.extractLsb' (8 * j) 8)
    (post : PairPost s (translate c (memOf s) (accessOf acc flag) va) c.ee k lo t)
    (frame : Frame s x) (pref : EventsPrefix x t) (ns : NoSveData x t)
    (log : dataVATraceV2 (eventDelta x t) = [(some va.toNat, k, true)]) :
    ExecInvW W sX t ∧ NoSveData s t ∧ progress s va true v k t := by
  have nf : (accessOf acc flag).fetch = false := by
    rcases store.gpr with g | g <;> unfold accessOf <;> rw [g] <;> rfl
  have tags : t.tags = s.tags := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ht⟩ := post
    exact ht
  have regs : t.regs = s.regs := by
    obtain ⟨_, _, _, _, _, _, _, hr, _⟩ := post
    exact hr
  have quantity := sp.inQuantity16_of_aligned width (beq_iff_eq.mpr al)
  have page := fun a ha pa attrs ng gp ok =>
    page_of_quantity' (m := memOf s) (acc := accessOf acc flag) (c := c)
      (alt := a) (pa := pa) (attrs := attrs) (nG := ng) (gp := gp) width quantity ha ok
  have wr : (accessOf acc flag).write = true := store.write
  have base := (start s va true v).1
  have preserved := pair_inv back inv.1.1.2.2.2.2.2
    ((inv.1.1.2.2.2.2.1 va).symm.trans cfg) nf wr page post tags
  have ti := pair_inv (data_backed_at_call back inv) base cfg nf wr page post tags
  refine ⟨execInvW_of_sameRegs_takenInv' inv regs preserved, ?_, ti,
    (EventsPrefix.of_eq frame.2.2.1).trans pref, ?_, ?_⟩
  · simpa only [NoSveData, eventDelta, frame.2.2.1] using ns
  · unfold eventDelta at log
    rw [frame.2.2.1] at log
    intro b
    unfold runBytes eventDelta
    rw [log, traceBytes_one]
  · intro q hq p addr
    have unique : ReadPAInjOn s (fun y => va.toNat ≤ y.toNat ∧ y.toNat < va.toNat + k) :=
      fun y hy => inj y ⟨hy.1, by omega⟩
    rw [pair_post_bytes base cfg store width al (by omega) sep unique post hq addr]
    simp only [true_and]
    split
    · exact congrArg some (bytes _ (by omega))
    · rfl

omit [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [IsaWitness.ModelIface.Step.S3Straddle.Facts]
  [IsaWitness.ModelIface.Step.S3WriteP.Facts]
  [IsaWitness.ModelIface.Step.S3DataAbort.Facts] in
theorem abort {s t z : State} {va x : BitVec 64} {n k : Nat} {v : BitVec (n * 8)}
    {c : Cfg} {a : Translate.Access} (h : progress s va true v k t)
    (same : t.regs = s.regs) (clean : NoSveData s t)
    (lt : k < n) (sep : ReadDescDisjoint s) (low : va.toNat + n ≤ 2^55)
    (cfg : cfgAt t x = some c) (nf : a.fetch = false)
    (config : ∀ q, cfgAt z q = cfgAt t q) (pref : EventsPrefix t z)
    (log : dataVATraceV3 (eventDelta t z) = []) {alt : Alt}
    (ha : alt ∈ (translate c (memOf t) a x).alts)
    (mem : z.mem = applyUpdate c.ee t.mem alt.update) :
    NoSveData s z ∧ MemFaultCutV3 s z [(true, va, n)] k (byteWrites va v k) := by
  have old := quietV2_of_quietV3 log
  have ns : NoSveData t z := noSveData_of_traceEq (log.trans old.symm)
  have both : NoSveData s z := by
    intro e he
    rw [h.2.1.eventDelta_append pref] at he
    exact (List.mem_append.mp he).elim (clean e) (ns e)
  obtain ⟨p, trace, frame⟩ := finish h sep ((ft.cfgAt_regs_only s t x same).symm.trans cfg)
    nf (fun q => (config q).trans (ft.cfgAt_regs_only s t q same)) pref old ha mem
  have cut := abortCut_of_bytePrefix (v := v) low lt p trace (by simpa only [true_and] using frame)
  exact ⟨both, (cut.toV3 both).1⟩

end Halves
end CertiFFI.Card.Execution.Std.Leak
