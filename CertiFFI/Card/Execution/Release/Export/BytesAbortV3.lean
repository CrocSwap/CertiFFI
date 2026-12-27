/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.StoreProof
public import CertiFFI.Card.Execution.Cycle.Export.FaultRun
public import CertiFFI.Card.Execution.Release.Export.BytePrefix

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
  [IsaWitness.ModelIface.Step.S3DataAbort.Facts]
  [ft : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]

private theorem execInvW_same {s t sX : State} {W : Footprint}
    (hr : t.regs = s.regs) (hm : t.mem = s.mem) (ht : t.tags = s.tags)
    (h : ExecInvW W sX s) : ExecInvW W sX t :=
  execInvW_of_sameRegs_takenInv' h hr (takenInv_congr' hm ht h.1.1.2.2.2.2.2)

variable
  [asf : IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [sl : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]
  [sp : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [IsaWitness.ModelIface.Step.S3DcKit.Facts]
  [IsaWitness.ModelIface.Step.S3Straddle.Facts]
  [IsaWitness.ModelIface.Step.S3WriteP.Facts]
  [tf : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [db : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [su : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
  [pr : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]

/-- A misaligned store crossing a 16-byte quantity. The same number k counts
the completed data bytes and the visible low bytes of the input. -/
theorem memBytes_store_abortCutV3 {sX s z : State} {W : Footprint} {c : Cfg} {va : BitVec 64}
    {acc : AccessDescriptor} {n : Nat} (back : DataMemoryBacked sX) (inv : ExecInvW W sX s)
    (scope : InScope s va acc c) (host : c.regime = .Regime_EL20)
    (store : StoreAcc acc) (memory : MemPremises s)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (v : BitVec (n * 8)) (width : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (pair : Bool)
    (misaligned : IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int))
      = false)
    (crosses : ¬ inQuantity16 va n) (little : runVal (BigEndian acc.acctype) s = some false)
    (sep : ReadDescDisjoint s) (low : va.toNat + n ≤ 2^55)
    (inj : ReadPAInjOn s (fun y => va.toNat ≤ y.toNat ∧ y.toNat < va.toNat + n))
    (entry : MemPremises sX) (wb : WBMap sX)
    (regime : runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (ab : Mem_set__2 va n acc pair false v s = .error (.User (.Error_ExceptionTaken ())) z) :
    NoSveData s z ∧ ∃ k < n, MemFaultCutV3 s z [(true, va, n)] k (byteWrites va v k) := by
  let stop := fun z => NoSveData s z ∧ ∃ k < n, MemFaultCutV3 s z [(true, va, n)] k (byteWrites va v
    k)
  have cat {t u : State} (p : EventsPrefix s t) (q : EventsPrefix t u)
      (a : NoSveData s t) (b : NoSveData t u) : NoSveData s u := by
    intro e he
    rw [EventsPrefix.eventDelta_append p q] at he
    exact (List.mem_append.mp he).elim (a e) (b e)
  have res := memSet2_byteCross_indexed (terminal := stop) scope store.be memory
    (fun _ fr => su.unalignedFaults_run scope store memory fr.1) noHalves v width pair misaligned
      crosses little
    (fun i t => ExecInvW W sX t ∧ NoSveData s t ∧ progress s va true v i t)
    ⟨inv, (by simp [NoSveData, eventDelta]), start _ _ _ _⟩
    (fun t u _ fr h => ⟨execInvW_same fr.1 fr.2.1 fr.2.2.2.2.2.2 h.1,
      by simpa only [NoSveData, eventDelta, fr.2.2.1] using h.2.1, carry h.2.2 fr.2.1 fr.2.2.2.2.2.2
        fr.2.2.1⟩)
    (fun k t _ h => ⟨execInvW_same (s := t) (t := bumpState k t) rfl rfl rfl h.1,
      h.2.1, carry h.2.2 rfl rfl rfl⟩) ?_
  case refine_1 =>
    intro i hi flag val t regs h byte
    obtain ⟨hT, release, prior⟩ := h
    let x := va + BitVec.ofNat 64 i
    obtain ⟨d, here⟩ := inScope_of_execInvW' back hT x acc scope.el0 scope.nonsecure
      store.gpr scope.plain
    have cfg := (ft.cfgAt_regs_only s t x regs).symm.trans here.cfg
    obtain ⟨_, orig⟩ := tf.cfgAt_facts scope.cfg
    obtain ⟨_, later⟩ := tf.cfgAt_facts cfg
    have hd := (Option.some.inj (later.regime.symm.trans orig.regime)).trans host
    have o := Recovered.readFacts
    have mt := o.memory back hT entry
    have nf : (accessOf acc flag).fetch = false := by
      rcases store.gpr with e | e <;> unfold accessOf <;> rw [e] <;> rfl
    have quantity : inQuantity16 x 1 := sp.inQuantity16_of (by omega) (by omega)
    unfold AArch64_MemSingle_set
    rcases dataTranslation_cases d (memOf t) _ x nf with ⟨a, pa, attrs, ng, gp, singleton, ok⟩ | bad
    · obtain ⟨⟨⟩, u, step, post⟩ :=
        pr.storeSingle_run (n := 1) flag val here store mt.lse2 mt.noMTE2
        (.inl rfl) quantity (by
          intro b hb
          rw [singleton, List.mem_singleton] at hb
          subst b
          obtain ⟨ram, bound, _⟩ := takenInv_pageBacked' (n := 1) back
            hT.1.1.2.2.2.2.2 here.cfg (hT.1.1.2.2.2.2.1 x) nf
            (by rw [singleton]; exact List.mem_singleton_self _) ok (by omega)
          exact ⟨pa, attrs, ng, gp, ok, ram, bound⟩)
      have ax : TypedMem.Access x 1 acc true :=
        ⟨scope.el0, ⟨store.gpr, scope.nonsecure, scope.plain⟩, store.write, .inl rfl, by omega⟩
      have run := singleWriteTrace IsaWitness.ModelIface.Arch.readCtrlAfterWalk
      have ctrl := o.controls back hT regime
      obtain ⟨pref, log⟩ := run dataVATraceV2 (.inl rfl) dataVATraceV2_append
        x 1 acc flag false t u val ax mt.noMTE2 (noTme hT) hT.1.1.1.1.off.speIdle
        (o.walkV2 ax back hT wb ctrl flag) step
      obtain ⟨_, ns, _⟩ := CertiFFI.Card.Execution.Std.Leak.TypedMem.Access.single_noSve ax back entry regime wb hT step
      have ru := cat prior.2.1 pref release ns
      have reg : u.regs = t.regs := by obtain ⟨_, _, _, _, _, _, _, r, _⟩ := post; exact r
      have hU := execInvW_of_sameRegs_takenInv' hT reg
        (takenInv_storePost' back hT.1.1.2.2.2.2.2
        ((hT.1.1.2.2.2.2.1 x).symm.trans here.cfg) nf (show (accessOf acc flag).write = true from
          store.write)
        (by intro _ _ _ _ _ _ _ j hj; rw [show j = 0 by omega]; rfl) post
        (by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, tags⟩ := post; exact tags))
      exact .inl ⟨(), u, step, reg.trans regs, hU, ru,
        write_step prior (data_backed_at_call back inv) sep low inj hi cfg store byte post pref log⟩
    · obtain ⟨u, err, config, pref, log, a, ha, mem⟩ := memSingleSet_fault_taken_with_terminal
        (fun u => (∀ q, cfgAt u q = cfgAt t q) ∧ EventsPrefix t u ∧ dataVATraceV3 (eventDelta t u) =
          [] ∧
          ∃ a ∈ (translate d (memOf t) (accessOf acc flag) x).alts, u.mem = applyUpdate d.ee t.mem
            a.update)
        t x 1 acc flag false val (.inl rfl) quantity mt.lse2 mt.noMTE2
        (abort_terminal_cfgV3 (n := 1) hT here hd store.gpr flag bad)
      have ns := noSveData_of_traceEq (log.trans (quietV2_of_quietV3 log).symm)
      have old := (noSveData_iff_traceEq.mp ns).symm.trans log
      obtain ⟨p, trace, frame⟩ := finish prior sep cfg nf
        (fun q => (config q).trans (ft.cfgAt_regs_only s t q regs)) pref old ha mem
      have clean := cat prior.2.1 pref release ns
      have cut := abortCut_of_bytePrefix (v := v) low hi p trace (by simpa only [true_and] using
        frame)
      exact .inr ⟨u, err, clean, i, hi, (cut.toV3 clean).1⟩
  rcases res with ⟨_, _, ok, _⟩ | ⟨_, err, done⟩
  · rw [ab] at ok
    cases ok
  · rw [ab] at err
    cases err
    exact done
end CertiFFI.Card.Execution.Std.Leak
