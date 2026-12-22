/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.Atomic
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Translate.Internal.L2.TopAddr
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.Internal.AtomicMemoryNoME
public import CertiFFI.Card.Execution.Release.Export.PairAbortV3

public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.AtomicSuccessDoneCut
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.AtomicTraceAtCallV3
public import IsaWitness.ModelIface.Step.Export.UserMonitorWalk
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.AtomicCouple
public import IsaWitness.Release.Export.InstructionFacts.Instruction.Atomic.AtomicCasAligned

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
open StoreLoop TypedMem
open IsaWitness.Cycle.Proof.User.Translation (data_backed_at_call)
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace TypedMem
open Atomic
open IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts
private theorem badBind {α β : Type} {m : SailM α} {k : α → SailM β}
    {s t : State} {b : β} {P : α → State → Prop}
    (x : Runs m s P) (f : ∀ a u, P a u → k a u ≠ .ok b t) :
    (m >>= k) s ≠ .ok b t := by
  obtain ⟨a, u, e, p⟩ := x
  intro run
  obtain ⟨a',u',e',r⟩ := bind_ok_elim run
  rw [e] at e'
  cases e'
  exact f _ _ p r

variable [IsaWitness.ModelIface.Step.StepFacts]
variable [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
variable [IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
private theorem success_facts {s t : State} {va : BitVec 64} {acc : AccessDescriptor}
    {c : Cfg} {n : Nat} {old cmp operand : BitVec (8*n)}
    (I : InScope s va acc c) (atom : AtomicAcc acc)
    (mem : MemPremises s) (size : SizeOK n)
    (hr : MemAtomic va cmp operand acc s = .ok old t) :
    (!IsAligned__1 va n && !inQuantity16Flag va n) = false ∧
    ∃ a pa attrs ng gp,
      (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts = [a] ∧
      a.outcome = .ok pa attrs ng gp := by
  apply Classical.byContradiction
  intro bad
  refine absurd hr ?_
  have noMte := mem.noMTE2
  unfold MemAtomic
  simp only [IsaWitness.Std.Mem.Store.Atomic.narrowWord]
  refine badBind (IsaWitness.Std.Translate.Proof.Runs.assert atom.atomic (P := fun _ u => u = s)
    rfl) ?_
  intro _ u eq
  subst u
  have supported : (n == 1 || (n == 2 || (n == 4 || (n == 8 || n == 16)))) = true := by
    rcases size with rfl | rfl | rfl | rfl | rfl <;> rfl
  refine badBind (IsaWitness.Std.Translate.Proof.Runs.assert supported (P := fun _ u => u = s) rfl)
    ?_
  intro _ u eq
  subst u
  refine badBind (IsaWitness.Std.Translate.Proof.Runs.frameOk
    (IsaWitness.Std.Mem.Store.Atomic.deadWord 1654 (8 * n)) (fun _ _ f => f)) fun _ p f1 => ?_
  refine badBind (IsaWitness.Std.Translate.Proof.Runs.frameOk
    (IsaWitness.Std.Mem.Store.Atomic.deadWord 1655 (8 * n)) (fun _ _ f => f)) fun _ q f2 => ?_
  have first := f1.trans f2
  have mq : featureAt q.regs .FEAT_MTE2 = false := first.1 ▸ noMte
  refine badBind (IsaWitness.Std.Translate.Proof.Runs.bind (IsaWitness.Std.Mem.Store.Runs.ofOk (v :=
    false)
    (by unfold HaveMTE2Ext; rw [IsaWitness.Std.Exception.isFeatureImplemented_run, mq])
    (IsaWitness.Std.Translate.Proof.Runs.pure (P := fun b u => b = false ∧ u = q) ⟨rfl, rfl⟩))) ?_
  intro b z eq
  obtain ⟨hb,hz⟩ := eq
  subst b z
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  have guard := Atomic.exclusiveAtomicAlignment_run (va := va) (n := n)
    I.execEL0 I.noA32 I.aa64el0 mem atom.gpr atom.plain.2 I.plain.2.2.2.1
    (by rw [atom.atomic]; simp) (by unfold SizeOK at size; omega) first
  refine badBind guard ?_
  rintro fault cut ⟨he,fr⟩
  cases fault
  case true =>
    simp only [↓reduceIte]
    intro run
    obtain ⟨_, _, ab, _⟩ := bind_ok_elim run
    obtain ⟨_,_,_,abort⟩ := bind_ok_elim ab
    exact abort_noOk _ _ _ _ _ abort
  simp only [Bool.false_eq_true, ↓reduceIte]
  have f := first.trans fr
  have nf : (accessOf acc (IsAligned__1 va n)).fetch = false := by
    unfold accessOf
    rw [atom.gpr]
    rfl
  rcases IsaWitness.Std.Translate.Proof.dataTranslation_cases c (memOf s) _ va nf with ok | faults
  · exact (bad ⟨he.symm,ok⟩).elim
  have J : InScope cut va acc c :=
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.inScope_same_regs_mem (hMF :=
      inferInstance) I f.1 f.2.1
  have hm : memOf cut = memOf s := by unfold memOf; rw [f.2.1]
  refine badBind (IsaWitness.Std.Translate.Proof.translateAddress J (Or.inl atom.gpr) (IsAligned__1
    va n) _) ?_
  rintro ad u ⟨a,member,_,agree,_⟩
  rw [hm] at member
  obtain ⟨kind,level,h⟩ := faults a member
  rw [h] at agree
  have hf : IsFault ad = true := by
    unfold IsFault
    rw [agree.2.1]
    cases kind <;> rfl
  simp only [hf, ↓reduceIte]
  intro run
  obtain ⟨v,w,ab,_⟩ := bind_ok_elim run
  exact abort_noOk _ _ _ _ _ ab

variable [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [IsaWitness.ModelIface.Step.S3Straddle.Facts]
  [sp : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
  [su : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
  [IsaWitness.ModelIface.Arch.S3Straddle.Facts]

theorem atomic_any_reached {W : Footprint} {sX s t : State} {va : BitVec 64} {acc :
  AccessDescriptor}
    {c : Cfg} {n : Nat} {old cmp operand : BitVec (8*n)}
    (back : DataMemoryBacked sX) (inv : ExecInvW W sX s) (entry : MemPremises sX)
    (scope : InScope s va acc c) (atom : AtomicAcc acc)
    (mso : featureAt s.regs .FEAT_MTE_STORE_ONLY = false)
    (width : SizeOK n)
    (run : (Mem.Call.atomic va cmp operand acc).run s = .ok old t) :
    Access va n acc true ∧ (IsAligned__1 va n = true → AtomicPost c va acc cmp operand s old t) ∧
    PathAt (IsAligned__1 va n) va acc cmp operand s old t ∧
    ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∃ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp ∧
        DataChunk (applyUpdate c.ee s.mem alt.update) pa n := by
  have mem := memPremises_of_execInvW' back inv entry
  have nf : (accessOf acc (IsAligned__1 va n)).fetch = false := by
    unfold accessOf
    rw [atom.gpr]
    rfl
  change MemAtomic va cmp operand acc s = .ok old t at run
  obtain ⟨passed,a,pa,attrs,ng,gp,one,ok⟩ := success_facts scope atom mem width run
  have qty : inQuantity16 va n := by
    cases aligned : IsAligned__1 va n
    · apply (inQuantity16Flag_iff va n).mp
      simpa [aligned] using passed
    · have alB : isAligned va n = true := by
        cases h : isAligned va n
        · rw [su.isAligned1_false va n width h] at aligned
          contradiction
        · rfl
      exact sp.inQuantity16_of_aligned width alB
  have guard : ∀ q, Frame s q →
      Runs (if !IsAligned__1 va n then AArch64_UnalignedAccessFaults acc va n else pure false)
        q (fun b z => b = false ∧ Frame q z) := by
    intro q f
    have h := Atomic.exclusiveAtomicAlignment_run (va := va) (n := n) scope.execEL0 scope.noA32
      scope.aa64el0 mem atom.gpr atom.plain.2 scope.plain.2.2.2.1 (by rw [atom.atomic]; simp)
      (by unfold SizeOK at width; omega) f
    simpa only [passed] using h
  have chunks : ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
      ∃ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp ∧
        DataChunk (applyUpdate c.ee s.mem alt.update) pa n := by
    intro alt ha
    have eq : alt = a := by simpa only [one,List.mem_singleton] using ha
    subst alt
    obtain ⟨ram, _, bytes⟩ := quantityBacked_of_execInvW' back inv scope.cfg nf width qty
      a ha pa attrs ng gp ok
    exact ⟨_,_,_,_,ok,ram,fun i hi => Option.isSome_iff_exists.mp (bytes i hi)⟩
  have little := (data_backed_at_call back inv).littleEndian acc.acctype
  unfold runVal at little
  rw [atom.gpr, IsaWitness.Std.LdstKit.bigEndian_run s scope.execEL0 scope.aarch64 scope.noA32
    scope.aa64el0]
    at little
  obtain ⟨v,z,step,post,path⟩ := Atomic.memAtomic_guarded cmp operand scope atom.gpr atom.atomic
    mem.noMTE2 mso (Option.some.inj little) width guard chunks
  rw [run] at step
  cases step
  exact ⟨⟨scope.el0, ⟨.inl atom.gpr,scope.nonsecure,scope.plain⟩,atom.write,width,
    page_of_quantity width qty⟩,post,path,chunks⟩

theorem atomic_reached {W : Footprint} {sX s t : State} {va : BitVec 64} {acc : AccessDescriptor}
    {c : Cfg} {n : Nat} {old cmp operand : BitVec (8*n)}
    (back : DataMemoryBacked sX) (inv : ExecInvW W sX s) (entry : MemPremises sX)
    (scope : InScope s va acc c) (atom : AtomicAcc acc)
    (mso : featureAt s.regs .FEAT_MTE_STORE_ONLY = false)
    (width : SizeOK n) (aligned : IsAligned__1 va (n : Int) = true)
    (run : (Mem.Call.atomic va cmp operand acc).run s = .ok old t) :
    Access va n acc true ∧ AtomicPost c va acc cmp operand s old t ∧
    AccessPath va acc cmp operand s old t ∧
    ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∃ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp ∧
        DataChunk (applyUpdate c.ee s.mem alt.update) pa n := by
  obtain ⟨ax,post,path,chunks⟩ := atomic_any_reached back inv entry scope atom mso width run
  rw [aligned] at path chunks
  exact ⟨ax,post aligned,path,chunks⟩

end TypedMem
end CertiFFI.Card.Execution.Std.Leak
