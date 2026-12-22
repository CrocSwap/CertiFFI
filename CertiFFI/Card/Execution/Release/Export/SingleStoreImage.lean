/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedScope
public import CertiFFI.Card.Execution.Release.Export.SingleReadImage

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.Leak CertiFFI.Card.Execution.Std.Leak
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.Release.Instruction.Lanes.Split (ready frame)
namespace CertiFFI.Card.Execution.Memory.Atomic.OutOfRange
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 30000

private def writeImage (s : State) (va : BitVec 64) (n : Nat) (v : BitVec (n * 8)) : State :=
  { s with mem := (List.range n).foldl (fun m i =>
    m.insert (va + BitVec.ofNat 64 i).toNat (v.extractLsb' (8 * i) 8)) s.mem }

private noncomputable def handler : Handler
  | _, .mem (.write va n _ v), s => .ok () (writeImage s va n v)
  | _, c, s => c.run s

private def prog (va : BitVec 64) (a : AccessDescriptor) : Prog :=
  .call (fun _ => .mem (.write va 8 a 0x1234)) (fun _ => .done)

private theorem replays : CallReplays handler plainWritesR [.write] := by
  intro α c hc s v t hr q
  cases c with
  | mem m =>
    cases m <;> simp [Call.kind, Mem.Call.kind] at hc
    case write va n a w =>
      change EStateM.Result.ok () (writeImage s va n w) = _ at hr
      cases hr
      exact replayWrites_store s va n w q
  | exc e => cases e <;> simp [Call.kind, Exc.kind] at hc
  | sys op => cases op <;> simp [Call.kind] at hc
  | userSys op => cases op <;> simp [Call.kind] at hc
  | _ => simp [Call.kind] at hc


variable [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.S3Straddle.Facts]

theorem gb10_store_abort_frame :
    ∃ z, (Mem.Call.write B 8 storeAcc 0x1234).run start =
      .error (.User (.Error_ExceptionTaken ())) z ∧ terminal z := by
  have sc := scopeAt IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.MappedScope.store_scope rfl
  have store : StoreAcc storeAcc := ⟨.inl rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨z,ab,ht⟩ := memSet2_data_quantity_fault_taken_with_terminal
    (terminal := terminal) (n := 8) sc store memory rfl 0x1234 false
    (by decide) (by unfold inQuantity16; decide +kernel) little (terminalAt sc rfl)
  exact ⟨z,ab,ht⟩

theorem single_store_image_sat (f : State) (old : BitVec 64 → BitVec 8) :
    ∃ (s z g : State) (a : AccessDescriptor) (H : Handler) (p : Prog),
      CallReplays H plainWritesR [.write] ∧
      p = .call (fun _ => .mem (.write 0x1000000000000#64 8 a 0x1234)) (fun _ => .done) ∧
      CutCoupled H plainAccsR plainWritesR p s f ∧
      Prog.runWith (fun c => c.run) p s = .error (.User (.Error_ExceptionTaken ())) z ∧
      Prog.runWith H p f = .ok () g ∧
      (∀ q, imageByte g q = replayWrites (imageByte f) (byteWrites 0x1000000000000#64 0x1234#64 8)
        q) ∧
      MemAbortCut s z [(true, 0x1000000000000#64, 8)] 0 [] ∧ runBytes s z = [] ∧
      ∀ q : BitVec 64, q.toNat < 2 ^ 55 →
        (∀ b, el0ReadByte? s q = some b → old q = b) →
        ∀ b, el0ReadByte? z q = some b → old q = b := by
  obtain ⟨z,err,ht⟩ := gb10_store_abort_frame
  let p := prog B storeAcc
  let g := writeImage f B 8 0x1234
  have nil3 : runBytesV3 start z = [] := by rw [runBytesV3, ht.2.2.1]; rfl
  have nil := (runBytesV3_eq (noSveData_of_traceNilV3 ht.2.2.1)).symm.trans nil3
  have cut : MemAbortCut start z [(true, B, 8)] 0 [] :=
    ⟨⟨ht.2.1, Nat.zero_le _, by simp [nil], rfl, fun q _ b => by rw [preserve ht q]; exact id⟩,
     by decide +kernel⟩
  refine ⟨start,z,g,storeAcc,handler,p,replays,rfl,?_,?_,rfl,
    replayWrites_store f B 8 0x1234,cut,nil,?_⟩
  · exact CutCoupled.store_abort (op := fun _ => .mem (.write B 8 storeAcc 0x1234))
      (cont := fun _ => .done) (va := B) (n := 8) (a := storeAcc)
      (w := 0x1234) (i := 0) (g := g) (t := z) (.inl rfl) rfl err cut (by decide)
  · have e : (Call.mem (.write B 8 storeAcc 0x1234)).run start =
        .error (.User (.Error_ExceptionTaken ())) z := err
    simp only [p, prog, Prog.runWith, e]
  · intro q _ ho b
    rw [preserve ht q]
    exact ho b

end CertiFFI.Card.Execution.Memory.Atomic.OutOfRange
