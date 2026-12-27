/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Release.Export.StructureRead
public import CertiFFI.Card.Execution.Release.Export.EffectsTerminal
public import IsaWitness.Cycle.Export.UserSimdStructL5AP3
public import CertiFFI.Card.Execution.Cycle.Export.SimdStructL5BP2
import IsaWitness.ModelIface.Arch.Export.UserEntryVlow
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

open IsaWitness.Release.Export.Faults (simpleKinds)
@[expose] public noncomputable section
open IsaWitness.Release
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Instruction.Lanes
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory CertiFFI.Card.Execution.Release.Export.Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User CertiFFI.Card.Execution.Proof
open CertiFFI.Card.Execution.Release.Export.Faults
namespace CertiFFI.Card.Execution.Memory.Lanes
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

open IsaWitness.Cycle.Proof.User.Lanes IsaWitness.Cycle.Proof.User.Effects CertiFFI.Card.Execution.Proof.Effects
open IsaWitness.Cycle.Proof.User.Faults (BranchTail)
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Forms.Impl.SimdControlFacts

/-- A path in the executed program ending at a failing lane read. The flag is set only
by a successful read whose continuation starts in that read's actual output state. -/
inductive ReadPath (u : State) : Prog → State → Bool → Prop where
  | fault {s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
      {k : BitVec (n * 8) → Prog} :
      Mem_read va n acc s = .error (.User (.Error_ExceptionTaken ())) u →
      ReadPath u (.call (fun _ => .mem (.read va n acc)) k) s false
  | read {s t : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
      {k : BitVec (n * 8) → Prog} {v : BitVec (n * 8)} {b : Bool} :
      Mem_read va n acc s = .ok v t → ReadPath u (k v) t b →
      ReadPath u (.call (fun _ => .mem (.read va n acc)) k) s true
  | call {α : Type} {c : State → Call α} {k : α → Prog} {v : α} {s t : State} {b : Bool} :
      (c s).kind ∈ .takeException :: simpleKinds →
      (c s).run s = .ok v t → ReadPath u (k v) t b → ReadPath u (.call c k) s b
  | write {g : State → Regs → Regs} {fp : Footprint} {k : Prog} {s : State} {b : Bool} :
      ReadPath u k {s with regs := g s s.regs} b → ReadPath u (.setRegs g fp k) s b
  | peek {α : Type} {f : Regs → α} {k : α → Prog} {s : State} {b : Bool} :
      ReadPath u (k (f s.regs)) s b → ReadPath u (.peek f k) s b
  | choice {α : Type} {d : Undef α} {site : Nat} {k : α → Prog} {s : State} {b : Bool} {v : α} :
      d.run (nextLabel site s) (bumpState site s) = .ok v (bumpState site s) →
      ReadPath u (k v) (bumpState site s) b → ReadPath u (.choose site d k) s b
  | bump {site : Nat} {k : Prog} {s : State} {b : Bool} :
      ReadPath u k (bumpState site s) b → ReadPath u (.bump site k) s b
  | skip {ks : Regs → List Nat} {k : Prog} {s : State} {b : Bool} :
      ReadPath u k (skipState (ks s.regs) s) b → ReadPath u (.skip ks k) s b
  | yes {c : State → Bool} {p q : Prog} {s : State} {b : Bool} :
      c s = true → ReadPath u p s b → ReadPath u (.test c p q) s b
  | no {c : State → Bool} {p q : Prog} {s : State} {b : Bool} :
      ¬ c s = true → ReadPath u q s b → ReadPath u (.test c p q) s b

end CertiFFI.Card.Execution.Memory.Lanes
