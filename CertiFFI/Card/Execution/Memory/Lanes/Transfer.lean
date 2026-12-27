/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Memory.Lanes.ReadPath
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

open IsaWitness.Release.Export.Faults (ErrorCallQ)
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

def PriorRead (a : UserRegs) : Prop :=
  ∃ (s : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (b : BitVec (n * 8))
    (z : State), projRegs s = a ∧ Mem_read va n acc s = .ok b z ∧ z.regs = s.regs

def Stopped (ts : List (Fin 32)) (pending : Bool) (a : UserRegs)
    (e : Sail.Error exception) (u : State) : Prop :=
  e = .User (.Error_ExceptionTaken ()) ∧ LaneFault ts a u ∧
    ((Boundary.entryEsr u).toNat >>> 26) % 64 = 0x24 ∧
    (pending = false → projRegs u ≠ a → PriorRead a)

def Traced (ts : List (Fin 32)) (b : Bool) (a : UserRegs)
    (e : Sail.Error exception) (u : State) (p : Prog) (s : State) : Prop :=
  Stopped ts b a e u ∧ ∃ ok, ReadPath u p s ok ∧
    (b = false → projRegs u ≠ a → ok = true)

theorem Traced.lift {ts : List (Fin 32)} {b : Bool} {a : UserRegs}
    {e : Sail.Error exception} {s t u : State} {p q : Prog}
    (step : ∀ {ok}, ReadPath u q t ok → ReadPath u p s ok)
    (h : Traced ts b a e u q t) : Traced ts b a e u p s := by
  obtain ⟨post,ok,trace,pos⟩ := h
  exact ⟨post,ok,step trace,pos⟩

/-- A pending read has succeeded and its writeback has not finished yet. -/
def Transfer (ts : List (Fin 32)) (pending : Bool) (p : Prog) : Prop :=
  ∀ {W : Footprint} {x : State}, DataMemoryBacked x → Mem.Store.MemPremises x →
    W.Pairwise Exception.Disj → ProgSetsSat (CensusSet W) p → p.FramesOK → p.DrawsSafe →
    ∀ G, p.CallArgs @ErrorCallQ G → ∀ s, G s.regs → ExecInvW W x s →
      ∀ e u, p.run s = .error e u → Traced ts pending (projRegs s) e u p s

namespace Transfer
variable {ts : List (Fin 32)} {b : Bool}

theorem finish {p : Prog} (h : BranchTail p) : Transfer [] false p := by
  intro W x _ _ _ _ _ _ G _ s _ _ e u err
  obtain ⟨z, ok⟩ := h.run_ok s
  cases err.symm.trans ok

theorem peek {α : Type} {f : Regs → α} {k : α → Prog} (h : ∀ v, Transfer ts b (k v)) :
    Transfer ts b (.peek f k) := by
  intro W x back mem hd sets frames safe G args s hg hi e u err
  cases sets with | peek sk =>
    cases frames with | peek fr =>
      apply Traced.lift ReadPath.peek
      exact h _ back mem hd (sk _) (fr _) (safe _) _ (args _) s ⟨hg,rfl⟩ hi e u err

theorem read (i : Fin 32) (addr : BitVec 64) (n : Nat) (acc : AccessDescriptor)
    {k : BitVec (n * 8) → Prog} (h : ∀ v, Transfer (i :: ts) true (k v)) :
    Transfer (i :: ts) false (.call (fun _ => .mem (.read addr n acc)) k) := by
  intro W x back mem hd sets frames safe G args s hg hi e u err
  cases sets with | call sk =>
    cases frames with | call fr =>
      have q : PartTakenQ s (.mem (.read addr n acc)) := (args.1 s hg).scope
      have leaves : IsaWitness.Cycle.Proof.S3V2Top.Leaves := inferInstance
      have hp := leaves.memReadPremise_of_readQ_any (va := addr) back mem hi (readQ_of q)
      change EStateM.bind (Mem_read addr n acc) (fun v => (k v).run) s = _ at err
      rcases read_result hi hp with ⟨v,z,ok,inv,regs⟩ | ⟨z,bad,ep,pr,ec⟩
      · simp only [EStateM.bind, ok] at err
        have call : (Call.mem (.read addr n acc)).run s = .ok v z := ok
        obtain ⟨⟨he, fault, ec, _⟩,b,path,_⟩ := h v back mem hd (sk v) (fr v) (safe v) _
          (args.2 v) z ⟨s,z,hg,call,rfl⟩ inv e u err
        have eq : projRegs z = projRegs s := by unfold projRegs; rw [regs]
        rw [eq] at fault
        exact ⟨⟨he, fault, ec, fun _ _ => ⟨s,addr,n,acc,v,z,rfl,ok,regs⟩⟩,
          true,.read ok path,fun _ _ => rfl⟩
      · simp only [EStateM.bind, bad] at err
        cases err
        exact ⟨⟨rfl, ⟨[],i,ts,rfl,by rw [pr]; exact ⟨rfl, fun _ _ => rfl⟩,
          ep,s,addr,n,acc,bad,pr⟩,ec,fun _ hne => (hne pr).elim⟩,
          false,.fault bad,fun _ hne => (hne pr).elim⟩

end Transfer
end CertiFFI.Card.Execution.Memory.Lanes
