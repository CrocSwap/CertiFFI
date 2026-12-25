/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.InterruptedShared
public import CertiFFI.Card.Entry.CallSafety.ArrayCalls
public import CertiFFI.Card.Entry.CallSafety.StructClaim
public import CertiFFI.Card.Entry.CallSafety.RetryLookup
public import CertiFFI.Card.Entry.CallSafety.RetryCalls

/-! From a claim to what holds when Linux interrupts the call. Every claim ends in `Returns` or `Stops`. `Returns.interruptible`
and `Stops.interruptible` turn that end into `Interruptible`, for every form alike. Nothing is proved for the program but
`retryable`, a test on its list of instructions that the kernel computes. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Entry.CallSafety.RetryPlan
open OSWitness.Linux
open IsaWitness.Std
set_option autoImplicit false
variable {E : Env} {s : State} {scope : BitVec 64 → Prop} {Done : State → Prop} {pc : BitVec 64}

/-- Like `Returns`, for the calls that Linux interrupts. `declared` is memory that contains the code and all data that the
call touches. `Interrupted.Entry` is what the system provides at the call. `Interrupted.Covered` says what holds then:
every real execution, however often it is interrupted, also while others write outside `declared`, and also if it
has not returned yet. `fits` limits the number of instructions. That the call returns is not said. -/
def Interruptible (E : Env) (s : State) (scope : BitVec 64 → Prop) (fits : Nat → Prop) (Done : State → Prop) : Prop :=
  E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret →
    ∀ (launch : Launch) (declared : BitVec 64 → Prop) (kernel : LinuxK),
      Interrupted.CodeIn E declared → Interrupted.DataIn scope declared → Interrupted.Entry declared kernel s →
      Interrupted.Covered launch declared kernel E s fits Done

/-- The access plan of a function and of the functions that it reaches, in the order of the list. -/
def planOf : List Code → AccessPlan
  | [] => fun _ => none
  | [f] => Layout.plan (fun _ => f.pc) (fun _ => f.width) [f.text]
  | f :: g :: fs => KnownCall.both (Layout.plan (fun _ => f.pc) (fun _ => f.width) [f.text]) (planOf (g :: fs))

/-- Every instruction of these functions may be cut off and started again. -/
def retryable (fs : List Code) : Bool :=
  fs.all fun f => (List.range f.text.count).all fun i => retryOk (f.text.op i) (f.width i)

theorem retries : ∀ {fs : List Code}, retryable fs = true → Retries (planOf fs)
  | [], _ => fun _ _ _ h => nomatch h
  | [f], ok => ofTable (List.all_eq_true.mp ok f List.mem_cons_self)
  | f :: g :: fs, ok => both (ofTable (List.all_eq_true.mp ok f List.mem_cons_self))
      (retries (fs := g :: fs) (by
        rw [retryable, List.all_cons, Bool.and_eq_true] at ok
        exact ok.2))

theorem Returns.interruptible {fs : List Code} {steps : Nat} {fits : Nat → Prop}
    (h : Returns (planOf fs) (Interrupted.cleared E) s scope steps Done) (le : fits steps) (ok : retryable fs = true)
    (good : E.Safe) (start : At E pc s) : Interruptible E s scope fits Done :=
  fun low lr _ _ _ code data entry => Interrupted.cover good start code data (retries ok) entry le (h low lr)

theorem Stops.interruptible {fs : List Code}
    (h : Stops (planOf fs) (Interrupted.cleared E) s scope Done) (ok : retryable fs = true)
    (good : E.Safe) (start : At E pc s) : Interruptible E s scope (fun _ => True) Done :=
  fun low lr _ _ _ code data entry =>
    (h low lr).elim fun _ h => Interrupted.cover good start code data (retries ok) entry trivial h

/-! ### The conditions of the claims at `cleared E`

A claim is used at `cleared E`, which only adds a promise about each step. No condition of a claim reads it. -/
theorem loaded_cleared {plan : AccessPlan} : ∀ {fs : List Code},
    Loaded plan E fs → Loaded plan (Interrupted.cleared E) fs
  | [], _ => trivial
  | [_], h => placed_cleared h
  | _ :: _ :: _, h => ⟨placed_cleared h.1, loaded_cleared h.2⟩

theorem fourBytes_cleared {n ptr : Nat} {xs : List (BitVec (4 * 8))}
    (h : FourBytes n ptr E s xs) : FourBytes n ptr (Interrupted.cleared E) s xs := by clear_entry h

theorem destination_cleared {size ptr bound n : Nat} {ends : Bool}
    (h : Destination size ptr ends bound E s n) : Destination size ptr ends bound (Interrupted.cleared E) s n := by clear_entry h

theorem overlapping_cleared {ptr src bound : Nat} {xs : List (BitVec (4 * 8))}
    (h : Overlapping ptr src bound E s xs) : Overlapping ptr src bound (Interrupted.cleared E) s xs := by clear_entry h

end CertiFFI.Card.Entry.CallSafety.Claim
end
