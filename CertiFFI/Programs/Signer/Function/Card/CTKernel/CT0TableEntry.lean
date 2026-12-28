/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0TableLinked
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.SharedFunctionEntry

/-! Standalone entry for the table pilot. The output starts at the bottom
of the private stack. The SP excludes all 32 public spill bytes. -/
open IsaWitness.Release.TwoRun.StoreFrame (Destination)
@[expose] public noncomputable section
attribute [local instance] CertiFFI.Programs.Signer.Function.Card.CTKernel.Load.signed
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.TableRecorded
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Entry
open CertiFFI.Card.Rules.Release.TwoRun.StoreFrame
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtTableSelectBlocks
open EntryCT0 CertiFFI.Card.Rules.Release.Export.KitMem OSWitness.Machine
open CT0Recorded CT0Route CT0ScIsZero
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

def scope (q : VA) := ctInnerStack (Shared.args.sp0 - 32#64) q ∨ ctRodataScope Shared.layout q
def bottom := Shared.args.sp0 - 4128#64
def top := Shared.args.sp0 - 32#64
def registers : Vector VA 31 :=
  Vector.ofFn fun j => if j.val = 30 then Shared.args.ret else if j.val = 0 then bottom else 0

def functionEntry : Shared.FunctionEntry :=
  ⟨pcAt base 0,top,registers,⟨_,tsCode 0 (by decide)⟩,rfl⟩

def start (i : Fin 2) := redirectAt (Shared.state i) (pcAt base 0) registers top
def context (i : Fin 2) : Context :=
  ⟨Shared.base,Shared.args.ret,ctSignSec Shared.args (Shared.state i),(start i).regs⟩

variable (i : Fin 2)

theorem front : Walks (seeReset (Shared.state i)) (seeReset (start i)) :=
  functionEntry.front i

theorem initial : At env (pcAt base 0) (start i) :=
  functionEntry.initial i

theorem setupAt : Setup (context i).r0 (seeReset (start i)) :=
  functionEntry.setup i

theorem stack : CalleeFrame.ByteBudget env (start i) bottom 4128 :=
  functionEntry.stack i

theorem privateScope (q : VA) (h : scope q) (w : TagClosed env.writes q) :
    Destination (fun pa => ¬ (context i).sec pa) (seeReset (start i)) q 1 :=
  functionEntry.privacy i q h w

theorem atEntry (pre : entryPre env scope base leaf (start i)) :
    ∃ z, Run env 1320 (start i) z ∧ z.regs._PC = env.ret ∧
      Recorded (tablePlan (context i)) env scope 1320 (start i) z ∧
      (∀ main k, ReturningRows env scope (start i) main k) ∧
      Views env scope (tablePlan (context i)) (start i) (context i) :=
  linked (c := context i) rfl scope (initial i) pre (setupAt i) (privateScope i)

end CertiFFI.Programs.Signer.Function.Card.CTKernel.TableRecorded
end
