/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.Versions
public import CertiFFI.Card.Walk.ByteBudget

/-! What a certificate says about a function that takes numbers and returns a number.

The generator writes `Spec` for each function. Acceptance compares it with a definition of this file.
The kernel must find both equal, so a certificate says what is written here and nothing else.

Nothing is said about the condition flags after the return. -/

@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Claim
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-- The lower `bits` bits of register `x<r>`. The other bits are free. -/
def reg (bits : Nat) (g : Vector (BitVec 64) 31) (r : Nat) : BitVec bits :=
  let word := if h : r < 31 then g[r] else 0
  if h : bits = 64 then h ▸ word else word.extractLsb' 0 bits

/-- An argument: register `x<r>` when the function is called. -/
def arg (bits : Nat) (s : State) (r : Nat) : BitVec bits := reg bits s.regs.gpr r

/-- The memory that the program can read. -/
def memory (s : State) : Bytes := Translate.el0ReadByte? (seeReset s)

/-- The code of one function: its address, its instructions, and the alignment of each access. -/
structure Code where
  pc : BitVec 64
  text : Listing.Text
  width : Nat → Nat

/-- Every function of the list lies in memory at its address. -/
def Loaded (plan : AccessPlan) (E : Env) : List Code → Prop
  | [] => True
  | [f] => Layout.Placed plan E f.pc f.text f.width
  | f :: fs => Layout.Placed plan E f.pc f.text f.width ∧ Loaded plan E fs

/-- The function and all functions that it `reaches` are loaded, the processor is about to run its first
instruction, and `P` follows. `E.Safe`: nobody writes to the code, and the return address is outside. -/
def Called (f : Code) (reaches : List Code) (plan : AccessPlan) (E : Env) (s : State) (P : Prop) : Prop :=
  Loaded plan E (f :: reaches) → E.Safe → CodeDet E.code → At E (Layout.pc f.pc f.text 0) s → P

/-- With the return address in x30, the function returns to it after `steps` instructions. The data that
it touches lies in `scope`. `Done` holds then. -/
def Returns (plan : AccessPlan) (E : Env) (s : State) (scope : BitVec 64 → Prop) (steps : Nat)
    (Done : State → Prop) : Prop :=
  E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret →
    ∃ t, Run E steps s t ∧ Recorded plan E scope steps s t ∧ t.regs._PC = E.ret ∧ Done t

/-- Registers from `x<kept>` on are as before. -/
def Kept (kept : Nat) (s : State) (g : Vector (BitVec 64) 31) : Prop :=
  ∀ j (hj : j < 31), kept ≤ j → g[j] = s.regs.gpr[j]

/-- The function touches no data. It returns `value` in `x<result>`. The stack pointer, the memory and the
registers from `x<kept>` on are as before. -/
def Scalar (bits : Nat) (f : Code) (reaches : List Code) (kept result : Nat)
    (steps : State → Nat) (value : State → BitVec bits) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State), Called f reaches plan E s <|
    Returns plan E s (fun _ => False) (steps s) fun t =>
      ∃ g, atState s g s.regs.SP_EL0 none (memory s) t ∧ Kept kept s g ∧ reg bits g result = value s

/-- Like `Scalar`, and no register but `x<result>` changes. -/
def Exact (f : Code) (result : Nat)
    (steps : State → Nat) (value : State → BitVec 64) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State), Called f [] plan E s <|
    Returns plan E s (fun _ => False) (steps s) fun t =>
      atState s (s.regs.gpr.setIfInBounds result (value s)) s.regs.SP_EL0 none (memory s) t

/-- Like `Scalar`, but the caller lends `frame` bytes below the stack pointer. The function touches no other
data. Afterwards these bytes can hold anything. The rest of the memory is as before. -/
def Frame (bits : Nat) (f : Code) (kept result frame : Nat)
    (steps : State → Nat) (value : State → BitVec bits) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State), Called f [] plan E s <|
    let bottom := s.regs.SP_EL0 - BitVec.ofNat 64 frame
    ByteBudget E s bottom frame →
    (frame ≤ s.regs.SP_EL0.toNat ∧ s.regs.SP_EL0.toNat ≤ 2^55 ∧ s.regs.SP_EL0.toNat % 16 = 0) →
    Returns plan E s (KitMem.InFootX bottom frame) (steps s) fun t =>
      ∃ g V, atState s g s.regs.SP_EL0 none V t ∧ Kept kept s g ∧
        Versions.Effect (memory s) V bottom frame ∧ reg bits g result = value s

/-- The alignment that an instruction needs for its access, in bytes. An instruction without a data
access has 1. A pair that is stored with a new stack pointer has 16. -/
def align : Listing.Op → Nat
  | .stpPre _ => 16
  | .ldp x => register x.sf | .ldpPre x => register x.sf | .ldpPost x => register x.sf
  | .stp x => register x.sf | .stpPost x => register x.sf
  | .ldrU x => register x.v | .ldrPost x => register x.v | .ldrReg x => register x.v | .ldur x => register x.v
  | .strU x => register x.v | .strPost x => register x.v | .strReg x => register x.v | .stur x => register x.v
  | .ldrswU _ | .ldrswReg _ | .ldursw _ => 4
  | .ldrhU _ | .ldrhPost _ | .ldrhReg _ | .ldrshU _ | .ldrshReg _ | .ldursh _ | .strhU _ | .strhReg _ => 2
  | _ => 1
where
  /-- The size bit of the instruction: registers of 64 bits when it is 1, of 32 bits when it is 0. -/
  register (large : BitVec 1) : Nat := if large = 1 then 8 else 4

/-- Every instruction has the alignment above. -/
def Code.aligned (f : Code) : Bool :=
  (List.range f.text.count).all fun i => f.width i == align (f.text.op i)

end CertiFFI.Card.Entry.CallSafety.Claim
end
