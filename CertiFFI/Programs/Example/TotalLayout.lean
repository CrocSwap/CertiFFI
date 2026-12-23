/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Example.Bump
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Entry.CallSafety.LoopBranch
public import CertiFFI.Card.Entry.CallSafety.LoopArray
public import CertiFFI.Card.Entry.CallSafety.LoopControl
public import CertiFFI.Card.Entry.CallSafety.LoadPost

@[expose] public noncomputable section
namespace CertiFFI.Programs.Example.Demo.total
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open OSWitness.Machine
attribute [local instance] SveV1Closed.step_StepFacts
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

def ops : Nat → Listing.Op
  | 0 => .orr ⟨1,0,0,0,31,3⟩
  | 1 => .movz ⟨1,0,0,0⟩
  | 2 => .cbz ⟨1,5,1⟩
  | 3 => .ldrPost ⟨1,8,3,2⟩
  | 4 => .addShift ⟨1,0,2,0,0,0⟩
  | 5 => .subsImm ⟨1,1,1,1,0⟩
  | 6 => .condBranch ⟨0x7fffd,1⟩
  | _ => .ret retX30Fields

def listing : Listing.Text where
  entry := 0
  count := 8
  words i := (ops i).encode
  op := ops
  flow i := (ops i).indices i

def width (i : Nat) : Nat := if i = 3 then 8 else 1
abbrev site (img : Image) := Layout.pc img.totalPC listing
abbrev Loaded (img : Image) (plan : AccessPlan) (E : Env) :=
  Layout.Placed plan E img.totalPC listing width

def scope (base : BitVec 64) (n : Nat) (p : BitVec 64) : Prop :=
  ∃ i < 8*n, p = base + BitVec.ofNat 64 i

def addr (base : BitVec 64) (i : Nat) := base + BitVec.ofNat 64 (8 * i)

structure Input (s : State) (xs : List (BitVec 64)) : Prop where
  len : s.regs.gpr[1].toNat = xs.length
  low : s.regs.gpr[0].toNat + 8*xs.length ≤ 2^55
  aligned : s.regs.gpr[0].toNat % 8 = 0
  read : ∀ i (hi : i < xs.length),
    ReadOK s (initial s).V (addr s.regs.gpr[0] i) 8 xs[i]

theorem Input.span {s : State} {xs : List (BitVec 64)} (inp : Input s xs)
    {i : Nat} (hi : i < xs.length) :
    SpanAt (scope s.regs.gpr[0] xs.length) (addr s.regs.gpr[0] i) 8 8 := by
  have whole : SpanAt (scope s.regs.gpr[0] xs.length) s.regs.gpr[0] (8*xs.length) 8 :=
    ⟨inp.low, inp.aligned, fun j h => ⟨j,h,rfl⟩⟩
  apply whole.narrow (8 * i) (by omega) rfl
  have := inp.low
  have := inp.aligned
  change (s.regs.gpr[0] + BitVec.ofNat 64 (8 * i)).toNat % 8 = 0
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

def Same (s : State) (g : Vector (BitVec 64) 31) : Prop :=
  ∀ j (hj : j < 31), 4 ≤ j → g[j] = s.regs.gpr[j]

def Head (s : State) (n i : Nat) (acc : BitVec 64) (u : State) : Prop :=
  ∃ g : Vector (BitVec 64) 31, atState s g s.regs.SP_EL0 none (initial s).V u ∧
    Same s g ∧ g[0] = acc ∧ g[1].toNat = n - i ∧ g[3] = addr s.regs.gpr[0] i

def Done (s : State) (acc : BitVec 64) (u : State) : Prop :=
  ∃ g : Vector (BitVec 64) 31, atState s g s.regs.SP_EL0 none (initial s).V u ∧
    Same s g ∧ g[0] = acc

end CertiFFI.Programs.Example.Demo.total
end
