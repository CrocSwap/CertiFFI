/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.Range

/-! Candidate descriptions only. Matching layouts and register values, discharging
permissions and connecting a row to the actual prefix are separate obligations. -/
@[expose] public section
namespace CertiFFI.Card.Entry.CallSafety.Rows
set_option autoImplicit false

inductive Mode where
  | read
  | write
  | inoutBuffer
  deriving DecidableEq, Repr

/-- Root 0 is entry SP, 1+r is entry Xr for r < 31, and 32 onward
are supplied by the layout. Different IDs do not imply separation. -/
structure Arg where
  reg : Nat
  root : Nat
  off : Int
  stride : Int
  deriving DecidableEq, Repr

def Arg.addr (a : Arg) (roots : Nat → BitVec 64) (i : Nat) : BitVec 64 :=
  roots a.root + BitVec.ofInt 64 (a.off + a.stride * (i : Int))

/-- A shared alias group records a permitted alias. Disjointness, where
required, must be checked independently. Alignment 1 permits byte access. -/
structure Window where
  root : Nat
  span : Range.Slice
  mode : Mode
  align : Nat
  aliasGroup : Option Nat
  guard : Nat

/-- Static symbol IDs are layout indices. Word indices are relative to the
caller. Guard 0 is unconditional. Iterations satisfy i < count. SP is a
signed displacement from caller entry and depth is measured below site SP. -/
structure Row where
  caller : Nat
  word : Nat
  target : Nat
  guard : Nat
  count : Nat
  depth : Nat
  sp : Int
  args : List Arg
  windows : List Window

def Row.resume (r : Row) : Nat := r.word + 1

def Row.pc (r : Row) (base : BitVec 64) : BitVec 64 :=
  base + BitVec.ofNat 64 (4 * r.word)

def Row.spAt (r : Row) (entrySP : BitVec 64) : BitVec 64 :=
  entrySP + BitVec.ofInt 64 r.sp

def Row.binds (r : Row) (i : Nat) (entrySP sp : BitVec 64)
    (roots : Nat → BitVec 64) (gpr : Vector (BitVec 64) 31) : Prop :=
  i < r.count ∧ roots 0 = entrySP ∧ sp = r.spAt entrySP ∧
    ∀ a ∈ r.args, ∃ h : a.reg < 31, gpr[a.reg]'h = a.addr roots i

end CertiFFI.Card.Entry.CallSafety.Rows
end
