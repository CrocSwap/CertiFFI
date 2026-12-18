/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Vocab

@[expose] public section
open IsaWitness.Std
namespace CertiFFI.Card.Rules.Release.Export.Waypoint
set_option autoImplicit false

/-- The footprint memory: byte `b x` at each address `x ∈ ram`. -/
def mkMem (ram : List Nat) (b : Nat → BitVec 8) : Std.ExtHashMap Nat (BitVec 8) :=
  ram.foldl (fun m x => m.insert x (b x)) ∅

/-- The `n` addresses from `lo` (one footprint interval). -/
def span (lo n : Nat) : List Nat := (List.range n).map (lo + ·)

/-- The recorded EL0 registers of a waypoint. -/
structure Rec where
  gpr : Vector (BitVec 64) 31
  sp : BitVec 64
  pc : BitVec 64
  nzcv : BitVec 4

/-- **The waypoint state**: template `T`'s system part, the recorded EL0 registers, the
footprint memory. -/
def mkState (T : State) (r : Rec) (ram : List Nat) (b : Nat → BitVec 8) : State :=
  { T with
    regs := { T.regs with
      gpr := r.gpr
      SP_EL0 := r.sp
      _PC := r.pc
      PSTATE := { T.regs.PSTATE with
        N := r.nzcv.extractLsb' 3 1, Z := r.nzcv.extractLsb' 2 1
        C := r.nzcv.extractLsb' 1 1, V := r.nzcv.extractLsb' 0 1 } }
    mem := mkMem ram b }

end CertiFFI.Card.Rules.Release.Export.Waypoint
