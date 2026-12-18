/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.UserView

/-!
# `Release.Export.Waypoint.Mem`: waypoint states from a recording (D2303 W2a)

A recorded waypoint is the EL0 view a ptrace recorder sees: `X0..X30`, `SP_EL0`, the PC, NZCV
(`Rec`), and the bytes of a memory footprint. The rest of the model state (system registers,
translation tables) is a template `T` built from the OS contract (D2303 design point), never
recorded.

* `mkMem ram b`: the footprint memory, byte `b x` at every address of `ram` and nothing else;
  `get?_mkMem`: a read is `if x ∈ ram then some (b x) else none`, so a per-address fact about
  the waypoint's memory is decided on `ram` membership and `b` (the E2 measurement: no hash map
  reduction in the kernel);
* `mkState T r ram b`: the waypoint state, the template's system part with the recorded EL0
  registers and the footprint memory; `mkState_gpr`, `mkState_pc`, `mkState_sp`, `mkState_mem`,
  `mkState_el`: its projections.
-/
@[expose] public section
open IsaWitness.Std

namespace CertiFFI.Card.Rules.Release.Export.Waypoint
set_option autoImplicit false

/-- The footprint memory: byte `b x` at each address `x ∈ ram`. -/
def mkMem (ram : List Nat) (b : Nat → BitVec 8) : Std.ExtHashMap Nat (BitVec 8) :=
  ram.foldl (fun m x => m.insert x (b x)) ∅

private theorem get?_fold (b : Nat → BitVec 8) (x : Nat) (l : List Nat)
    (m : Std.ExtHashMap Nat (BitVec 8)) :
    (l.foldl (fun a j => a.insert j (b j)) m).get? x =
      if x ∈ l then some (b x) else m.get? x := by
  revert m
  induction l with
  | nil => intro m; simp
  | cons a l ih =>
    intro m
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases h : a = x
    · subst a; simp [Std.ExtHashMap.get?_eq_getElem?]
    · simp [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, h, Ne.symm h]

/-- **A footprint read**: present exactly on the footprint, with the recorded byte. -/
theorem get?_mkMem (ram : List Nat) (b : Nat → BitVec 8) (x : Nat) :
    (mkMem ram b).get? x = if x ∈ ram then some (b x) else none := by
  unfold mkMem
  rw [get?_fold, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_empty]

/-- The `n` addresses from `lo` (one footprint interval). -/
def span (lo n : Nat) : List Nat := (List.range n).map (lo + ·)

theorem mem_span {lo n x : Nat} : x ∈ span lo n ↔ lo ≤ x ∧ x < lo + n := by
  unfold span
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro h; exact ⟨x - lo, by omega, by omega⟩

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

variable (T : State) (r : Rec) (ram : List Nat) (b : Nat → BitVec 8)

theorem mkState_gpr : (mkState T r ram b).regs.gpr = r.gpr := rfl
theorem mkState_pc : (mkState T r ram b).regs._PC = r.pc := rfl
theorem mkState_sp : (mkState T r ram b).regs.SP_EL0 = r.sp := rfl
theorem mkState_mem : (mkState T r ram b).mem = mkMem ram b := rfl
theorem mkState_el : (mkState T r ram b).regs.PSTATE.EL = T.regs.PSTATE.EL := rfl

/-- A footprint read of the waypoint state. -/
theorem mkState_get? (x : Nat) :
    (mkState T r ram b).mem.get? x = if x ∈ ram then some (b x) else none :=
  get?_mkMem ram b x

end CertiFFI.Card.Rules.Release.Export.Waypoint
