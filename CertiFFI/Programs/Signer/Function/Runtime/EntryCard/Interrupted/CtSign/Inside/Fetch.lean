/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.ModelIface.Arch.Export.FetchByBytes
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.CtSign.Inside.Returned
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.ReturnMemory

/-! The fetch of the return instruction, computed from the 36 bytes it reads. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Inside.Fetch
set_option autoImplicit false
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.ReturnPage
open Sail ArmFull ArmFull.Functions
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Inside.Returned

/-- the addresses the fetch reads: the instruction and four table words -/
def addrs : List Nat := (List.range 4).map (0x400510800 + ·) ++
  [0x500000000, 0x500001000, 0x500002010, 0x500006880].flatMap fun a => (List.range 8).map (a + ·)
/-- The bytes, when hardware may have set the "accessed" flag in the three upper table words. -/
def byteF (x y z : Bool) (a : Nat) : BitVec 8 :=
  if (a = 0x500000001 ∧ x = true) ∨ (a = 0x500001001 ∧ y = true) ∨ (a = 0x500002011 ∧ z = true)
  then byteR a ||| 4#8 else byteR a
def ks (x y z : Bool) : List (Nat × BitVec 8) := addrs.map fun a => (a, byteF x y z a)
theorem inRam : (addrs.all ramR) = true := by decide +kernel

/-- Registers and memory of the return. -/
structure Case where
  f : BitVec 4
  g : Vector (BitVec 64) 31
  sp : BitVec 64
  fs : BitVec 64
  pc : BitVec 64
  m : Std.ExtHashMap Nat (BitVec 8)
instance : Nonempty Case := ⟨⟨0#4, Vector.replicate 31 0#64, 0#64, 0#64, 0#64, ∅⟩⟩

/-- What has to be shown of a case. -/
def Wrong (x y z : Bool) (c : Case) : Prop := Hyp c.m ramR (byteF x y z) ∧ ¬ FetchOk c.f c.g c.sp c.fs c.pc c.m

/-- A case where the fetch would go wrong, if there is one. The kernel computes the fetch only on a
closed term, not on variables, so it is computed here. Only the 36 bytes are used. -/
def bad (x y z : Bool) : Case := Classical.epsilon (Wrong x y z)
theorem known {x y z : Bool} {m : Std.ExtHashMap Nat (BitVec 8)} (hyp : Hyp m ramR (byteF x y z)) :
    ∀ e ∈ ks x y z, m.get? e.1 = some e.2 := by
  intro e he
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
  exact hyp a (List.all_eq_true.mp inRam a ha)
abbrev Out := EStateM.Result (Sail.Error exception) St (__InstrEnc × BitVec 32)
def Out.isA64 (n : BitVec 32) : Out → Bool | .ok (.__A64, w) _ => w == n | _ => false
def Out.good (o : Out) : Bool := o.isA64 0xd69f03e0#32
def Out.state : Out → St | .ok _ t => t | .error _ t => t
theorem word_eq : IsaWitness.Std.Cycle.eretWord = 0xd69f03e0#32 := by decide +kernel
theorem Out.eq_of {o : Out} {n : BitVec 32} (h : o.isA64 n = true) : o = .ok (.__A64, n) o.state := by
  rcases o with ⟨⟨i, w⟩, t⟩ | _
  · cases i
    case __A64 => have e : w = n := eq_of_beq h; subst e; rfl
    all_goals cases h
  · cases h
theorem Out.eq {o : Out} (h : o.good = true) : o = .ok (.__A64, IsaWitness.Std.Cycle.eretWord) o.state := by
  rw [word_eq]
  exact Out.eq_of h
theorem selfSet {K V : Type} [DecidableEq K] (m : Sail.ConcurrencyInterfaceV1.RegMap K V) (k : K)
    (v : V) (h : m k = v) :
    m.set k v = m := by
  funext j
  by_cases e : j = k
  · subst e; simp [Sail.ConcurrencyInterfaceV1.RegMap.set, h]
  · simp [Sail.ConcurrencyInterfaceV1.RegMap.set, e]
def start (x y z : Bool) : St := q (bad x y z).f (bad x y z).g (bad x y z).sp (bad x y z).fs (bad x y z).pc (bad x y z).m
def out (x y z : Bool) : Out :=
  IsaWitness.Std.FetchByBytes.fetch
    (IsaWitness.Std.FetchByBytes.front (ks x y z) fun a => (bad x y z).m.get? a) ∅ 0x510800#64 (start x y z)
/-- The computed facts of one flag pattern. -/
structure Good (x y z : Bool) : Prop where
  good : (out x y z).good = true
  same : (out x y z).state.mem = (bad x y z).m
  two : (out x y z).state.regs = { (start x y z).regs with
    bank_Bool := ((start x y z).regs.bank_Bool.set .__InstructionStep false).set .InGuardedPage false }
  step : (start x y z).regs.bank_Bool .__InstructionStep = false
theorem good000 : Good false false false := ⟨by krfl, by krfl, by krfl, by krfl⟩
theorem good001 : Good false false true := ⟨by krfl, by krfl, by krfl, by krfl⟩
theorem good010 : Good false true false := ⟨by krfl, by krfl, by krfl, by krfl⟩
theorem good011 : Good false true true := ⟨by krfl, by krfl, by krfl, by krfl⟩
theorem good100 : Good true false false := ⟨by krfl, by krfl, by krfl, by krfl⟩
theorem good101 : Good true false true := ⟨by krfl, by krfl, by krfl, by krfl⟩
theorem good110 : Good true true false := ⟨by krfl, by krfl, by krfl, by krfl⟩
theorem good111 : Good true true true := ⟨by krfl, by krfl, by krfl, by krfl⟩
theorem all (x y z : Bool) : Good x y z := by
  match x, y, z with
  | false, false, false => exact good000
  | false, false, true => exact good001
  | false, true, false => exact good010
  | false, true, true => exact good011
  | true, false, false => exact good100
  | true, false, true => exact good101
  | true, true, false => exact good110
  | true, true, true => exact good111
theorem atBad (x y z : Bool) (hyp : Hyp (bad x y z).m ramR (byteF x y z)) :
    FetchOk (bad x y z).f (bad x y z).g (bad x y z).sp (bad x y z).fs (bad x y z).pc (bad x y z).m := by
  obtain ⟨good, same, two, step⟩ := all x y z
  refine ⟨(out x y z).state, ?_, ?_, same⟩
  · have e : IsaWitness.Std.FetchByBytes.memOf (out x y z) = (bad x y z).m := by
      rw [← same]
      cases out x y z <;> rfl
    exact (IsaWitness.Std.FetchByBytes.fetch_of_known (List.cons_ne_nil _ _) (known hyp) _ _ rfl e).trans
      (Out.eq good)
  · rw [two, selfSet _ _ _ step]
    rfl

/-- The fetch of the return instruction succeeds for all registers, on every memory with these 36
bytes, whichever of the three flags are set. -/
theorem fetchOk {f : BitVec 4} {g : Vector (BitVec 64) 31} {sp fs pc : BitVec 64} {m : Std.ExtHashMap Nat (BitVec 8)}
    {x y z : Bool} (hyp : Hyp m ramR (byteF x y z)) : FetchOk f g sp fs pc m := by
  apply Classical.byContradiction
  intro no
  have w : Wrong x y z (bad x y z) := Classical.epsilon_spec ⟨⟨f, g, sp, fs, pc, m⟩, hyp, no⟩
  exact w.2 (atBad x y z w.1)
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Inside.Fetch
end
