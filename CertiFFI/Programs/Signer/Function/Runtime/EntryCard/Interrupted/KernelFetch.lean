/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.ModelIface.Arch.Export.FetchByBytes
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.ReturnPage

/-! The fetch of the kernel's return instruction, computed from the 36 bytes it reads. An example gives
the state in which the fetch starts and lets the kernel of Lean compute; the rest is here. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.KernelFetch
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.ReturnPage
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false

/-- The addresses the fetch reads: the instruction and four table words. -/
def addrs : List Nat := (List.range 4).map (0x400510800 + ·) ++
  [0x500000000, 0x500001000, 0x500002010, 0x500006880].flatMap fun a => (List.range 8).map (a + ·)
def ks : List (Nat × BitVec 8) := addrs.map fun a => (a, byteR a)
theorem inRam : (addrs.all ramR) = true := by decide +kernel

/-- The memory `m` holds the 36 bytes. -/
abbrev Holds (m : Mm) : Prop := Hyp m ramR byteR

theorem known {m : Mm} (hyp : Holds m) : ∀ e ∈ ks, m.get? e.1 = some e.2 := by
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
theorem Out.eq {o : Out} (h : o.good = true) :
    o = .ok (.__A64, IsaWitness.Std.Cycle.eretWord) o.state := by
  rw [word_eq]
  exact Out.eq_of h

/-- The fetch from `s`, with the bytes looked up in the list first. -/
def out (m : Mm) (s : St) : Out :=
  IsaWitness.Std.FetchByBytes.fetch (IsaWitness.Std.FetchByBytes.front ks fun a => m.get? a) ∅
    0x510800#64 s

theorem selfSet {K V : Type} [DecidableEq K] (m : Sail.ConcurrencyInterfaceV1.RegMap K V) (k : K)
    (v : V) (h : m k = v) : m.set k v = m := by
  funext j
  by_cases e : j = k
  · subst e; simp [Sail.ConcurrencyInterfaceV1.RegMap.set, h]
  · simp [Sail.ConcurrencyInterfaceV1.RegMap.set, e]

/-- What the model's fetch from `s` gives, once the computed one is known. -/
theorem fetched {m : Mm} {s : St} (hyp : Holds m) (start : s.mem = m)
    (good : (out m s).good = true) (same : (out m s).state.mem = m)
    (two : (out m s).state.regs = { s.regs with
      bank_Bool := (s.regs.bank_Bool.set .__InstructionStep false).set .InGuardedPage false })
    (step : s.regs.bank_Bool .__InstructionStep = false) :
    ∃ f, __FetchInstr 0x510800#64 s = .ok (.__A64, IsaWitness.Std.Cycle.eretWord) f ∧
      f.regs = Register.InGuardedPage.set false s.regs ∧ f.mem = m := by
  refine ⟨(out m s).state, ?_, ?_, same⟩
  · have e : IsaWitness.Std.FetchByBytes.memOf (out m s) = m := by
      refine Eq.trans ?_ same
      cases out m s <;> rfl
    exact (IsaWitness.Std.FetchByBytes.fetch_of_known (List.cons_ne_nil _ _) (known hyp) _ _ start
      e).trans (Out.eq good)
  · rw [two, selfSet _ _ _ step]
    rfl

/-- A memory with the 36 bytes for which `Q` is false, if there is one. The kernel of Lean computes the
fetch only on a closed term, not on a variable, so an example computes it on this memory. If there is
none, it is an arbitrary memory. So the 36 bytes are not a fact about it: `every` supplies them as a
hypothesis. -/
def pick (Q : Mm → Prop) : Mm := Classical.epsilon fun m => Holds m ∧ ¬ Q m

/-- What holds for the picked memory holds for every memory with the 36 bytes. -/
theorem every {Q : Mm → Prop} (one : Holds (pick Q) → Q (pick Q)) {m : Mm} (hyp : Holds m) : Q m := by
  apply Classical.byContradiction
  intro no
  have failing : ∃ m, Holds m ∧ ¬ Q m := ⟨m, hyp, no⟩
  have bad : Holds (pick Q) ∧ ¬ Q (pick Q) := Classical.epsilon_spec failing
  exact bad.2 (one bad.1)
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.KernelFetch
end
