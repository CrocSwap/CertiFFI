/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.ModelIface.Arch.Export.FetchByBytes
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Comparator.Returned
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.ReturnMemory
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.Comparator.HandlerRun

/-! The fetch of the return instruction, computed from the 36 bytes it reads. -/

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.ReturnFetch
open CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Interrupt.Entry.Interrupted
set_option autoImplicit false
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.ReturnPage
open Sail ArmFull ArmFull.Functions
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Start CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Landed CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Returned
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
/-- the addresses the fetch reads: the instruction and four table words -/
def addrs : List Nat := (List.range 4).map (0x400510800 + ·) ++
  [0x500000000, 0x500001000, 0x500002010, 0x500006880].flatMap fun a => (List.range 8).map (a + ·)
def ks : List (Nat × BitVec 8) := addrs.map fun a => (a, byteR a)
theorem inRam : (addrs.all ramR) = true := by decide +kernel
theorem startMem : memC = patchR (CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness.memoryOf .comparator) := rfl
theorem hyp : Hyp memC ramR byteR := by
  rw [startMem]
  exact holdsBoot .comparator
/-- the example's memory under a name that the kernel cannot unfold -/
theorem sealed : ∃ M, M = memC := ⟨_, rfl⟩
def mem : Std.ExtHashMap Nat (BitVec 8) := sealed.choose
theorem mem_eq : mem = memC := sealed.choose_spec
theorem known : ∀ e ∈ ks, mem.get? e.1 = some e.2 := by
  rw [mem_eq]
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
def out : Out := IsaWitness.Std.FetchByBytes.fetch (IsaWitness.Std.FetchByBytes.front ks fun a => mem.get? a) ∅ 0x510800#64 (CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Returned.q g0 sp0 mem)
theorem good : out.good = true := by krfl
theorem same : out.state.mem = mem := by krfl
theorem two : out.state.regs = { (CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Returned.q g0 sp0 mem).regs with
    bank_Bool := ((CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Returned.q g0 sp0 mem).regs.bank_Bool.set .__InstructionStep false).set .InGuardedPage false } := by
  krfl
theorem step : (CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.Returned.q g0 sp0 mem).regs.bank_Bool .__InstructionStep = false := by krfl
theorem selfSet {K V : Type} [DecidableEq K] (m : Sail.ConcurrencyInterfaceV1.RegMap K V) (k : K) (v : V) (h : m k = v) :
    m.set k v = m := by
  funext j
  by_cases e : j = k
  · subst e; simp [Sail.ConcurrencyInterfaceV1.RegMap.set, h]
  · simp [Sail.ConcurrencyInterfaceV1.RegMap.set, e]
theorem regs : out.state.regs = F g0 sp0 := by
  rw [two, selfSet _ _ _ step]
  rfl
theorem fetchOk : FetchOk g0 sp0 memC := by
  rw [← mem_eq]
  refine ⟨out.state, ?_, regs, same⟩
  have e : IsaWitness.Std.FetchByBytes.memOf out = mem := by
    rw [← same]
    cases out <;> rfl
  exact (IsaWitness.Std.FetchByBytes.fetch_of_known (List.cons_ne_nil _ _) known _ _ rfl e).trans (Out.eq good)
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.Comparator.ReturnFetch
end
