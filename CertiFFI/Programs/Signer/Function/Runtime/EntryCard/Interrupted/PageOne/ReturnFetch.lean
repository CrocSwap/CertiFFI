/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.ModelIface.Arch.Export.FetchByBytes
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.PageOne.Landed
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.ReturnMemory

/-! The fetch of the kernel's return instruction, computed from the 36 bytes it reads. -/

@[expose] public noncomputable section
open CertiFFI.Card.Interrupt.Entry CertiFFI.Card.Interrupt.Entry.Interrupted
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne.ReturnFetch
open Sail ArmFull ArmFull.Functions
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.ReturnPage (patchR byteR ramR Hyp
  holdsBoot)
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne.Kernel (ra fetched)
abbrev uu := PageOne.Kernel.u
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
abbrev boot := CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness.memoryOf .seal
def memS : PageOne.Kernel.Mm := patchR boot
def spS : BitVec 64 :=
    (CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness.initial .seal ∅).regs.SP_EL0
/-- The general registers after the mov: a fixed value. -/
def gS : Vector (BitVec 64) 31 := (Vector.ofFn PageOne.pairX).setIfInBounds 0 42#64
def addrs : List Nat := (List.range 4).map (0x400510800 + ·) ++
  [0x500000000, 0x500001000, 0x500002010, 0x500006880].flatMap fun a => (List.range 8).map (a + ·)
def ks : List (Nat × BitVec 8) := addrs.map fun a => (a, byteR a)
theorem inRam : (addrs.all ramR) = true := by decide +kernel
theorem hyp : Hyp memS ramR byteR := holdsBoot .seal
/-- the example's memory under a name that the kernel cannot unfold -/
theorem sealed : ∃ M, M = memS := ⟨_, rfl⟩
def mem : PageOne.Kernel.Mm := sealed.choose
theorem mem_eq : mem = memS := sealed.choose_spec
theorem known : ∀ e ∈ ks, mem.get? e.1 = some e.2 := by
  rw [mem_eq]
  intro e he
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
  exact hyp a (List.all_eq_true.mp inRam a ha)
abbrev St := IsaWitness.Std.State
abbrev Out := EStateM.Result (Sail.Error exception) St (__InstrEnc × BitVec 32)
def Out.isA64 (n : BitVec 32) : Out → Bool | .ok (.__A64, w) _ => w == n | _ => false
def Out.state : Out → St | .ok _ t => t | .error _ t => t
theorem word_eq : IsaWitness.Std.Cycle.eretWord = 0xd69f03e0#32 := by decide +kernel
theorem Out.eq_of {o : Out} {n : BitVec 32} (h : o.isA64 n = true) : o = .ok (.__A64, n) o.state :=
    by
  rcases o with ⟨⟨i, w⟩, t⟩ | _
  · cases i
    case __A64 => have e : w = n := eq_of_beq h; subst e; rfl
    all_goals cases h
  · cases h
/-- The state in which the fetch starts; its registers do not mention the memory. -/
def q (M : PageOne.Kernel.Mm) : St :=
    { CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness.initial .seal M with
  regs := (IsaWitness.Release.Export.KernelReturn.atFetch (uu gS spS ra ∅)).regs }
theorem q_eq (M) : q M = IsaWitness.Release.Export.KernelReturn.atFetch (uu gS spS ra M) := by krfl
def out : Out :=
  IsaWitness.Std.FetchByBytes.fetch
    (IsaWitness.Std.FetchByBytes.front ks fun a => mem.get? a) ∅ 0x510800#64 (q mem)
theorem good : out.isA64 0xd69f03e0#32 = true := by krfl
theorem same : out.state.mem = mem := by krfl
theorem two : out.state.regs = { (q mem).regs with
    bank_Bool := ((q mem).regs.bank_Bool.set .__InstructionStep false).set .InGuardedPage false } :=
      by
  krfl
theorem step : (q mem).regs.bank_Bool .__InstructionStep = false := by krfl
theorem selfSet {K V : Type} [DecidableEq K] (m : Sail.ConcurrencyInterfaceV1.RegMap K V) (k : K)
    (v : V) (h : m k = v) :
    m.set k v = m := by
  funext j
  by_cases e : j = k
  · subst e; simp [Sail.ConcurrencyInterfaceV1.RegMap.set, h]
  · simp [Sail.ConcurrencyInterfaceV1.RegMap.set, e]
theorem regs : out.state.regs = fetched gS spS ra mem := by
  rw [two, selfSet _ _ _ step, q_eq]
  unfold fetched
  generalize (IsaWitness.Release.Export.KernelReturn.atFetch (uu gS spS ra mem)).regs = r
  rfl
theorem fetchOk : PageOne.FetchOk gS spS memS := by
  rw [← mem_eq]
  refine ⟨out.state, ?_, regs, same⟩
  have e : IsaWitness.Std.FetchByBytes.memOf out = mem := by
    rw [← same]
    cases out <;> rfl
  rw [word_eq, ← q_eq]
  exact (IsaWitness.Std.FetchByBytes.fetch_of_known (List.cons_ne_nil _ _) known _ _ rfl e).trans
    (Out.eq_of good)
end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne.ReturnFetch
end
