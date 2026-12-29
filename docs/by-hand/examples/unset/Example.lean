module
public import OpenDoor.unset.Proof
public import CertiFFI.Card.Walk.Pac.Machine

/-! One start state that meets every condition of `result`, with signing switched on: x0 points to the number -1. -/
@[expose] public noncomputable section
namespace OpenDoor.unset.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Memory.WriteGen
open IsaWitness.Std IsaWitness.Std.Cycle
open CertiFFI.Card.Entry.CallSafety.Claim (memory)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
open OpenDoor.unset OpenDoor.unset.Steps.unset

/-- Byte `j` of a list of 32-bit words. -/
def part (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8

/-- Memory: the code at its address, the number -1 at 0x5020, 0 elsewhere. -/
def page (i : Nat) : BitVec 8 :=
  if 0x10000920 ≤ i ∧ i < 0x10000944 then part [0xd503233f, 0xa9bf7bfd, 0x910003fd, 0xf9400000, 0xa8c17bfd, 0xd50323bf, 0xb100041f, 0x1a9f17e0,
    0xd65f03c0] (i - 0x10000920) else if 0x5020 ≤ i ∧ i < 0x5028 then 0xff else 0

def sites : List Nat := (List.range 9).map (0x10000920 + 4 * ·)
/-- The 16 bytes from 0x5000 on are the stack frame. -/
def mapping := Pac.On.mappingFor sites 0x5020 [5]
abbrev back := 0x3000#64
abbrev machine := Pac.On.outputEnv page sites back 0x5000 16
abbrev args : SynCore.Input :=
  ⟨page, ((Vector.replicate 31 0).setIfInBounds 0 0x5020).setIfInBounds 30 back, 0x5010, false, 0#2⟩
abbrev start := @Pac.On.state args mapping 0x10000920#64

theorem checked : Pac.On.valid mapping page sites back = true := by decide +kernel
theorem writable : mapping.outputOK 0x5000 16 = true := by decide +kernel
theorem readable : mapping.rangeOK 0x5020 8 = true := by decide +kernel
theorem still : seeReset start = start := @Pac.On.Mapping.reset args mapping 0x10000920#64

theorem placed : Loaded (image 0x10000000) (accessPlan 0x10000000) machine :=
  loaded (by decide) (by decide) (Pac.On.links (bytes := page) (sites := sites)
    (pc := site (image 0x10000000)) (words := listing.words) (count := listing.count) (ret := back) (by decide +kernel))

theorem entered : At machine (site (image 0x10000000) 0) start :=
  Pac.On.initialAt (d := args) (i := 0x10000920) rfl checked (by decide +kernel)

theorem signing : Pac.Signing (seeReset start).regs := by
  rw [still]
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold IsaWitness.ModelIface.Step.Pac.NotTrapped; decide +kernel

/-- The kernel's switch for signing is on. -/
theorem on : IsaWitness.ModelIface.Step.Pac.switchedOn (seeReset start).regs = true := by
  rw [still]; unfold IsaWitness.ModelIface.Step.Pac.switchedOn; decide +kernel

theorem top : Pac.topBit start = 48 := by
  unfold Pac.topBit
  rw [still, @Pac.On.Mapping.cfg args mapping 0x10000920#64]
  decide +kernel

/-- The return address has no bits from 48 on. -/
theorem ordinary : ∀ i, Pac.topBit start ≤ i → (start.regs.gpr[30]).getLsbD i = false := by
  intro i hi
  rw [top] at hi
  change (0x3000#64).getLsbD i = false
  by_cases q : i < 64
  · have : ∀ j : Fin 64, 48 ≤ j.val → (0x3000#64).getLsbD j.val = false := by decide
    exact this ⟨i, q⟩ hi
  · exact BitVec.getLsbD_of_ge _ _ (by omega)

theorem stack : StackGiven 16 machine start :=
  ⟨Pac.On.byteBudget (d := args) 0x10000920#64 writable 0x5000 16 (by decide) (by decide) (by decide +kernel) rfl,
    show 16 ≤ 0x5010 by decide, show 0x5010 ≤ 2^55 by decide, show 0x5010 % 16 = 0 by decide⟩

theorem number : ReadOK start (memory start) (BitVec.ofNat 64 0x5020) 8 (-1 : BitVec 64) :=
  Pac.On.readElement (d := args) mapping 0x10000920#64 0x5020 8 (-1 : BitVec 64) rfl readable (by decide +kernel)
def fields : Contents Ticket.parts := (#v[(-1 : BitVec 64)], ())
theorem there : Ticket.base start = 0x5020#64 := by decide +kernel
theorem given : BlockGiven Ticket machine start fields := by
  have holds : Versions.wordView (memory start) (Ticket.base start + BitVec.ofNat 64 0) 8 (-1 : BitVec 64) := by
    rw [there]; exact number.bytes
  refine ⟨?_, ?_, ?_, fun _ => ⟨?_, Holds.field holds trivial, valid_free _ (by decide) _⟩, fun no => absurd rfl no⟩
  · rw [there]; decide
  · rw [there]; decide
  · rw [there]; decide
  · rw [there]; exact ⟨⟨number.low, number.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, number.bytes j hj⟩⟩

/-- The state is a variable, so that Lean never unfolds a concrete one. -/
theorem apart_of {s : State} (sp : s.regs.SP_EL0 = 0x5010#64) (there : Ticket.base s = 0x5020#64) :
    ApartAll [] [(⟨true, below s 16, 16⟩ : Area), ⟨false, Ticket.base s, 8⟩] := by
  intro i j hi hj lt
  have small : j < 2 := hj
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
  refine .inr (.inl ?_)
  show Versions.Apart (below s 16) 16 (Ticket.base s) 8
  unfold below
  rw [sp, there]
  intro k hk
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega
theorem apart : ApartAll [] [(⟨true, below start 16, 16⟩ : Area), ⟨false, Ticket.base start, 8⟩] := apart_of rfl there

/-- The result is written out: no condition is left. -/
theorem runs : ∃ t, Run machine 9 start t ∧ t.regs._PC = 0x3000#64 ∧ ∃ g V, atState start g start.regs.SP_EL0 none V t ∧ Claim.reg 32 g 0 = 1#32 := by
  obtain ⟨t, path, log, stop, g, V, last, kept, answer, -⟩ := result 0x10000000 (by decide) (by decide) (accessPlan 0x10000000) machine start placed
    (Pac.On.outputSafe checked (by decide +kernel) (by decide +kernel)) (Pac.On.det checked) entered ⟨signing, ordinary⟩ (fun _ no => nomatch no)
    (fields, ()) ⟨given, trivial⟩ () trivial trivial (fun _ => stack) apart (by decide +kernel) rfl
  exact ⟨t, path, stop, g, V, last, (slice_reg g 0 32 (.inr (.inl rfl))).symm.trans answer⟩

/-- ALL CONDITIONS CAN HOLD TOGETHER: this start state meets them, with 24 bytes of stack and data. -/
theorem can_hold : ¬ ∀ (plan : AccessPlan) (E : Env) (s : State), Claim.Called (code 0x10000000) [] plan E s <| Claim.CanSign s →
    (∀ w ∈ ([] : List RegBits), w.ok s.regs.gpr) → ∀ xs, All E s [Ticket] xs → ∀ ys, Supply E s [] ys →
    Small [Ticket] [] (fun _ _ _ => True) (fun _ _ _ => 16) s xs ys →
    ((16 : Nat) ≠ 0 → StackGiven 16 E s) → ApartAll [] (⟨true, below s 16, 16⟩ :: (areas s [Ticket] xs ++ arrayAreas s [] ys)) →
    E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret → False :=
  fun bad => bad (accessPlan 0x10000000) machine start placed (Pac.On.outputSafe checked (by decide +kernel) (by decide +kernel)) (Pac.On.det checked) entered
    ⟨signing, ordinary⟩ (fun _ no => nomatch no) (fields, ()) ⟨given, trivial⟩ () trivial ⟨trivial, by decide⟩ (fun _ => stack) apart (by decide +kernel) rfl

end OpenDoor.unset.Example
end

#print axioms OpenDoor.unset.Example.runs
#print axioms OpenDoor.unset.Example.on
#print axioms OpenDoor.unset.Example.can_hold
