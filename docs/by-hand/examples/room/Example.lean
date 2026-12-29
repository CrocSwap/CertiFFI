module
public import OpenDoor.room.Proof
public import CertiFFI.Card.Walk.Pac.Machine

/-! One start state that meets every condition of `result`, with signing switched on: n = 1000. -/
@[expose] public noncomputable section
namespace OpenDoor.room.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
open OpenDoor.room OpenDoor.room.Steps.room

/-- Byte `j` of a list of 32-bit words. -/
def part (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8

/-- Memory: the code at its address, 0 elsewhere. -/
def page (i : Nat) : BitVec 8 :=
  if 0x100007f0 ≤ i ∧ i < 0x10000810 then part [0xd503233f, 0xa9bf7bfd, 0x91003401, 0x910003fd, 0x8b400c20, 0xa8c17bfd, 0xd50323bf,
    0xd65f03c0] (i - 0x100007f0) else 0

def sites : List Nat := [0x100007f0, 0x100007f4, 0x100007f8, 0x100007fc, 0x10000800, 0x10000804, 0x10000808, 0x1000080c]
/-- The 16 bytes from 0x5000 on are the stack frame. -/
def mapping := Pac.On.mappingFor sites 256 [5]
abbrev back := 0x3000#64
abbrev machine := Pac.On.outputEnv page sites back 0x5000 16
abbrev args : SynCore.Input :=
  ⟨page, ((Vector.replicate 31 0).setIfInBounds 0 1000).setIfInBounds 30 back, 0x5010, false, 0#2⟩
abbrev start := @Pac.On.state args mapping 0x100007f0#64

theorem checked : Pac.On.valid mapping page sites back = true := by decide +kernel
theorem writable : mapping.outputOK 0x5000 16 = true := by decide +kernel
theorem still : seeReset start = start := @Pac.On.Mapping.reset args mapping 0x100007f0#64

theorem placed : Loaded image accessPlan machine :=
  loaded (Pac.On.links (bytes := page) (sites := sites)
    (pc := site image) (words := listing.words) (count := listing.count) (ret := back) (by decide +kernel))

theorem entered : At machine (site image 0) start :=
  Pac.On.initialAt (d := args) (i := 0x100007f0) rfl checked (by decide +kernel)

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
  rw [still, @Pac.On.Mapping.cfg args mapping 0x100007f0#64]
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

theorem grant : ByteBudget machine start (start.regs.SP_EL0 - BitVec.ofNat 64 16) 16 :=
  Pac.On.byteBudget (d := args) 0x100007f0#64 writable 0x5000 16 (by decide) (by decide) (by decide +kernel) rfl

/-- The result is written out: no condition is left. -/
theorem runs : ∃ t, Run machine 8 start t ∧
    Recorded accessPlan machine (KitMem.InFootX (start.regs.SP_EL0 - BitVec.ofNat 64 16) 16) 8 start t ∧
    t.regs._PC = 0x3000#64 ∧ ∃ g V, atState start g start.regs.SP_EL0 none V t ∧ Claim.Kept 2 start g ∧
      Claim.reg 64 g 0 = 1138#64 := by
  obtain ⟨t, path, log, stop, g, V, there, kept, -, value⟩ := result accessPlan machine start placed
    (Pac.On.outputSafe checked (by decide +kernel) (by decide +kernel)) (Pac.On.det checked) entered signing ordinary grant
    (by change 16 ≤ 0x5010 ∧ 0x5010 ≤ 2^55 ∧ 0x5010 % 16 = 0; decide) (by decide +kernel) rfl
  have number : model (Claim.arg 64 start 0) = 1138#64 := by decide +kernel
  exact ⟨t, path, log, stop, g, V, there, kept, value.trans number⟩

/-- ALL CONDITIONS CAN HOLD TOGETHER: this start state meets them. The type is that of `result` with `False` in the place of what it says about the end, and then `¬`. -/
theorem can_hold : ¬ ∀ (plan : AccessPlan) (E : Env) (s : State), Claim.Called code [] plan E s <|
    Pac.Signing (seeReset s).regs → (∀ i, Pac.topBit s ≤ i → (s.regs.gpr[30]).getLsbD i = false) →
    let bottom := s.regs.SP_EL0 - BitVec.ofNat 64 16
    ByteBudget E s bottom 16 → (16 ≤ s.regs.SP_EL0.toNat ∧ s.regs.SP_EL0.toNat ≤ 2^55 ∧ s.regs.SP_EL0.toNat % 16 = 0) →
    E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret → False :=
  fun bad => bad accessPlan machine start placed (Pac.On.outputSafe checked (by decide +kernel) (by decide +kernel)) (Pac.On.det checked) entered
    signing ordinary grant (by change 16 ≤ 0x5010 ∧ 0x5010 ≤ 2^55 ∧ 0x5010 % 16 = 0; decide) (by decide +kernel) rfl

end OpenDoor.room.Example
end

#print axioms OpenDoor.room.Example.runs
#print axioms OpenDoor.room.Example.on
#print axioms OpenDoor.room.Example.can_hold
