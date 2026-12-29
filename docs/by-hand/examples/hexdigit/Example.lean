module
public import OpenDoor.hexdigit.Proof
public import CertiFFI.Card.Entry.CallSafety.KnownCall
public import CertiFFI.Card.Entry.CallSafety.PlatformConstants

/-! One start state at load address 0x10000000 that meets every condition of `hexdigit.result`:
`x0 = 10`, so `hexdigit(10)` returns `'a'` (97). -/
@[expose] public noncomputable section
namespace OpenDoor.hexdigit.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open CertiFFI.Card.Entry.CallSafety.Claim (memory reg arg Kept)
open CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Memory.WriteGen
open OpenDoor.hexdigit
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

/-- Byte `j` of a list of 32-bit words. -/
def part (ws : List (BitVec 32)) (j : Nat) : BitVec 8 :=
  (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8

/-- Memory at load address 0x10000000: code at 0x10000500, `hextab` at 0x10000530, 0 elsewhere. -/
def page (i : Nat) : BitVec 8 :=
  if 0x10000500 ≤ i ∧ i < 0x10000514 then
    part [0x92400c00, 0x90000001, 0x9114c021, 0x38616800, 0xd65f03c0] (i - 0x10000500)
  else if 0x10000530 ≤ i ∧ i < 0x10000540 then hextab_.bytes[i - 0x10000530]?.getD 0
  else 0

def sites : List Nat := (List.range 5).map (0x10000500 + 4 * ·)
def mapping : Platform.Linked.Mapping := Platform.Linked.mapping sites 0x10000530
abbrev back : BitVec 64 := 0x3000#64
abbrev args : SynCore.Input :=
  ⟨page, ((Vector.replicate 31 0).setIfInBounds 0 10).setIfInBounds 30 back, 0x2000, false, 2#2⟩
abbrev start : State := @Platform.Linked.state args mapping 0x10000500#64
abbrev machine : Env := Platform.Linked.imageEnv page sites back

theorem checked : Platform.Linked.valid mapping page sites back = true := by decide +kernel

theorem placed : Claim.Loaded (accessPlan 0x10000000#64) machine [code 0x10000000#64] :=
  OpenDoor.hexdigit.loaded (by decide) (by decide)
    (Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc (code 0x10000000#64).pc listing)
      (words := listing.words) (count := listing.count) (ret := back) (by decide +kernel))

theorem entered : At machine (Layout.pc (code 0x10000000#64).pc listing 0) start := by
  have entry : Layout.pc (code 0x10000000#64).pc listing 0 = 0x10000500#64 := by decide +kernel
  rw [entry]
  exact Platform.Linked.initialAt (d := args) (m := mapping) (i := 0x10000500) rfl checked (by decide +kernel)

theorem stopLow : machine.ret.toNat < 2^55 := by show back.toNat < 2^55; decide
theorem registers : start.regs.gpr = ((Vector.replicate 31 0).setIfInBounds 0 10).setIfInBounds 30 back := rfl
theorem link : start.regs.gpr[30] = machine.ret := by
  rw [show machine.ret = back from rfl, registers]
  exact Vector.getElem_setIfInBounds_self (by decide)

theorem file_ : FileData start 0x10000000#64 [hextab_] := by
  refine Platform.Linked.fileDataPages_at (d := args) mapping 0x10000500#64 0x10000000#64 [hextab_]
    rfl (by decide +kernel) (by decide) (by decide +kernel) ?_
  intro c hc j hj
  obtain rfl := List.mem_singleton.mp hc
  have htab : ∀ k : Fin 16, page (0x10000530 + k.val) = hextab_.bytes[k.val] := by decide +kernel
  exact htab ⟨j, hj⟩

/-- Keep `s` abstract so Lean does not unfold the concrete start state. -/
theorem apart_of {s : State} (sp : s.regs.SP_EL0 = 0x2000#64) :
    ApartAll [] (⟨true, below s 0, 0⟩ :: (areas s [] () ++ arrayAreas s [] () ++ constantAreas 0x10000000#64 [hextab_])) := by
  show ApartAll [] [⟨true, below s 0, 0⟩, ⟨false, hextab_.start 0x10000000#64, 16⟩]
  rw [below, sp]
  exact Platform.Linked.apart_known (by decide +kernel)

theorem small_ok :
    SmallWith [hextab_] (code 0x10000000#64) [] [] (fun _ _ _ => True) (fun _ _ _ => 0) start () () := by
  refine ⟨trivial, by decide, ?_⟩
  show (1 + 1) * (0 + 0) + (0 + 0 + 2) * (4 * 5 + (16 + 0)) ≤ most
  decide

/-- The call with `x0 = 10` returns after 5 instructions with `w0 = 97` (`'a'`). No condition is left. -/
theorem runs : ∃ t, Run machine 5 start t ∧ t.regs._PC = back ∧
    ∃ g V, atState start g start.regs.SP_EL0 none V t ∧ Claim.reg 32 g 0 = 97#32 := by
  obtain ⟨t, path, _, stop, g, V, last, _, ans, -⟩ :=
    result 0x10000000#64 (by decide) (by decide) (accessPlan 0x10000000#64) machine start
      placed (Platform.Linked.safe checked) (Platform.Linked.det checked) entered nofun file_
      (fun _ h => nomatch h) () trivial () trivial trivial (fun h => absurd rfl h)
      (apart_of rfl) stopLow link
  have harg0 : Claim.arg 32 start 0 = 10#32 := by
    rw [arg_low start 0 (by decide) (by decide), registers]; decide +kernel
  have hval : model 10#32 = 97#32 := by decide +kernel
  refine ⟨t, path, stop, g, V, last, ?_⟩
  rw [Answer.Holds, slice_reg _ 0 32 (.inr (.inl rfl))] at ans
  simpa only [value, harg0, hval] using ans

/-- ALL CONDITIONS CAN HOLD TOGETHER for load address 0x10000000 (with `SmallWith`). -/
theorem can_hold : ¬ ∀ (plan : AccessPlan) (E : Env) (s : State),
    Claim.Called (code 0x10000000#64) [] plan E s <|
      (∀ a ∈ ([] : List Assumed), a.Holds 0x10000000#64 E s) →
      FileData s 0x10000000#64 [hextab_] →
      (∀ w ∈ ([] : List RegBits), w.ok s.regs.gpr) →
      ∀ xs, All E s [] xs →
      ∀ ys, Supply E s [] ys →
      SmallWith [hextab_] (code 0x10000000#64) [] [] (fun _ _ _ => True) (fun _ _ _ => 0) s xs ys →
      ((0 : Nat) ≠ 0 → StackGiven 0 E s) →
      ApartAll [] (⟨true, below s 0, 0⟩ :: (areas s [] xs ++ arrayAreas s [] ys ++ constantAreas 0x10000000#64 [hextab_])) →
      E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret → False :=
  fun bad => bad (accessPlan 0x10000000#64) machine start placed (Platform.Linked.safe checked)
    (Platform.Linked.det checked) entered nofun file_ (fun _ h => nomatch h) () trivial () trivial
    small_ok (fun h => absurd rfl h) (apart_of rfl) stopLow link

end OpenDoor.hexdigit.Example
end
