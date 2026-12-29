/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.fill4.Proof
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformOutput

/-! One call that meets every condition of `result` at once: `n` = 2, the eight numbers lie at 2^32 and each byte of them is 0xff, SP = 2^32 + 4096, and
vector instructions may run. Only these 32 bytes may be written. -/
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
noncomputable section
namespace OpenDoor.fill4.Example
open CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Memory.WriteGen

def wordByte (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8
def page (i : Nat) : BitVec 8 :=
  if 268437552 ≤ i ∧ i < 268437584 then wordByte [0xb40000e1, 0x4f000420, 0x8b011001, 0xd503201f, 0x3c810400, 0xeb01001f, 0x54ffffc1, 0xd65f03c0] (i - 268437552) else
  if 4294967296 ≤ i ∧ i < 4294967328 then 0xff else 0
def sites : List Nat := (List.range 8).map (fun i => 268437552 + 4 * i)
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 4294967296 [1048576]
abbrev stopPC : BitVec 64 := 0x3000#64
abbrev args : SynCore.Input :=
  ⟨page, (((Vector.replicate 31 (0 : BitVec 64)).setIfInBounds 0 0x100000000).setIfInBounds 1 2).setIfInBounds 30 stopPC, 0x100001000, false, 2#2⟩
abbrev start : State := @Platform.Linked.state args mapping 268437552#64
abbrev machine : Env := Platform.Linked.outputEnv page sites stopPC 4294967296 32
theorem checked : Platform.Linked.valid mapping page sites stopPC = true := by decide +kernel
theorem window : mapping.outputOK 4294967296 32 = true := by decide +kernel
theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ 4294967296 ∨ 4294967296 + 32 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
def onePlan : AccessPlan := Layout.plan (fun _ => code.pc) (fun _ => width) [listing]
theorem loaded : Layout.Placed onePlan machine code.pc listing width :=
  Layout.placed (base := fun _ => code.pc) (width := fun _ => width) (ts := [listing]) (t := listing) (by decide +kernel) (List.Mem.head _)
    (Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc code.pc listing) (words := listing.words) (count := listing.count)
      (ret := stopPC) (by decide +kernel)) (by decide +kernel)
theorem entered : At machine (Layout.pc code.pc listing 0) start := by
  have entry : Layout.pc code.pc listing 0 = BitVec.ofNat 64 268437552 := by decide +kernel
  rw [entry]
  exact Platform.Linked.initialAt (d := args) (m := mapping) (i := 268437552) rfl checked (by decide +kernel)
/-- The premise that no scalar function needs. -/
theorem enabled : Simd.Enabled start := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    change true = false at h
    cases h
  · intro _ _
    rfl
  · intro _ h
    change true = false at h
    cases h
  · rfl
  · intro h
    change false = true at h
    cases h
theorem pointer : ptr start = BitVec.ofNat 64 4294967296 := rfl
theorem stackPointer : start.regs.SP_EL0 = 4294971392#64 := rfl

theorem writable : Access.WriteGrant machine start (BitVec.ofNat 64 4294967296) 32 := by
  have whole := Platform.Linked.Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := stopPC) 268437552#64 window
      4294967296 32 (by decide) (by decide)
  refine ⟨⟨whole.access.low, whole.normal⟩, fun j hj => ?_, whole.inW⟩
  rw [← BitVec.ofNat_add]
  exact (Platform.Linked.Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := stopPC) 268437552#64 window
    (4294967296 + j) 1 (by omega) (by omega)).access
def before : List Word := List.replicate 8 0xffffffff
/-- `result` says of an array that is only written nothing about its numbers before the call. So `before` counts only by its length. -/
theorem given : ArrayGiven array machine start before := by
  refine ⟨rfl, ?_, ?_, fun h => ?_, fun _ => writable⟩
  · change (ptr start).toNat + 4 * before.length ≤ 2^55
    rw [pointer]; decide
  · change (ptr start).toNat % 4 = 0
    rw [pointer]; decide
  · rcases h with h | h <;> cases h

theorem apart (s : State) (a : Area) (meet : List (Nat × Nat × Meet)) : ApartAll meet [⟨true, below s 0, 0⟩, a] := by
  intro i j hi hj lt
  have two : j < 2 := hj
  obtain rfl : i = 0 := by omega
  exact Or.inr (Or.inl fun _ _ => Nat.zero_le _)

/-- The state is a variable here, so that Lean never unfolds a concrete one. -/
theorem satisfiable_of {plan : AccessPlan} {E : Env} {s : State} {xs : List Word} (enabled : Simd.Enabled s)
    (loaded : Claim.Loaded plan E [code]) (safe : E.Safe) (det : CodeDet E.code) (at0 : At E (Layout.pc code.pc code.text 0) s)
    (low : E.ret.toNat < 2^55) (link : s.regs.gpr[30] = E.ret) (given : ArrayGiven array E s xs) (sp : s.regs.SP_EL0 = 4294971392#64)
    (p : ptr s = 4294967296#64) (len : xs.length = 8) :
    SatisfiableVector code [] [] [array] [] [] (fun _ _ _ => True) (fun _ _ _ => 0) 0 := by
  refine ⟨plan, E, s, (), (xs, ()), ?_⟩
  intro n data
  have one : ∀ a ∈ data, a = (⟨true, ptr s, 4 * xs.length⟩ : Area) := fun _ mem => List.mem_singleton.mp mem
  refine ⟨enabled, loaded, safe, det, at0, low, link, (fun _ h => nomatch h), trivial, ⟨given, trivial⟩, trivial, by rw [sp]; decide,
    fun h => absurd rfl h, rfl, ?_, apart s _ _, apart s _ _, ?_, ?_, ⟨?_, trivial⟩⟩
  · intro a mem
    obtain rfl := one a mem
    show 0 < 4 * xs.length; omega
  · intro a mem
    obtain rfl := one a mem
    show 2^32 ≤ (ptr s).toNat
    rw [p]; decide
  · show 4 * xs.length + 0 < 2^32; omega
  · intro _
    show 2 ≤ xs.length; omega
theorem satisfiable : SatisfiableVector code [] [] [array] [] [] (fun _ _ _ => True) (fun _ _ _ => 0) 0 :=
  satisfiable_of enabled loaded safe (Platform.Linked.det checked) entered (by show stopPC.toNat < 2^55; decide) rfl given stackPointer pointer rfl

theorem runs_of {plan : AccessPlan} {E : Env} {s : State} {xs : List Word} (enabled : Simd.Enabled s)
    (loaded : Claim.Loaded plan E [code]) (safe : E.Safe) (det : CodeDet E.code) (at0 : At E (Layout.pc code.pc code.text 0) s)
    (low : E.ret.toNat < 2^55) (link : s.regs.gpr[30] = E.ret) (given : ArrayGiven array E s xs) :
    ∃ t g V, Simd.Run E (cost (count s)) s t ∧ t.regs._PC = E.ret ∧ atState s g s.regs.SP_EL0 none V t ∧
      StoreLoop.Words V (ptr s) 4 (xs.map fun _ => (1 : Word)) := by
  obtain ⟨n, t, steps, log, stop, _, _, g, V, last, _, _, _, _, _, ⟨⟨_, held⟩, _⟩⟩ := result plan E s loaded safe det at0 (fun _ h => nomatch h)
    () trivial (xs, ()) ⟨given, trivial⟩ trivial (fun h => absurd rfl h) (apart s _ _) enabled low link
  obtain rfl : n = cost (count s) := steps _ rfl
  exact ⟨t, g, V, log.run, stop, last, held⟩
/-- NO CONDITION IS LEFT: from this state the function returns after 11 instructions, and the eight numbers from 2^32 on are 1. -/
theorem runs : ∃ t g V, Simd.Run machine 11 start t ∧ t.regs._PC = stopPC ∧ atState start g start.regs.SP_EL0 none V t ∧
    StoreLoop.Words V 4294967296#64 4 (List.replicate 8 (1 : Word)) :=
  runs_of enabled loaded safe (Platform.Linked.det checked) entered (by show stopPC.toNat < 2^55; decide) rfl given

theorem certified : CertifiedVector code [] [] [array] [] [] false 2 .void [] [] []
    (fun _ _ _ => True) (fun _ _ _ => 0) 0 (some fun s _ _ => cost (count s)) value where
  sound := by decide +kernel
  aligned := by decide +kernel
  bounded := by intros; exact ⟨Nat.le_refl 0, rfl⟩
  named := by
    intro s t h
    have e : count s = count t := congrArg BitVec.toNat (h 1 (by decide))
    exact ⟨rfl, rfl, rfl, by simp [e]⟩
  told := rfl
  shiftsTold := rfl
  satisfiable := satisfiable
  works := result

/-- ALL CONDITIONS CAN HOLD TOGETHER: this start state meets them. The type is that of `result` with `False` in the place of what it says about the end, and then `¬`. -/
theorem can_hold : ¬ ∀ (plan : AccessPlan) (E : Env) (s : State), Claim.Called code [] plan E s <|
    (∀ w ∈ ([] : List RegBits), w.ok s.regs.gpr) → ∀ xs : Ins [], All E s [] xs → ∀ ys : Rows [array], Supply E s [array] ys → True →
    (0 ≠ 0 → StackGiven 0 E s) → ApartAll [] (⟨true, below s 0, 0⟩ :: (areas s [] xs ++ arrayAreas s [array] ys)) →
    Simd.Enabled s → E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret → False :=
  fun bad => bad onePlan machine start Example.loaded safe (Platform.Linked.det checked) entered (fun _ h => nomatch h) () trivial (before, ())
    ⟨given, trivial⟩ trivial (fun h => absurd rfl h) (apart start _ _) enabled (by show stopPC.toNat < 2^55; decide) rfl

end OpenDoor.fill4.Example
end
#print axioms OpenDoor.fill4.Example.satisfiable
#print axioms OpenDoor.fill4.Example.runs
#print axioms OpenDoor.fill4.Example.certified
#print axioms OpenDoor.fill4.Example.can_hold
