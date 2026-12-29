module
public import OpenDoor.clear8.Proof
public import CertiFFI.Card.Entry.CallSafety.PlatformStack
public import CertiFFI.Card.Entry.CallSafety.PlatformOutput

/-! One call that meets every condition of `result` at once: the struct lies at 2^32 and each of its 64 bytes is 0xff, SP = 2^32 + 4096, and vector
instructions may run. Only these 64 bytes may be written. -/
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
@[expose] public noncomputable section
namespace OpenDoor.clear8.Example
open CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Memory.WriteGen

def wordByte (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8
def page (i : Nat) : BitVec 8 :=
  if 268437552 ≤ i ∧ i < 268437568 then wordByte [0x4f000400, 0xad000000, 0xad010000, 0xd65f03c0] (i - 268437552) else
  if 4294967296 ≤ i ∧ i < 4294967360 then 0xff else 0
def sites : List Nat := (List.range 4).map (fun i => 268437552 + 4 * i)
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 4294967296 [1048576]
abbrev stopPC : BitVec 64 := 0x3000#64
abbrev args : SynCore.Input :=
  ⟨page, ((Vector.replicate 31 (0 : BitVec 64)).setIfInBounds 0 0x100000000).setIfInBounds 30 stopPC, 0x100001000, false, 2#2⟩
abbrev start : State := @Platform.Linked.state args mapping 268437552#64
abbrev machine : Env := Platform.Linked.outputEnv page sites stopPC 4294967296 64
theorem checked : Platform.Linked.valid mapping page sites stopPC = true := by decide +kernel
theorem window : mapping.outputOK 4294967296 64 = true := by decide +kernel
theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ 4294967296 ∨ 4294967296 + 64 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
def onePlan : AccessPlan := Layout.plan (fun _ => code.pc) (fun _ => width) [listing]
theorem loaded : Layout.Placed onePlan machine code.pc listing width :=
  Layout.placed (base := fun _ => code.pc) (width := fun _ => width) (ts := [listing]) (t := listing) (by decide +kernel) (List.Mem.head _)
    (Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc code.pc listing) (words := listing.words) (count := listing.count)
      (ret := stopPC) (by decide +kernel)) rows
theorem entered : At machine (site 0) start := by
  have entry : site 0 = BitVec.ofNat 64 268437552 := by decide +kernel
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
theorem pointer : Eight.base start = BitVec.ofNat 64 4294967296 := rfl
theorem stackPointer : start.regs.SP_EL0 = 4294971392#64 := rfl

theorem writable : Access.WriteGrant machine start (BitVec.ofNat 64 4294967296) 64 := by
  have whole := Platform.Linked.Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := stopPC) 268437552#64 window
      4294967296 64 (by decide) (by decide)
  refine ⟨⟨whole.access.low, whole.normal⟩, fun j hj => ?_, whole.inW⟩
  rw [← BitVec.ofNat_add]
  exact (Platform.Linked.Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := stopPC) 268437552#64 window
    (4294967296 + j) 1 (by omega) (by omega)).access
/-- The old contents. `BlockGiven` asks nothing about them for a struct that is only filled. -/
def before : Contents fields := ((Vector.replicate 8 0xffffffffffffffff : Vector (BitVec (8 * 8)) 8), ())
theorem given : BlockGiven Eight machine start before := by
  refine ⟨?_, ?_, ?_, fun h => absurd h (by decide), fun _ => ?_⟩
  · rw [pointer]; decide
  · rw [pointer]; decide
  · rw [pointer]; decide
  · rw [pointer]; exact writable

theorem apart (s : State) (meet : List (Nat × Nat × Meet)) : ApartAll meet [(⟨true, below s 0, 0⟩ : Area), ⟨true, Eight.base s, 64⟩] := by
  intro i j hi hj lt
  have two : j < 2 := hj
  obtain rfl : i = 0 := by omega
  exact Or.inr (Or.inl fun _ _ => Nat.zero_le _)

/-- The state is a variable here, so that Lean never unfolds a concrete one. -/
theorem satisfiable_of {plan : AccessPlan} {E : Env} {s : State} {x : Contents fields} (enabled : Simd.Enabled s)
    (loaded : Claim.Loaded plan E [code]) (safe : E.Safe) (det : CodeDet E.code) (at0 : At E (site 0) s) (low : E.ret.toNat < 2^55)
    (link : s.regs.gpr[30] = E.ret) (given : BlockGiven Eight E s x) (sp : s.regs.SP_EL0 = 4294971392#64)
    (p : Eight.base s = 4294967296#64) :
    SatisfiableVector code [] [Eight] [] [] [] (fun _ _ _ => True) (fun _ _ _ => 0) 0 := by
  refine ⟨plan, E, s, (x, ()), (), ?_⟩
  intro n data
  have one : ∀ a ∈ data, a = (⟨true, Eight.base s, 64⟩ : Area) := fun a mem => List.mem_singleton.mp mem
  refine ⟨enabled, loaded, safe, det, at0, low, link, (fun _ h => nomatch h), ⟨given, trivial⟩, trivial, trivial, by rw [sp]; decide,
    fun h => absurd rfl h, rfl, ?_, apart s _, apart s _, ?_, ?_, trivial⟩
  · intro a mem
    obtain rfl := one a mem
    show 0 < 64; decide
  · intro a mem
    obtain rfl := one a mem
    show 2^32 ≤ (Eight.base s).toNat
    rw [p]; decide
  · show 64 + 0 < 2^32
    decide
theorem satisfiable : SatisfiableVector code [] [Eight] [] [] [] (fun _ _ _ => True) (fun _ _ _ => 0) 0 :=
  satisfiable_of enabled loaded safe (Platform.Linked.det checked) entered (by show stopPC.toNat < 2^55; decide) rfl given stackPointer pointer

theorem runs_of {plan : AccessPlan} {E : Env} {s : State} {x : Contents fields} (enabled : Simd.Enabled s)
    (loaded : Claim.Loaded plan E [code]) (safe : E.Safe) (det : CodeDet E.code) (at0 : At E (site 0) s) (low : E.ret.toNat < 2^55)
    (link : s.regs.gpr[30] = E.ret) (given : BlockGiven Eight E s x) :
    ∃ t g V, Simd.Run E 4 s t ∧ t.regs._PC = E.ret ∧ atState s g s.regs.SP_EL0 none V t ∧ Holds V (Eight.base s) fields zeros := by
  obtain ⟨n, t, count, log, stop, _, _, g, V, last, _, _, _, _, ⟨held, _⟩, _⟩ := result plan E s loaded safe det at0 (fun _ h => nomatch h)
    (x, ()) ⟨given, trivial⟩ () trivial trivial (fun h => absurd rfl h) (apart s _) enabled low link
  obtain rfl : n = 4 := count 4 rfl
  exact ⟨t, g, V, log.run, stop, last, held.1⟩
/-- NO CONDITION IS LEFT: from this state the function returns after four instructions, and the 64 bytes from 2^32 on, all 0xff before, are 0. -/
theorem runs : ∃ t g V, Simd.Run machine 4 start t ∧ t.regs._PC = stopPC ∧ atState start g start.regs.SP_EL0 none V t ∧
    Holds V 4294967296#64 fields zeros :=
  runs_of enabled loaded safe (Platform.Linked.det checked) entered (by show stopPC.toNat < 2^55; decide) rfl given

/-- ALL CONDITIONS CAN HOLD TOGETHER: this start state meets them. The type is that of `result` with `False` in the place of what it says about the end, and then `¬`. -/
theorem can_hold : ¬ ∀ (plan : AccessPlan) (E : Env) (s : State), Claim.Called code [] plan E s <|
    (∀ w ∈ ([] : List RegBits), w.ok s.regs.gpr) → ∀ xs : Ins [Eight], All E s [Eight] xs → ∀ ys : Rows [], Supply E s [] ys → True →
    (0 ≠ 0 → StackGiven 0 E s) → ApartAll [] (⟨true, below s 0, 0⟩ :: (areas s [Eight] xs ++ arrayAreas s [] ys)) →
    Simd.Enabled s → E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret → False :=
  fun bad => bad onePlan machine start loaded safe (Platform.Linked.det checked) entered (fun _ h => nomatch h) (before, ()) ⟨given, trivial⟩
    () trivial trivial (fun h => absurd rfl h) (apart start _) enabled (by show stopPC.toNat < 2^55; decide) rfl
end OpenDoor.clear8.Example

end

#print axioms OpenDoor.clear8.Example.satisfiable
#print axioms OpenDoor.clear8.Example.runs
#print axioms OpenDoor.clear8.Example.can_hold
