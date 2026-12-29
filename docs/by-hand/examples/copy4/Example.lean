module
public import OpenDoor.copy4.Proof
public import CertiFFI.Card.Entry.CallSafety.PlatformStack
public import CertiFFI.Card.Entry.CallSafety.PlatformOutput

/-! One call that meets every condition of `result` at once: `to` = 2^32, `from` = 2^32 + 32 with the numbers 10, 0x7e, 3 and 4,
SP = 2^32 + 4096, and vector instructions may run. Only the 32 bytes at `to` may be written. -/
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
@[expose] public noncomputable section
namespace OpenDoor.copy4.Example
open CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Memory.WriteGen

def wordByte (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8
def stored : BitVec (32 * 8) := 0x00000000000000040000000000000003000000000000007e000000000000000a#(32 * 8)
def page (i : Nat) : BitVec 8 :=
  if 268437680 ≤ i ∧ i < 268437692 then wordByte [0xad400420, 0xad000400, 0xd65f03c0] (i - 268437680) else
  if 4294967328 ≤ i ∧ i < 4294967360 then stored.extractLsb' (8 * (i - 4294967328)) 8 else 0
def sites : List Nat := (List.range 3).map (fun i => 268437680 + 4 * i)
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 4294967296 [1048576]
abbrev stopPC : BitVec 64 := 0x3000#64
abbrev args : SynCore.Input :=
  ⟨page, (((Vector.replicate 31 (0 : BitVec 64)).setIfInBounds 0 0x100000000).setIfInBounds 1 0x100000020).setIfInBounds 30 stopPC, 0x100001000, false, 2#2⟩
abbrev start : State := @Platform.Linked.state args mapping 268437680#64
abbrev machine : Env := Platform.Linked.outputEnv page sites stopPC 4294967296 32
theorem checked : Platform.Linked.valid mapping page sites stopPC = true := by decide +kernel
theorem window : mapping.outputOK 4294967296 32 = true := by decide +kernel
theorem readWindow : mapping.rangeOK 4294967328 32 = true := by decide +kernel
theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ 4294967296 ∨ 4294967296 + 32 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
def onePlan : AccessPlan := Layout.plan (fun _ => code.pc) (fun _ => width) [listing]
theorem loaded : Layout.Placed onePlan machine code.pc listing width :=
  Layout.placed (base := fun _ => code.pc) (width := fun _ => width) (ts := [listing]) (t := listing) (by decide +kernel) (List.Mem.head _)
    (Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc code.pc listing) (words := listing.words) (count := listing.count)
      (ret := stopPC) (by decide +kernel)) rows
theorem entered : At machine (site 0) start := by
  have entry : site 0 = BitVec.ofNat 64 268437680 := by decide +kernel
  rw [entry]
  exact Platform.Linked.initialAt (d := args) (m := mapping) (i := 268437680) rfl checked (by decide +kernel)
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
theorem pointer0 : To.base start = BitVec.ofNat 64 4294967296 := rfl
theorem pointer1 : From.base start = BitVec.ofNat 64 4294967328 := rfl
theorem stackPointer : start.regs.SP_EL0 = 4294971392#64 := rfl

theorem readWhole : ReadOK start (Claim.memory start) (BitVec.ofNat 64 4294967328) 32 stored :=
  Platform.Linked.readElement (d := args) mapping 268437680#64 4294967328 32 stored rfl readWindow (by decide +kernel)
theorem readable : Access.ReadGrant start (BitVec.ofNat 64 4294967328) 32 :=
  ⟨⟨readWhole.low, readWhole.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, readWhole.bytes j hj⟩⟩
theorem writable : Access.WriteGrant machine start (BitVec.ofNat 64 4294967296) 32 := by
  have whole := Platform.Linked.Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := stopPC) 268437680#64 window
      4294967296 32 (by decide) (by decide)
  refine ⟨⟨whole.access.low, whole.normal⟩, fun j hj => ?_, whole.inW⟩
  rw [← BitVec.ofNat_add]
  exact (Platform.Linked.Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := stopPC) 268437680#64 window
    (4294967296 + j) 1 (by omega) (by omega)).access
def fields : Contents four := (#v[10#64], #v[0x7e#64], #v[3#64], #v[4#64], ())
theorem given0 : BlockGiven To machine start fields := by
  refine ⟨?_, ?_, ?_, fun h => ?_, fun _ => ?_⟩
  · rw [pointer0]; decide
  · rw [pointer0]; decide
  · rw [pointer0]; decide
  · exact absurd h (by decide)
  · rw [pointer0]; exact writable
theorem given1 : BlockGiven From machine start fields := by
  have held : Holds (Claim.memory start) (From.base start) four fields := by
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, trivial⟩ <;> obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    · have h := Versions.wordView.lane readWhole.bytes 0 8 (by decide)
      rw [pointer1]
      exact h
    · have h := Versions.wordView.lane readWhole.bytes 8 8 (by decide)
      rw [pointer1]
      exact h
    · have h := Versions.wordView.lane readWhole.bytes 16 8 (by decide)
      rw [pointer1]
      exact h
    · have h := Versions.wordView.lane readWhole.bytes 24 8 (by decide)
      rw [pointer1]
      exact h
  refine ⟨?_, ?_, ?_, fun _ => ⟨?_, held, valid_free _ (by decide) _⟩, fun h => absurd rfl h⟩
  · rw [pointer1]; decide
  · rw [pointer1]; decide
  · rw [pointer1]; decide
  · rw [pointer1]; exact readable

/-- The state is a variable here, so that Lean never unfolds a concrete one. -/
theorem satisfiable_of {plan : AccessPlan} {E : Env} {s : State} {x y : Contents four} (enabled : Simd.Enabled s)
    (loaded : Claim.Loaded plan E [code]) (safe : E.Safe) (det : CodeDet E.code) (at0 : At E (site 0) s) (low : E.ret.toNat < 2^55)
    (link : s.regs.gpr[30] = E.ret) (to : BlockGiven To E s x) (from' : BlockGiven From E s y) (sp : s.regs.SP_EL0 = 4294971392#64)
    (p0 : To.base s = 4294967296#64) (p1 : From.base s = 4294967328#64) :
    SatisfiableVector code [] [To, From] [] [] [(1, 2, .any)] (fun _ _ _ => True) (fun _ _ _ => 0) 0 := by
  have sep : Versions.Apart (To.base s) 32 (From.base s) 32 := by
    rw [p0, p1]
    intro i hi
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have three (meet : List (Nat × Nat × Meet)) (w : Bool) :
      ApartAll meet [(⟨true, below s 0, 0⟩ : Area), ⟨true, To.base s, 32⟩, ⟨w, From.base s, 32⟩] := by
    intro i j hi hj lt
    have three : j < 3 := hj
    rcases (by omega : i = 0 ∨ (i = 1 ∧ j = 2)) with rfl | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl fun _ _ => Nat.zero_le _)
    · exact Or.inr (Or.inl sep)
  refine ⟨plan, E, s, (x, y, ()), (), ?_⟩
  intro n data
  have one : ∀ a ∈ data, a = (⟨true, To.base s, 32⟩ : Area) ∨ a = (⟨false, From.base s, 32⟩ : Area) := by
    intro a mem
    rcases List.mem_cons.mp mem with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_singleton.mp h)
  refine ⟨enabled, loaded, safe, det, at0, low, link, (fun _ h => nomatch h), ⟨to, from', trivial⟩, trivial, trivial, by rw [sp]; decide,
    fun h => absurd rfl h, rfl, ?_, three _ false, three _ true, ?_, ?_, trivial⟩
  · intro a mem
    rcases one a mem with rfl | rfl <;> (show 0 < 32; decide)
  · intro a mem
    rcases one a mem with rfl | rfl
    · show 2^32 ≤ (To.base s).toNat
      rw [p0]; decide
    · show 2^32 ≤ (From.base s).toNat
      rw [p1]; decide
  · show 32 + (32 + 0) < 2^32
    decide
theorem satisfiable : SatisfiableVector code [] [To, From] [] [] [(1, 2, .any)] (fun _ _ _ => True) (fun _ _ _ => 0) 0 :=
  satisfiable_of enabled loaded safe (Platform.Linked.det checked) entered (by show stopPC.toNat < 2^55; decide) rfl given0 given1 stackPointer pointer0 pointer1

/-- `to` and `from` may overlap in any way, so nothing about their places is asked. -/
theorem apart (s : State) : ApartAll [(1, 2, .any)] [(⟨true, below s 0, 0⟩ : Area), ⟨true, To.base s, 32⟩, ⟨false, From.base s, 32⟩] := by
  intro i j hi hj lt
  have three : j < 3 := hj
  rcases (by omega : i = 0 ∨ (i = 1 ∧ j = 2)) with rfl | ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl fun _ _ => Nat.zero_le _)
  · exact Or.inr (Or.inr (Or.inr (List.mem_singleton.mpr rfl)))
theorem runs_of {plan : AccessPlan} {E : Env} {s : State} {x y : Contents four} (enabled : Simd.Enabled s)
    (loaded : Claim.Loaded plan E [code]) (safe : E.Safe) (det : CodeDet E.code) (at0 : At E (site 0) s) (low : E.ret.toNat < 2^55)
    (link : s.regs.gpr[30] = E.ret) (to : BlockGiven To E s x) (from' : BlockGiven From E s y) :
    ∃ t g V, Simd.Run E 3 s t ∧ t.regs._PC = E.ret ∧ atState s g s.regs.SP_EL0 none V t ∧ Holds V (To.base s) four y := by
  obtain ⟨n, t, count, log, stop, _, _, g, V, last, _, _, _, _, ⟨held, _⟩, _⟩ := result plan E s loaded safe det at0 (fun _ h => nomatch h)
    (x, y, ()) ⟨to, from', trivial⟩ () trivial trivial (fun h => absurd rfl h) (apart s) enabled low link
  obtain rfl : n = 3 := count 3 rfl
  exact ⟨t, g, V, log.run, stop, last, held.1⟩
/-- NO CONDITION IS LEFT: from this state the function returns after three instructions, and at 2^32 stand 10, 0x7e, 3 and 4. -/
theorem runs : ∃ t g V, Simd.Run machine 3 start t ∧ t.regs._PC = stopPC ∧ atState start g start.regs.SP_EL0 none V t ∧
    Holds V 4294967296#64 four (#v[10#64], #v[0x7e#64], #v[3#64], #v[4#64], ()) :=
  runs_of enabled loaded safe (Platform.Linked.det checked) entered (by show stopPC.toNat < 2^55; decide) rfl given0 given1

/-- ALL CONDITIONS CAN HOLD TOGETHER: this start state meets them. The type is that of `result` with `False` in the place of what it says about the end, and then `¬`. -/
theorem can_hold : ¬ ∀ (plan : AccessPlan) (E : Env) (s : State), Claim.Called code [] plan E s <|
    (∀ w ∈ ([] : List RegBits), w.ok s.regs.gpr) → ∀ xs : Ins [To, From], All E s [To, From] xs → ∀ ys : Rows [], Supply E s [] ys → True →
    (0 ≠ 0 → StackGiven 0 E s) → ApartAll [(1, 2, .any)] (⟨true, below s 0, 0⟩ :: (areas s [To, From] xs ++ arrayAreas s [] ys)) →
    Simd.Enabled s → E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret → False :=
  fun bad => bad onePlan machine start loaded safe (Platform.Linked.det checked) entered (fun _ h => nomatch h) (fields, fields, ()) ⟨given0, given1, trivial⟩
    () trivial trivial (fun h => absurd rfl h) (apart start) enabled (by show stopPC.toNat < 2^55; decide) rfl
end OpenDoor.copy4.Example

end

#print axioms OpenDoor.copy4.Example.satisfiable
#print axioms OpenDoor.copy4.Example.runs
#print axioms OpenDoor.copy4.Example.can_hold
