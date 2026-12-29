module
public import OpenDoor.copy4_ok.Proof
public import CertiFFI.Card.Entry.CallSafety.PlatformStack
public import CertiFFI.Card.Entry.CallSafety.PlatformOutput

/-! One call that meets every condition of `result` at once: `to` = 2^32, `from` = 2^32 + 64 with the numbers 10, 0x7e, 3 and 4, SP = 2^32 + 48,
and vector instructions may run. Only 48 bytes may be written: the 32 at `to` and the 16 of stack right behind them. Both functions are in memory. -/
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
@[expose] public noncomputable section
namespace OpenDoor.copy4_ok.Example
open CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Memory.WriteGen

def wordByte (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8
def stored : BitVec (32 * 8) := 0x00000000000000040000000000000003000000000000007e000000000000000a#(32 * 8)
/-- Memory: `copy4` at 268437680, this function at 268437728, the struct at 2^32 + 64, 0 elsewhere. -/
def page (i : Nat) : BitVec 8 :=
  if 268437680 ≤ i ∧ i < 268437692 then wordByte [0xad400420, 0xad000400, 0xd65f03c0] (i - 268437680) else
  if 268437728 ≤ i ∧ i < 268437752 then wordByte [0xa9bf7bfd, 0x910003fd, 0x97fffff2, 0x52800000, 0xa8c17bfd, 0xd65f03c0] (i - 268437728) else
  if 4294967360 ≤ i ∧ i < 4294967392 then stored.extractLsb' (8 * (i - 4294967360)) 8 else 0
/-- The addresses of the instructions of BOTH functions. -/
def sites : List Nat := (List.range 3).map (fun i => 268437680 + 4 * i) ++ (List.range 6).map (fun i => 268437728 + 4 * i)
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 4294967296 [1048576]
abbrev stopPC : BitVec 64 := 0x3000#64
abbrev args : SynCore.Input :=
  ⟨page, ((((Vector.replicate 31 (0 : BitVec 64)).setIfInBounds 0 0x100000000).setIfInBounds 1 0x100000040).setIfInBounds 29 111).setIfInBounds 30 stopPC,
    0x100000030, false, 2#2⟩
abbrev start : State := @Platform.Linked.state args mapping 268437728#64
abbrev machine : Env := Platform.Linked.outputEnv page sites stopPC 4294967296 48
theorem checked : Platform.Linked.valid mapping page sites stopPC = true := by decide +kernel
theorem window : mapping.outputOK 4294967296 48 = true := by decide +kernel
theorem readWindow : mapping.rangeOK 4294967360 32 = true := by decide +kernel
theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ 4294967296 ∨ 4294967296 + 48 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok

/-! TWO FUNCTIONS IN MEMORY. The access plan finds the address of a function from its text. The two texts differ in their number of instructions. -/
abbrev place (t : Listing.Text) : BitVec 64 := if t.count = 6 then code.pc else OpenDoor.copy4.code.pc
abbrev widths (t : Listing.Text) : Nat → Nat := if t.count = 6 then code.width else OpenDoor.copy4.code.width
def bothPlan : AccessPlan := Layout.plan place widths [code.text, OpenDoor.copy4.code.text]
theorem fits : Layout.fits place [code.text, OpenDoor.copy4.code.text] = true := by decide +kernel
theorem mine_there : Layout.Placed bothPlan machine code.pc code.text code.width :=
  Layout.placed (base := place) (width := widths) (ts := [code.text, OpenDoor.copy4.code.text]) (t := code.text) fits (List.Mem.head _)
    (Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc code.pc code.text) (words := code.text.words) (count := code.text.count)
      (ret := stopPC) (by decide +kernel)) (by decide +kernel)
theorem callee_there : Layout.Placed bothPlan machine OpenDoor.copy4.code.pc OpenDoor.copy4.code.text OpenDoor.copy4.code.width :=
  Layout.placed (base := place) (width := widths) (ts := [code.text, OpenDoor.copy4.code.text]) (t := OpenDoor.copy4.code.text) fits (List.Mem.tail _ (List.Mem.head _))
    (Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc OpenDoor.copy4.code.pc OpenDoor.copy4.code.text) (words := OpenDoor.copy4.code.text.words) (count := OpenDoor.copy4.code.text.count)
      (ret := stopPC) (by decide +kernel)) (by decide +kernel)
theorem loaded : Claim.Loaded bothPlan machine [code, OpenDoor.copy4.code] := ⟨mine_there, callee_there⟩
theorem entered : At machine (Layout.pc code.pc listing 0) start := by
  have entry : Layout.pc code.pc listing 0 = BitVec.ofNat 64 268437728 := by decide +kernel
  rw [entry]
  exact Platform.Linked.initialAt (d := args) (m := mapping) (i := 268437728) rfl checked (by decide +kernel)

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
theorem pointer1 : From.base start = BitVec.ofNat 64 4294967360 := rfl
theorem stackPointer : start.regs.SP_EL0 = 4294967344#64 := rfl

/-- The stack: of the 48 bytes that may be written, the last 16. -/
theorem room : StackGiven 16 machine start := by
  have all : ByteBudget machine start (start.regs.SP_EL0 - BitVec.ofNat 64 48) 48 :=
    Platform.Linked.byteBudget (d := args) 268437728#64 window 4294967296 48 (by decide) (by decide) (by decide +kernel) rfl
  have last := all.slice 2 16 (by decide)
  rw [stackPointer] at last
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [below, stackPointer]
    exact last
  · rw [stackPointer]; decide
  · rw [stackPointer]; decide
  · rw [stackPointer]; decide

theorem readWhole : ReadOK start (Claim.memory start) (BitVec.ofNat 64 4294967360) 32 stored :=
  Platform.Linked.readElement (d := args) mapping 268437728#64 4294967360 32 stored rfl readWindow (by decide +kernel)
theorem readable : Access.ReadGrant start (BitVec.ofNat 64 4294967360) 32 :=
  ⟨⟨readWhole.low, readWhole.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, readWhole.bytes j hj⟩⟩
theorem writable : Access.WriteGrant machine start (BitVec.ofNat 64 4294967296) 32 := by
  have whole := Platform.Linked.Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := stopPC) 268437728#64 window
      4294967296 32 (by decide) (by decide)
  refine ⟨⟨whole.access.low, whole.normal⟩, fun j hj => ?_, whole.inW⟩
  rw [← BitVec.ofNat_add]
  exact (Platform.Linked.Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := stopPC) 268437728#64 window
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

/-- The state is a variable here, so that Lean never unfolds a concrete one. The stack lies apart from `to` and `from`; of these two nothing is asked. -/
theorem apart_of {s : State} (sp : s.regs.SP_EL0 = 4294967344#64) (p0 : To.base s = 4294967296#64) (p1 : From.base s = 4294967360#64) :
    ApartAll [(1, 2, .any)] (mine s) := by
  have one : Versions.Apart (below s 16) 16 (To.base s) 32 := by
    rw [below, sp, p0]
    intro i hi
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have two : Versions.Apart (below s 16) 16 (From.base s) 32 := by
    rw [below, sp, p1]
    intro i hi
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  intro i j hi hj lt
  have three : j < 3 := hj
  rcases (by omega : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl one)
  · exact Or.inr (Or.inl two)
  · exact Or.inr (Or.inr (Or.inr (List.mem_singleton.mpr rfl)))
theorem apart : ApartAll [(1, 2, .any)] (mine start) := apart_of stackPointer pointer0 pointer1

theorem runs_of {plan : AccessPlan} {E : Env} {s : State} {x y : Contents four} (enabled : Simd.Enabled s)
    (loaded : Claim.Loaded plan E [code, OpenDoor.copy4.code]) (safe : E.Safe) (det : CodeDet E.code) (at0 : At E (Layout.pc code.pc listing 0) s)
    (low : E.ret.toNat < 2^55) (link : s.regs.gpr[30] = E.ret) (to : BlockGiven To E s x) (from' : BlockGiven From E s y)
    (room : StackGiven 16 E s) (apart : ApartAll [(1, 2, .any)] (mine s)) :
    ∃ t g V, Simd.Run E 9 s t ∧ t.regs._PC = E.ret ∧ atState s g s.regs.SP_EL0 none V t ∧ Claim.reg 32 g 0 = 0#32 ∧ g[29] = s.regs.gpr[29] ∧
      Holds V (To.base s) four y := by
  obtain ⟨n, t, count, log, stop, _, _, g, V, last, kept, zero, _, _, ⟨held, _⟩, _⟩ := result plan E s loaded safe det at0 (fun _ h => nomatch h)
    (x, y, ()) ⟨to, from', trivial⟩ () trivial trivial (fun _ => room) apart enabled low link
  obtain rfl : n = 9 := count 9 rfl
  exact ⟨t, g, V, log.run, stop, last, zero, kept 29 (by decide) (by decide), held.1⟩
/-- NO CONDITION IS LEFT: from this state the function returns 0 after nine instructions, x29 is 111 as before, and at 2^32 stand 10, 0x7e, 3 and 4. -/
theorem runs : ∃ t g V, Simd.Run machine 9 start t ∧ t.regs._PC = stopPC ∧ atState start g 4294967344#64 none V t ∧ Claim.reg 32 g 0 = 0#32 ∧
    g[29] = 111#64 ∧ Holds V 4294967296#64 four (#v[10#64], #v[0x7e#64], #v[3#64], #v[4#64], ()) :=
  runs_of enabled loaded safe (Platform.Linked.det checked) entered (by show stopPC.toNat < 2^55; decide) rfl given0 given1 room apart

/-- ALL CONDITIONS CAN HOLD TOGETHER: this start state meets them. The type is that of `result` with `False` in the place of what it says about the end, and then `¬`. -/
theorem can_hold : ¬ ∀ (plan : AccessPlan) (E : Env) (s : State), Claim.Called code [OpenDoor.copy4.code] plan E s <|
    (∀ w ∈ ([] : List RegBits), w.ok s.regs.gpr) → ∀ xs : Ins [To, From], All E s [To, From] xs → ∀ ys : Rows [], Supply E s [] ys → True →
    (16 ≠ 0 → StackGiven 16 E s) → ApartAll [(1, 2, .any)] (⟨true, below s 16, 16⟩ :: (areas s [To, From] xs ++ arrayAreas s [] ys)) →
    Simd.Enabled s → E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret → False :=
  fun bad => bad bothPlan machine start loaded safe (Platform.Linked.det checked) entered (fun _ h => nomatch h) (fields, fields, ()) ⟨given0, given1, trivial⟩
    () trivial trivial (fun _ => room) apart enabled (by show stopPC.toNat < 2^55; decide) rfl
end OpenDoor.copy4_ok.Example

end

#print axioms OpenDoor.copy4_ok.Example.runs
#print axioms OpenDoor.copy4_ok.Example.can_hold
