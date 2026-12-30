module
public import OpenDoor.jump_first.Proof
public import CertiFFI.Card.Entry.CallSafety.WorksWrite
public import CertiFFI.Card.Entry.CallSafety.KnownCall
public import CertiFFI.Card.Entry.CallSafety.PlatformStack
public import CertiFFI.Card.Entry.CallSafety.PlatformOutput

/-! Adapted by hand from what tools/open_door/memory.py --example writes for the called function: one call that meets every condition of the claim, and the whole record of the library.
Without such a call a claim can be true and empty. -/
@[expose] public noncomputable section
namespace OpenDoor.jump_first
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open CertiFFI.Card.Entry.CallSafety.Claim (memory reg arg Kept)
open CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Memory.WriteGen
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace Example
def wordByte (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8
/-- All data as one number: the kernel finds a byte with one shift. -/
def stored : BitVec (24 * 8) := 0x1700000000000000100000000000000009#(24 * 8)
def page (i : Nat) : BitVec 8 :=
  if 2147483660 ≤ i ∧ i < 2147483664 then wordByte [0x17fffffd] (i - 2147483660) else
  if 2147483648 ≤ i ∧ i < 2147483660 then wordByte [0xb4000041, 0xf900001f, 0xd65f03c0] (i - 2147483648) else
  if 4294967296 ≤ i ∧ i < 4294967320 then stored.extractLsb' (8 * (i - 4294967296)) 8 else 0
def sites : List Nat := [2147483648, 2147483652, 2147483656, 2147483660]
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 4294967296 [1048576]
abbrev stopPC : BitVec 64 := 0x3000#64
abbrev args : SynCore.Input := ⟨page, (((Vector.replicate 31 (0 : BitVec 64)).setIfInBounds 0 0x100000000).setIfInBounds 1 0x3).setIfInBounds 30 stopPC, 0x2000, false, 2#2⟩
abbrev start : State := @Platform.Linked.state args mapping 2147483660#64
abbrev machine : Env := Platform.Linked.outputEnv page sites stopPC 4294967296 24
theorem mapped : (Platform.Linked.valid mapping page sites stopPC && mapping.outputOK 4294967296 24) = true := by decide +kernel
theorem checked : Platform.Linked.valid mapping page sites stopPC = true := (Bool.and_eq_true_iff.mp mapped).1
theorem window : mapping.outputOK 4294967296 24 = true := (Bool.and_eq_true_iff.mp mapped).2
theorem inside {a n : Nat} (low : 4294967296 ≤ a) (high : a + n ≤ 4294967296 + 24) : mapping.rangeOK a n = true :=
  range_part (range_of_output window) low high
theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ 4294967296 ∨ 4294967296 + 24 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
abbrev place (t : Listing.Text) : BitVec 64 := if t.count = 1 then code.pc else OpenDoor.clear_first.code.pc
abbrev widths (t : Listing.Text) : Nat → Nat := if t.count = 1 then code.width else OpenDoor.clear_first.code.width
def bothPlan : AccessPlan := Layout.plan place widths [code.text, OpenDoor.clear_first.code.text]
theorem fits : Layout.fits place [code.text, OpenDoor.clear_first.code.text] = true := by decide +kernel
theorem there0 : Layout.Placed bothPlan machine code.pc code.text code.width :=
  Layout.placed (base := place) (width := widths) (ts := [code.text, OpenDoor.clear_first.code.text]) (t := code.text) fits (List.Mem.head _)
    (Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc code.pc code.text) (words := code.text.words) (count := code.text.count)
      (ret := stopPC) (by decide +kernel)) (by decide +kernel)
theorem there1 : Layout.Placed bothPlan machine OpenDoor.clear_first.code.pc OpenDoor.clear_first.code.text OpenDoor.clear_first.code.width :=
  Layout.placed (base := place) (width := widths) (ts := [code.text, OpenDoor.clear_first.code.text]) (t := OpenDoor.clear_first.code.text) fits (List.Mem.tail _ (List.Mem.head _))
    (Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc OpenDoor.clear_first.code.pc OpenDoor.clear_first.code.text) (words := OpenDoor.clear_first.code.text.words) (count := OpenDoor.clear_first.code.text.count)
      (ret := stopPC) (by decide +kernel)) (by decide +kernel)
theorem placed : Claim.Loaded bothPlan machine [code, OpenDoor.clear_first.code] := ⟨there0, there1⟩
theorem entered : At machine (Layout.pc code.pc code.text 0) start := by
  have entry : Layout.pc code.pc code.text 0 = BitVec.ofNat 64 2147483660 := by decide +kernel
  rw [entry]
  exact Platform.Linked.initialAt (d := args) (m := mapping) (i := 2147483660) rfl checked (by decide +kernel)
theorem stopLow : machine.ret.toNat < 2^55 := by
  show stopPC.toNat < 2^55
  decide
theorem registers : start.regs.gpr = (((Vector.replicate 31 (0 : BitVec 64)).setIfInBounds 0 0x100000000).setIfInBounds 1 0x3).setIfInBounds 30 stopPC := rfl
theorem link : start.regs.gpr[30] = machine.ret := by
  rw [show machine.ret = stopPC from rfl]
  simp only [registers]
  exact Vector.getElem_setIfInBounds_self (by decide)
theorem stackPointer : start.regs.SP_EL0 = 8192#64 := rfl
theorem bytes_ {a n : Nat} {x : BitVec (n * 8)} (ok : mapping.rangeOK a n = true) (eq : ∀ j : Fin n, page (a + j.val) = x.extractLsb' (8 * j.val) 8) :
    ReadOK start (memory start) (BitVec.ofNat 64 a) n x := Platform.Linked.readElement (d := args) mapping 2147483660#64 a n x rfl ok eq
theorem readable {a n : Nat} {x : BitVec (n * 8)} (h : ReadOK start (memory start) (BitVec.ofNat 64 a) n x) : Access.ReadGrant start (BitVec.ofNat 64 a) n :=
  ⟨⟨h.low, h.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, h.bytes j hj⟩⟩
theorem writable {a n : Nat} {x : BitVec (n * 8)} (h : ReadOK start (memory start) (BitVec.ofNat 64 a) n x) (low : 4294967296 ≤ a) (some_ : 0 < n)
    (high : a + n ≤ 4294967296 + 24) : Access.WriteGrant machine start (BitVec.ofNat 64 a) n := by
  refine ⟨⟨h.low, h.normal⟩, fun j hj => ?_, ?_⟩
  · rw [← BitVec.ofNat_add]
    exact (Platform.Linked.Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := stopPC) 2147483660#64 window
      (a + j) 1 (by omega) (by omega)).access
  · exact (Platform.Linked.Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := stopPC) 2147483660#64 window
      a n low high).inW
theorem number0 : arg 64 start 0 = 0x100000000#64 := by
  rw [arg_64 start 0 (by decide), registers]
  decide +kernel
theorem number1 : arg 64 start 1 = 0x3#64 := by
  rw [arg_64 start 1 (by decide), registers]
  decide +kernel
theorem d_there : dArray.place.address start = BitVec.ofNat 64 4294967296 := number0.trans (by decide)
def d_is : List (BitVec (8 * 8)) := [0x9#64, 0x10#64, 0x17#64]
theorem d_0 : Versions.wordView (memory start) (dArray.place.address start + BitVec.ofNat 64 (8 * 0)) 8 0x9#64 := by
  rw [d_there, ← BitVec.ofNat_add]
  exact (bytes_ (a := 4294967296) (n := 8) (x := 0x9#64) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem d_1 : Versions.wordView (memory start) (dArray.place.address start + BitVec.ofNat 64 (8 * 1)) 8 0x10#64 := by
  rw [d_there, ← BitVec.ofNat_add]
  exact (bytes_ (a := 4294967304) (n := 8) (x := 0x10#64) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem d_2 : Versions.wordView (memory start) (dArray.place.address start + BitVec.ofNat 64 (8 * 2)) 8 0x17#64 := by
  rw [d_there, ← BitVec.ofNat_add]
  exact (bytes_ (a := 4294967312) (n := 8) (x := 0x17#64) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem d_whole : ReadOK start (memory start) (BitVec.ofNat 64 4294967296) 24 (0x1700000000000000100000000000000009#(24 * 8)) := bytes_ (inside (by decide) (by decide)) (by decide +kernel)
theorem d_given : ArrayGiven dArray machine start d_is := by
  refine ⟨(congrArg BitVec.toNat number1).trans (by decide), ?_, ?_, fun _ => ⟨?_, ?_⟩, fun _ => by rw [d_there]; exact writable d_whole (by decide) (by decide) (by decide)⟩
  · rw [d_there]; decide
  · rw [d_there]; decide
  · rw [d_there]; exact readable d_whole
  · intro i hi
    have small : i < 3 := hi
    match i, small with
    | 0, _ => exact d_0
    | 1, _ => exact d_1
    | 2, _ => exact d_2
def structs_ : Ins blocks := (())
def arrays_ : Rows arrays := (d_is, ())
/-- The state is a variable here: Lean must not unfold the whole start state. -/
theorem areas_ {s : State} (d_at_ : dArray.place.address s = BitVec.ofNat 64 4294967296) :
    areas s blocks structs_ ++ arrayAreas s arrays arrays_ =
      [⟨true, BitVec.ofNat 64 4294967296, 24⟩] := by
  show [(⟨true, dArray.place.address s, 24⟩ : Area)] = _
  rw [d_at_]
theorem allowed_ {s : State} (n1 : arg 64 s 1 = 0x3#64) : allowed s structs_ arrays_ := trivial
end Example
open Example

theorem satisfiable_of {plan : AccessPlan} {E : Env} {s : State} (loaded : Claim.Loaded plan E [code, OpenDoor.clear_first.code]) (safe : E.Safe) (det : CodeDet E.code)
    (at0 : At E (Layout.pc code.pc code.text 0) s) (low : E.ret.toNat < 2^55) (link : s.regs.gpr[30] = E.ret) (given : All E s blocks structs_)
    (supply : Supply E s arrays arrays_) (ok : allowed s structs_ arrays_) (sp : s.regs.SP_EL0 = 8192#64)
    (there : areas s blocks structs_ ++ arrayAreas s arrays arrays_ =
      [⟨true, BitVec.ofNat 64 4294967296, 24⟩]) :
    Satisfiable code [OpenDoor.clear_first.code] blocks arrays [] [] allowed (fun _ _ _ => 0) 0 := by
  refine ⟨plan, E, s, structs_, arrays_, loaded, safe, det, at0, low, link, (fun _ h => nomatch h), given, supply, ok, by rw [sp]; decide,
    fun h => absurd rfl h, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [there]; decide
  · rw [there]; exact apart_sorted (by decide +kernel)
  · rw [there]; exact apart_sorted (by decide +kernel)
  · rw [there]; decide
  · rw [there]; decide
  · exact ⟨fun h => by first | decide | (revert h; decide), trivial⟩
theorem Example.satisfiable : Satisfiable code [OpenDoor.clear_first.code] blocks arrays [] [] allowed (fun _ _ _ => 0) 0 :=
  satisfiable_of placed safe (Platform.Linked.det checked) entered stopLow link trivial ⟨d_given, trivial⟩
    (allowed_ number1) stackPointer (areas_ d_there)
/-- ALL CONDITIONS CAN HOLD TOGETHER: the call of this example meets them. The type is that of `result` with `False` in the place of what
it says about the end, and then `¬`. -/
theorem Example.can_hold : ¬ ∀ (plan : AccessPlan) (E : Env) (s : State), Claim.Called code [OpenDoor.clear_first.code] plan E s <|
    (∀ w ∈ ([] : List RegBits), w.ok s.regs.gpr) → ∀ xs, All E s blocks xs → ∀ ys, Supply E s arrays ys → allowed s xs ys →
    ((0 : Nat) ≠ 0 → StackGiven 0 E s) → ApartAll [] (⟨true, below s 0, 0⟩ :: (areas s blocks xs ++ arrayAreas s arrays ys)) →
    E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret → False := by
  intro bad
  obtain ⟨plan, E, s, xs, ys, loaded, safe, det, start, low, link, inputs, given, supply, ok, _, stack, _, _, apart, _⟩ := Example.satisfiable
  exact bad plan E s loaded safe det start inputs xs given ys supply ok stack apart low link
/-- The whole record of the library: the claim, the check of its header, and one ordinary call. -/
theorem Example.runs : Certified code [OpenDoor.clear_first.code] blocks arrays [] [] false 18 (.void) [] [] [] allowed (fun _ _ _ => 0) 0 none (value model) where
  sound := by decide +kernel
  aligned := by decide +kernel
  bounded := fun _ _ _ _ _ _ _ _ => ⟨Nat.le_refl 0, rfl⟩
  named := fun _ _ h => ⟨(named model h).1, (named model h).2, rfl, rfl⟩
  told := rfl
  shiftsTold := by decide +kernel
  satisfiable := Example.satisfiable
  works := result
end OpenDoor.jump_first
end
#print axioms OpenDoor.jump_first.result
#print axioms OpenDoor.jump_first.Example.runs
#print axioms OpenDoor.jump_first.Example.can_hold
