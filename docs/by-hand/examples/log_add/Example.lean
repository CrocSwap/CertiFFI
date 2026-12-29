module
public import OpenDoor.log_add.Proof
public import CertiFFI.Card.Entry.CallSafety.WorksWrite
public import CertiFFI.Card.Entry.CallSafety.KnownCall
public import CertiFFI.Card.Entry.CallSafety.PlatformStack
public import CertiFFI.Card.Entry.CallSafety.PlatformOutput

/-! Written by tools/open_door/memory.py --example: one call that meets every condition of the claim, and the whole record of the library.
Without such a call a claim can be true and empty. -/
@[expose] public noncomputable section
namespace OpenDoor.log_add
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
def stored : BitVec (56 * 8) := 0x1700000000000000100000000000000009eeeeeeee00000003000000000000000300000001000000200000000000000001#(56 * 8)
def page (i : Nat) : BitVec 8 :=
  if 4259920 ≤ i ∧ i < 4259960 then wordByte [0xb9401803, 0x34000103, 0xf9400400, 0x8b234c03, 0xf9400002, 0x8b010042, 0xf8008402, 0xeb03001f, 0x54ffff81, 0xd65f03c0] (i - 4259920) else
  if 4294967296 ≤ i ∧ i < 4294967352 then stored.extractLsb' (8 * (i - 4294967296)) 8 else 0
def sites : List Nat := [4259920, 4259924, 4259928, 4259932, 4259936, 4259940, 4259944, 4259948, 4259952, 4259956]
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 4294967296 [1048576]
abbrev stopPC : BitVec 64 := 0x3000#64
abbrev args : SynCore.Input := ⟨page, (((Vector.replicate 31 (0 : BitVec 64)).setIfInBounds 0 0x100000000).setIfInBounds 1 0x5).setIfInBounds 30 stopPC, 0x2000, false, 2#2⟩
abbrev start : State := @Platform.Linked.state args mapping 4259920#64
abbrev machine : Env := Platform.Linked.outputEnv page sites stopPC 4294967296 56
theorem mapped : (Platform.Linked.valid mapping page sites stopPC && mapping.outputOK 4294967296 56) = true := by decide +kernel
theorem checked : Platform.Linked.valid mapping page sites stopPC = true := (Bool.and_eq_true_iff.mp mapped).1
theorem window : mapping.outputOK 4294967296 56 = true := (Bool.and_eq_true_iff.mp mapped).2
theorem inside {a n : Nat} (low : 4294967296 ≤ a) (high : a + n ≤ 4294967296 + 56) : mapping.rangeOK a n = true :=
  range_part (range_of_output window) low high
theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ 4294967296 ∨ 4294967296 + 56 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
theorem placed : Claim.Loaded accessPlan machine [code] :=
  OpenDoor.log_add.loaded (Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc code.pc code.text) (words := listing.words)
    (count := listing.count) (ret := stopPC) (by decide +kernel))
theorem entered : At machine (Layout.pc code.pc code.text 0) start := by
  have entry : Layout.pc code.pc code.text 0 = BitVec.ofNat 64 4259920 := by decide +kernel
  rw [entry]
  exact Platform.Linked.initialAt (d := args) (m := mapping) (i := 4259920) rfl checked (by decide +kernel)
theorem stopLow : machine.ret.toNat < 2^55 := by
  show stopPC.toNat < 2^55
  decide
theorem registers : start.regs.gpr = (((Vector.replicate 31 (0 : BitVec 64)).setIfInBounds 0 0x100000000).setIfInBounds 1 0x5).setIfInBounds 30 stopPC := rfl
theorem link : start.regs.gpr[30] = machine.ret := by
  rw [show machine.ret = stopPC from rfl]
  simp only [registers]
  exact Vector.getElem_setIfInBounds_self (by decide)
theorem stackPointer : start.regs.SP_EL0 = 8192#64 := rfl
theorem bytes_ {a n : Nat} {x : BitVec (n * 8)} (ok : mapping.rangeOK a n = true) (eq : ∀ j : Fin n, page (a + j.val) = x.extractLsb' (8 * j.val) 8) :
    ReadOK start (memory start) (BitVec.ofNat 64 a) n x := Platform.Linked.readElement (d := args) mapping 4259920#64 a n x rfl ok eq
theorem readable {a n : Nat} {x : BitVec (n * 8)} (h : ReadOK start (memory start) (BitVec.ofNat 64 a) n x) : Access.ReadGrant start (BitVec.ofNat 64 a) n :=
  ⟨⟨h.low, h.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, h.bytes j hj⟩⟩
theorem writable {a n : Nat} {x : BitVec (n * 8)} (h : ReadOK start (memory start) (BitVec.ofNat 64 a) n x) (low : 4294967296 ≤ a) (some_ : 0 < n)
    (high : a + n ≤ 4294967296 + 56) : Access.WriteGrant machine start (BitVec.ofNat 64 a) n := by
  refine ⟨⟨h.low, h.normal⟩, fun j hj => ?_, ?_⟩
  · rw [← BitVec.ofNat_add]
    exact (Platform.Linked.Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := stopPC) 4259920#64 window
      (a + j) 1 (by omega) (by omega)).access
  · exact (Platform.Linked.Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := stopPC) 4259920#64 window
      a n low high).inW
theorem number0 : arg 64 start 0 = 0x100000000#64 := by
  rw [arg_64 start 0 (by decide), registers]
  decide +kernel
theorem number1 : arg 64 start 1 = 0x5#64 := by
  rw [arg_64 start 1 (by decide), registers]
  decide +kernel
theorem l_there : lBlock.base start = BitVec.ofNat 64 4294967296 := number0.trans (by decide)
theorem l_full : Versions.wordView (memory start) (lBlock.base start + BitVec.ofNat 64 0) 8 0x1#64 := by
  rw [l_there, ← BitVec.ofNat_add]
  exact (bytes_ (a := 4294967296) (n := 8) (x := 0x1#64) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem l_buf : Versions.wordView (memory start) (lBlock.base start + BitVec.ofNat 64 8) 8 0x100000020#64 := by
  rw [l_there, ← BitVec.ofNat_add]
  exact (bytes_ (a := 4294967304) (n := 8) (x := 0x100000020#64) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem l_next : Versions.wordView (memory start) (lBlock.base start + BitVec.ofNat 64 16) 8 0x3#64 := by
  rw [l_there, ← BitVec.ofNat_add]
  exact (bytes_ (a := 4294967312) (n := 8) (x := 0x3#64) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem l_cap : Versions.wordView (memory start) (lBlock.base start + BitVec.ofNat 64 24) 4 0x3#32 := by
  rw [l_there, ← BitVec.ofNat_add]
  exact (bytes_ (a := 4294967320) (n := 4) (x := 0x3#32) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem l_whole : ReadOK start (memory start) (BitVec.ofNat 64 4294967296) 32 (0xeeeeeeee00000003000000000000000300000001000000200000000000000001#(32 * 8)) := bytes_ (inside (by decide) (by decide)) (by decide +kernel)
def l_is : Contents lBlock.parts := (#v[0x1#64], #v[0x100000020#64], #v[0x3#64], #v[0x3#32], ())
theorem l_given : BlockGiven lBlock machine start l_is := by
  refine ⟨?_, ?_, ?_, fun _ => ⟨?_, (Holds.field l_full (Holds.field l_buf (Holds.field l_next (Holds.field l_cap trivial)))), valid_free _ (by decide) _⟩, fun h => absurd rfl h⟩
  · rw [l_there]; decide
  · rw [l_there]; decide
  · rw [l_there]; decide
  · rw [l_there]; exact readable l_whole
theorem d_there : dArray.place.address start = BitVec.ofNat 64 4294967328 := (l_given.pointer l_buf).trans (by decide)
def d_is : List (BitVec (8 * 8)) := [0x9#64, 0x10#64, 0x17#64]
theorem d_0 : Versions.wordView (memory start) (dArray.place.address start + BitVec.ofNat 64 (8 * 0)) 8 0x9#64 := by
  rw [d_there, ← BitVec.ofNat_add]
  exact (bytes_ (a := 4294967328) (n := 8) (x := 0x9#64) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem d_1 : Versions.wordView (memory start) (dArray.place.address start + BitVec.ofNat 64 (8 * 1)) 8 0x10#64 := by
  rw [d_there, ← BitVec.ofNat_add]
  exact (bytes_ (a := 4294967336) (n := 8) (x := 0x10#64) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem d_2 : Versions.wordView (memory start) (dArray.place.address start + BitVec.ofNat 64 (8 * 2)) 8 0x17#64 := by
  rw [d_there, ← BitVec.ofNat_add]
  exact (bytes_ (a := 4294967344) (n := 8) (x := 0x17#64) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem d_whole : ReadOK start (memory start) (BitVec.ofNat 64 4294967328) 24 (0x1700000000000000100000000000000009#(24 * 8)) := bytes_ (inside (by decide) (by decide)) (by decide +kernel)
theorem d_given : ArrayGiven dArray machine start d_is := by
  refine ⟨by
    show (if lBlock.base start = 0 then 0 else (number (memory start) (lBlock.base start + BitVec.ofNat 64 24) 4).toNat) = 3
    rw [ite_eq_right l_given.some, number_of_view l_cap]; decide, ?_, ?_, fun _ => ⟨?_, ?_⟩, fun _ => by rw [d_there]; exact writable d_whole (by decide) (by decide) (by decide)⟩
  · rw [d_there]; decide
  · rw [d_there]; decide
  · rw [d_there]; exact readable d_whole
  · intro i hi
    have small : i < 3 := hi
    match i, small with
    | 0, _ => exact d_0
    | 1, _ => exact d_1
    | 2, _ => exact d_2
def structs_ : Ins blocks := (l_is, ())
def arrays_ : Rows arrays := (d_is, ())
/-- The state is a variable here: Lean must not unfold the whole start state. -/
theorem areas_ {s : State} (l_at_ : lBlock.base s = BitVec.ofNat 64 4294967296) (d_at_ : dArray.place.address s = BitVec.ofNat 64 4294967328) :
    areas s blocks structs_ ++ arrayAreas s arrays arrays_ =
      [⟨false, BitVec.ofNat 64 4294967296, 32⟩, ⟨true, BitVec.ofNat 64 4294967328, 24⟩] := by
  show [(⟨false, lBlock.base s, 32⟩ : Area), (⟨true, dArray.place.address s, 24⟩ : Area)] = _
  rw [l_at_, d_at_]
theorem allowed_ {s : State} (n1 : arg 64 s 1 = 0x5#64) : allowed s structs_ arrays_ := trivial
end Example
open Example

theorem satisfiable_of {plan : AccessPlan} {E : Env} {s : State} (loaded : Claim.Loaded plan E [code]) (safe : E.Safe) (det : CodeDet E.code)
    (at0 : At E (Layout.pc code.pc code.text 0) s) (low : E.ret.toNat < 2^55) (link : s.regs.gpr[30] = E.ret) (given : All E s blocks structs_)
    (supply : Supply E s arrays arrays_) (ok : allowed s structs_ arrays_) (sp : s.regs.SP_EL0 = 8192#64)
    (there : areas s blocks structs_ ++ arrayAreas s arrays arrays_ =
      [⟨false, BitVec.ofNat 64 4294967296, 32⟩, ⟨true, BitVec.ofNat 64 4294967328, 24⟩]) :
    Satisfiable code [] blocks arrays [] [] allowed (fun _ _ _ => 0) 0 := by
  refine ⟨plan, E, s, structs_, arrays_, loaded, safe, det, at0, low, link, (fun _ h => nomatch h), given, supply, ok, by rw [sp]; decide,
    fun h => absurd rfl h, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [there]; decide
  · rw [there]; exact apart_sorted (by decide +kernel)
  · rw [there]; exact apart_sorted (by decide +kernel)
  · rw [there]; decide
  · rw [there]; decide
  · exact ⟨fun h => by first | decide | (revert h; decide), trivial⟩
theorem Example.satisfiable : Satisfiable code [] blocks arrays [] [] allowed (fun _ _ _ => 0) 0 :=
  satisfiable_of placed safe (Platform.Linked.det checked) entered stopLow link ⟨l_given, trivial⟩ ⟨d_given, trivial⟩
    (allowed_ number1) stackPointer (areas_ l_there d_there)
/-- ALL CONDITIONS CAN HOLD TOGETHER: the call of this example meets them. The type is that of `result` with `False` in the place of what
it says about the end, and then `¬`. -/
theorem Example.can_hold : ¬ ∀ (plan : AccessPlan) (E : Env) (s : State), Claim.Called code [] plan E s <|
    (∀ w ∈ ([] : List RegBits), w.ok s.regs.gpr) → ∀ xs, All E s blocks xs → ∀ ys, Supply E s arrays ys → allowed s xs ys →
    ((0 : Nat) ≠ 0 → StackGiven 0 E s) → ApartAll [] (⟨true, below s 0, 0⟩ :: (areas s blocks xs ++ arrayAreas s arrays ys)) →
    E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret → False := by
  intro bad
  obtain ⟨plan, E, s, xs, ys, loaded, safe, det, start, low, link, inputs, given, supply, ok, _, stack, _, _, apart, _⟩ := Example.satisfiable
  exact bad plan E s loaded safe det start inputs xs given ys supply ok stack apart low link
/-- The whole record of the library: the claim, the check of its header, and one ordinary call. -/
theorem Example.runs : Certified code [] blocks arrays [] [] false 18 (.void) [] [] [] allowed (fun _ _ _ => 0) 0 none (value model) where
  sound := by decide +kernel
  aligned := by decide +kernel
  bounded := fun _ _ _ _ _ _ _ _ => ⟨Nat.le_refl 0, rfl⟩
  named := fun _ _ h => ⟨(named model h).1, (named model h).2, rfl, rfl⟩
  told := rfl
  shiftsTold := by decide +kernel
  satisfiable := Example.satisfiable
  works := result
end OpenDoor.log_add
end
#print axioms OpenDoor.log_add.result
#print axioms OpenDoor.log_add.Example.runs
#print axioms OpenDoor.log_add.Example.can_hold
