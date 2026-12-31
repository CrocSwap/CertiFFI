module
public import OpenDoor.touch.Proof
public import CertiFFI.Card.Entry.CallSafety.WorksWrite
public import CertiFFI.Card.Entry.CallSafety.KnownCall
public import CertiFFI.Card.Entry.CallSafety.PlatformStack
public import CertiFFI.Card.Entry.CallSafety.PlatformOutput

/-! Written by tools/open_door/memory.py --example: one call that meets every condition of the claim, and the whole record of the library.
Without such a call a claim can be true and empty. -/
@[expose] public noncomputable section
namespace OpenDoor.touch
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
def stored : BitVec (56 * 8) := 0x40000000300000000000000020000000000000001eeeeeeeeeeeeeeee000000000000000300000001000000200000000000000001#(56 * 8)
def page (i : Nat) : BitVec 8 :=
  if 4259856 ≤ i ∧ i < 4259892 then wordByte [0xa9408402, 0x91000421, 0xf9000801, 0xd2800000, 0xb4000082, 0xf9400040, 0x52800061, 0xb9001441, 0xd65f03c0] (i - 4259856) else
  if 4294967296 ≤ i ∧ i < 4294967352 then stored.extractLsb' (8 * (i - 4294967296)) 8 else 0
def sites : List Nat := [4259856, 4259860, 4259864, 4259868, 4259872, 4259876, 4259880, 4259884, 4259888]
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 4294967296 [1048576]
abbrev stopPC : BitVec 64 := 0x3000#64
abbrev args : SynCore.Input := ⟨page, ((Vector.replicate 31 (0 : BitVec 64)).setIfInBounds 0 0x100000000).setIfInBounds 30 stopPC, 0x2000, false, 2#2⟩
abbrev start : State := @Platform.Linked.state args mapping 4259856#64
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
  OpenDoor.touch.loaded (Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc code.pc code.text) (words := listing.words)
    (count := listing.count) (ret := stopPC) (by decide +kernel))
theorem entered : At machine (Layout.pc code.pc code.text 0) start := by
  have entry : Layout.pc code.pc code.text 0 = BitVec.ofNat 64 4259856 := by decide +kernel
  rw [entry]
  exact Platform.Linked.initialAt (d := args) (m := mapping) (i := 4259856) rfl checked (by decide +kernel)
theorem stopLow : machine.ret.toNat < 2^55 := by
  show stopPC.toNat < 2^55
  decide
theorem registers : start.regs.gpr = ((Vector.replicate 31 (0 : BitVec 64)).setIfInBounds 0 0x100000000).setIfInBounds 30 stopPC := rfl
theorem link : start.regs.gpr[30] = machine.ret := by
  rw [show machine.ret = stopPC from rfl]
  simp only [registers]
  exact Vector.getElem_setIfInBounds_self (by decide)
theorem stackPointer : start.regs.SP_EL0 = 8192#64 := rfl
theorem bytes_ {a n : Nat} {x : BitVec (n * 8)} (ok : mapping.rangeOK a n = true) (eq : ∀ j : Fin n, page (a + j.val) = x.extractLsb' (8 * j.val) 8) :
    ReadOK start (memory start) (BitVec.ofNat 64 a) n x := Platform.Linked.readElement (d := args) mapping 4259856#64 a n x rfl ok eq
theorem readable {a n : Nat} {x : BitVec (n * 8)} (h : ReadOK start (memory start) (BitVec.ofNat 64 a) n x) : Access.ReadGrant start (BitVec.ofNat 64 a) n :=
  ⟨⟨h.low, h.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, h.bytes j hj⟩⟩
theorem writable {a n : Nat} {x : BitVec (n * 8)} (h : ReadOK start (memory start) (BitVec.ofNat 64 a) n x) (low : 4294967296 ≤ a) (some_ : 0 < n)
    (high : a + n ≤ 4294967296 + 56) : Access.WriteGrant machine start (BitVec.ofNat 64 a) n := by
  refine ⟨⟨h.low, h.normal⟩, fun j hj => ?_, ?_⟩
  · rw [← BitVec.ofNat_add]
    exact (Platform.Linked.Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := stopPC) 4259856#64 window
      (a + j) 1 (by omega) (by omega)).access
  · exact (Platform.Linked.Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := stopPC) 4259856#64 window
      a n low high).inW
theorem number0 : arg 64 start 0 = 0x100000000#64 := by
  rw [arg_64 start 0 (by decide), registers]
  decide +kernel
theorem q_there : qBlock.base start = BitVec.ofNat 64 4294967296 := number0.trans (by decide)
theorem q_len : Versions.wordView (memory start) (qBlock.base start + BitVec.ofNat 64 0) 8 0x1#64 := by
  rw [q_there, ← BitVec.ofNat_add]
  exact (bytes_ (a := 4294967296) (n := 8) (x := 0x1#64) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem q_slot : Versions.wordView (memory start) (qBlock.base start + BitVec.ofNat 64 8) 8 0x100000020#64 := by
  rw [q_there, ← BitVec.ofNat_add]
  exact (bytes_ (a := 4294967304) (n := 8) (x := 0x100000020#64) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem q_seen : Versions.wordView (memory start) (qBlock.base start + BitVec.ofNat 64 16) 8 0x3#64 := by
  rw [q_there, ← BitVec.ofNat_add]
  exact (bytes_ (a := 4294967312) (n := 8) (x := 0x3#64) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem q_whole : ReadOK start (memory start) (BitVec.ofNat 64 4294967296) 24 (0x300000001000000200000000000000001#(24 * 8)) := bytes_ (inside (by decide) (by decide)) (by decide +kernel)
def q_is : Contents qBlock.parts := (#v[0x1#64], #v[0x100000020#64], #v[0x3#64], ())
theorem q_given : BlockGiven qBlock machine start q_is := by
  refine ⟨?_, ?_, ?_, fun _ => ⟨?_, (Holds.field q_len (Holds.field q_slot (Holds.field q_seen trivial))), valid_free _ (by decide) _⟩, fun _ => by rw [q_there]; exact writable q_whole (by decide) (by decide) (by decide)⟩
  · rw [q_there]; decide
  · rw [q_there]; decide
  · rw [q_there]; decide
  · rw [q_there]; exact readable q_whole
theorem sl_there : slBlock.base start = BitVec.ofNat 64 4294967328 := (q_given.pointer q_slot).trans (by decide)
theorem sl_pos : Versions.wordView (memory start) (slBlock.base start + BitVec.ofNat 64 0) 8 0x1#64 := by
  rw [sl_there, ← BitVec.ofNat_add]
  exact (bytes_ (a := 4294967328) (n := 8) (x := 0x1#64) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem sl_cap : Versions.wordView (memory start) (slBlock.base start + BitVec.ofNat 64 8) 8 0x2#64 := by
  rw [sl_there, ← BitVec.ofNat_add]
  exact (bytes_ (a := 4294967336) (n := 8) (x := 0x2#64) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem sl_kind : Versions.wordView (memory start) (slBlock.base start + BitVec.ofNat 64 16) 4 0x3#32 := by
  rw [sl_there, ← BitVec.ofNat_add]
  exact (bytes_ (a := 4294967344) (n := 4) (x := 0x3#32) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem sl_err : Versions.wordView (memory start) (slBlock.base start + BitVec.ofNat 64 20) 4 0x4#32 := by
  rw [sl_there, ← BitVec.ofNat_add]
  exact (bytes_ (a := 4294967348) (n := 4) (x := 0x4#32) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem sl_whole : ReadOK start (memory start) (BitVec.ofNat 64 4294967328) 24 (0x40000000300000000000000020000000000000001#(24 * 8)) := bytes_ (inside (by decide) (by decide)) (by decide +kernel)
def sl_is : Contents slBlock.parts := (#v[0x1#64], #v[0x2#64], #v[0x3#32], #v[0x4#32], ())
theorem sl_given : BlockGiven slBlock machine start sl_is := by
  refine ⟨?_, ?_, ?_, fun _ => ⟨?_, (Holds.field sl_pos (Holds.field sl_cap (Holds.field sl_kind (Holds.field sl_err trivial)))), valid_free _ (by decide) _⟩, fun _ => by rw [sl_there]; exact writable sl_whole (by decide) (by decide) (by decide)⟩
  · rw [sl_there]; decide
  · rw [sl_there]; decide
  · rw [sl_there]; decide
  · rw [sl_there]; exact readable sl_whole
def structs_ : Ins blocks := (q_is, (some sl_is), ())
def arrays_ : Rows arrays := (())
/-- The state is a variable here: Lean must not unfold the whole start state. -/
theorem areas_ {s : State} (q_at_ : qBlock.base s = BitVec.ofNat 64 4294967296) (sl_at_ : slBlock.base s = BitVec.ofNat 64 4294967328) :
    areas s blocks structs_ ++ arrayAreas s arrays arrays_ =
      [⟨true, BitVec.ofNat 64 4294967296, 24⟩, ⟨true, BitVec.ofNat 64 4294967328, 24⟩] := by
  show [(⟨true, qBlock.base s, 24⟩ : Area), (⟨true, slBlock.base s, 24⟩ : Area)] = _
  rw [q_at_, sl_at_]
theorem allowed_ {s : State}  : allowed s structs_ arrays_ := trivial
end Example
open Example

theorem satisfiable_of {plan : AccessPlan} {E : Env} {s : State} (loaded : Claim.Loaded plan E [code]) (safe : E.Safe) (det : CodeDet E.code)
    (at0 : At E (Layout.pc code.pc code.text 0) s) (low : E.ret.toNat < 2^55) (link : s.regs.gpr[30] = E.ret) (given : All E s blocks structs_)
    (supply : Supply E s arrays arrays_) (ok : allowed s structs_ arrays_) (sp : s.regs.SP_EL0 = 8192#64)
    (there : areas s blocks structs_ ++ arrayAreas s arrays arrays_ =
      [⟨true, BitVec.ofNat 64 4294967296, 24⟩, ⟨true, BitVec.ofNat 64 4294967328, 24⟩]) :
    Satisfiable code [] blocks arrays [] [] allowed (fun _ _ _ => 0) 0 := by
  refine ⟨plan, E, s, structs_, arrays_, loaded, safe, det, at0, low, link, (fun _ h => nomatch h), given, supply, ok, by rw [sp]; decide,
    fun h => absurd rfl h, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [there]; decide
  · rw [there]; exact apart_sorted (by decide +kernel)
  · rw [there]; exact apart_sorted (by decide +kernel)
  · rw [there]; decide
  · rw [there]; decide
  · exact trivial
theorem Example.satisfiable : Satisfiable code [] blocks arrays [] [] allowed (fun _ _ _ => 0) 0 :=
  satisfiable_of placed safe (Platform.Linked.det checked) entered stopLow link ⟨q_given, sl_given, trivial⟩ trivial
    (allowed_ ) stackPointer (areas_ q_there Example.sl_there)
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
theorem Example.runs : Certified code [] blocks arrays [] [] false 18 (.bits 0 0 64) [] [] [] allowed (fun _ _ _ => 0) 0 none (value model) where
  sound := by decide +kernel
  aligned := by decide +kernel
  bounded := fun _ _ _ _ _ _ _ _ => ⟨Nat.le_refl 0, rfl⟩
  named := fun _ _ h => ⟨(named model h).1, (named model h).2, rfl, rfl⟩
  told := rfl
  shiftsTold := by decide +kernel
  satisfiable := Example.satisfiable
  works := result
end OpenDoor.touch
end
#print axioms OpenDoor.touch.result
#print axioms OpenDoor.touch.Example.runs
#print axioms OpenDoor.touch.Example.can_hold
