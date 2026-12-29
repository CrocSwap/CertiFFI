module
public import OpenDoor.reset_count.Proof
public import CertiFFI.Card.Entry.CallSafety.WorksWrite
public import CertiFFI.Card.Entry.CallSafety.KnownCall
public import CertiFFI.Card.Entry.CallSafety.PlatformStack
public import CertiFFI.Card.Entry.CallSafety.PlatformOutput
public import CertiFFI.Card.Entry.CallSafety.PlatformPages

/-! Written by tools/open_door/memory.py --example: one call that meets every condition of the claim, and the whole record of the library.
Without such a call a claim can be true and empty. -/
@[expose] public noncomputable section
namespace OpenDoor.reset_count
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
/-- What the structs and arrays of this call hold. All other bytes are 0. -/
def spots : List (Nat × Nat × Nat) := [(4294967296, 4, 0x1), (4294967300, 4, 0x2), (4294967304, 4, 0x3)]
def page (i : Nat) : BitVec 8 :=
  if 268437632 ≤ i ∧ i < 268437668 then wordByte [0xa9be7bfd, 0x910003fd, 0xf9000bf3, 0xaa0003f3, 0x97fffff8, 0xb9400660, 0xf9400bf3, 0xa8c27bfd, 0xd65f03c0] (i - 268437632) else
  if 268437616 ≤ i ∧ i < 268437628 then wordByte [0xb9400001, 0x2900041f, 0xd65f03c0] (i - 268437616) else
  ((spots.find? fun p => decide (p.1 ≤ i ∧ i < p.1 + p.2.1)).elim 0 fun p => BitVec.ofNat 8 (p.2.2 >>> (8 * (i - p.1))))
def sites : List Nat := [268437632, 268437636, 268437640, 268437644, 268437648, 268437652, 268437656, 268437660, 268437664, 268437616, 268437620, 268437624]
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 4294967296 [1048576]
abbrev stopPC : BitVec 64 := 0x3000#64
abbrev args : SynCore.Input := ⟨page, ((Vector.replicate 31 (0 : BitVec 64)).setIfInBounds 0 0x100000000).setIfInBounds 30 stopPC, 0x100000030, false, 2#2⟩
abbrev start : State := @Platform.Linked.state args mapping 268437632#64
abbrev machine : Env := Platform.Linked.outputEnv page sites stopPC 4294967296 48
theorem mapped : (Platform.Linked.valid mapping page sites stopPC && mapping.outputPagesOK 4294967296 48) = true := by decide +kernel
theorem checked : Platform.Linked.valid mapping page sites stopPC = true := (Bool.and_eq_true_iff.mp mapped).1
theorem window : mapping.outputOK 4294967296 48 = true := Platform.Linked.Mapping.output_of_pages (Bool.and_eq_true_iff.mp mapped).2
theorem inside {a n : Nat} (low : 4294967296 ≤ a) (high : a + n ≤ 4294967296 + 48) : mapping.rangeOK a n = true :=
  range_part (range_of_output window) low high
theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ 4294967296 ∨ 4294967296 + 48 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
abbrev place (t : Listing.Text) : BitVec 64 := if t.count = 9 then code.pc else OpenDoor.zero_count.code.pc
abbrev widths (t : Listing.Text) : Nat → Nat := if t.count = 9 then code.width else OpenDoor.zero_count.code.width
def allPlan : AccessPlan := Layout.plan place widths [code.text, OpenDoor.zero_count.code.text]
theorem fits : Layout.fits place [code.text, OpenDoor.zero_count.code.text] = true := by decide +kernel
theorem there0 : Layout.Placed allPlan machine code.pc code.text code.width :=
  Layout.placed (base := place) (width := widths) (ts := [code.text, OpenDoor.zero_count.code.text]) (t := code.text) fits (List.Mem.head _)
    (Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc code.pc code.text) (words := code.text.words) (count := code.text.count)
      (ret := stopPC) (by decide +kernel)) (by decide +kernel)
theorem there1 : Layout.Placed allPlan machine OpenDoor.zero_count.code.pc OpenDoor.zero_count.code.text OpenDoor.zero_count.code.width :=
  Layout.placed (base := place) (width := widths) (ts := [code.text, OpenDoor.zero_count.code.text]) (t := OpenDoor.zero_count.code.text) fits (List.Mem.tail _ (List.Mem.head _))
    (Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc OpenDoor.zero_count.code.pc OpenDoor.zero_count.code.text) (words := OpenDoor.zero_count.code.text.words) (count := OpenDoor.zero_count.code.text.count)
      (ret := stopPC) (by decide +kernel)) (by decide +kernel)
theorem placed : Claim.Loaded allPlan machine [code, OpenDoor.zero_count.code] := ⟨there0, there1⟩
theorem entered : At machine (Layout.pc code.pc code.text 0) start := by
  have entry : Layout.pc code.pc code.text 0 = BitVec.ofNat 64 268437632 := by decide +kernel
  rw [entry]
  exact Platform.Linked.initialAt (d := args) (m := mapping) (i := 268437632) rfl checked (by decide +kernel)
theorem stopLow : machine.ret.toNat < 2^55 := by
  show stopPC.toNat < 2^55
  decide
theorem registers : start.regs.gpr = ((Vector.replicate 31 (0 : BitVec 64)).setIfInBounds 0 0x100000000).setIfInBounds 30 stopPC := rfl
theorem link : start.regs.gpr[30] = machine.ret := by
  rw [show machine.ret = stopPC from rfl]
  simp only [registers]
  exact Vector.getElem_setIfInBounds_self (by decide)
theorem stackPointer : start.regs.SP_EL0 = 4294967344#64 := rfl
/-- The lent stack bytes: the last 32 of the 48 that may be written. -/
theorem room_ : StackGiven 32 machine start := by
  have all : ByteBudget machine start (start.regs.SP_EL0 - BitVec.ofNat 64 48) 48 :=
    Platform.Linked.byteBudget (d := args) 268437632#64 window 4294967296 48 (by decide) (by decide) (by decide +kernel) rfl
  have last := all.slice 1 32 (by decide)
  rw [stackPointer] at last
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [below, stackPointer]
    exact last
  · rw [stackPointer]; decide
  · rw [stackPointer]; decide
  · rw [stackPointer]; decide
theorem bytes_ {a n : Nat} {x : BitVec (n * 8)} (ok : mapping.rangeOK a n = true) (eq : ∀ j : Fin n, page (a + j.val) = x.extractLsb' (8 * j.val) 8) :
    ReadOK start (memory start) (BitVec.ofNat 64 a) n x := Platform.Linked.readElement (d := args) mapping 268437632#64 a n x rfl ok eq
theorem readable {a n : Nat} {x : BitVec (n * 8)} (h : ReadOK start (memory start) (BitVec.ofNat 64 a) n x) : Access.ReadGrant start (BitVec.ofNat 64 a) n :=
  ⟨⟨h.low, h.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, h.bytes j hj⟩⟩
theorem writable {a n : Nat} {x : BitVec (n * 8)} (h : ReadOK start (memory start) (BitVec.ofNat 64 a) n x) (low : 4294967296 ≤ a) (some_ : 0 < n)
    (high : a + n ≤ 4294967296 + 48) : Access.WriteGrant machine start (BitVec.ofNat 64 a) n := by
  refine ⟨⟨h.low, h.normal⟩, fun j hj => ?_, ?_⟩
  · rw [← BitVec.ofNat_add]
    exact (Platform.Linked.Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := stopPC) 268437632#64 window
      (a + j) 1 (by omega) (by omega)).access
  · exact (Platform.Linked.Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := stopPC) 268437632#64 window
      a n low high).inW
theorem number0 : arg 64 start 0 = 0x100000000#64 := by
  rw [arg_64 start 0 (by decide), registers]
  decide +kernel
theorem c_there : cBlock.base start = BitVec.ofNat 64 4294967296 := number0.trans (by decide)
theorem c_n : Versions.wordView (memory start) (cBlock.base start + BitVec.ofNat 64 0) 4 0x1#32 := by
  rw [c_there, ← BitVec.ofNat_add]
  exact (bytes_ (a := 4294967296) (n := 4) (x := 0x1#32) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem c_last : Versions.wordView (memory start) (cBlock.base start + BitVec.ofNat 64 4) 4 0x2#32 := by
  rw [c_there, ← BitVec.ofNat_add]
  exact (bytes_ (a := 4294967300) (n := 4) (x := 0x2#32) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem c_id : Versions.wordView (memory start) (cBlock.base start + BitVec.ofNat 64 8) 4 0x3#32 := by
  rw [c_there, ← BitVec.ofNat_add]
  exact (bytes_ (a := 4294967304) (n := 4) (x := 0x3#32) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem c_whole : ReadOK start (memory start) (BitVec.ofNat 64 4294967296) 12 (Versions.pack (fun j => page (4294967296 + j)) 12) := bytes_ (inside (by decide) (by decide)) (fun j => (Versions.pack_byte (fun j => page (4294967296 + j)) j.isLt).symm)
def c_is : Contents cBlock.parts := (#v[0x1#32], #v[0x2#32], #v[0x3#32], ())
theorem c_given : BlockGiven cBlock machine start c_is := by
  refine ⟨?_, ?_, ?_, fun _ => ⟨?_, (Holds.field c_n (Holds.field c_last (Holds.field c_id trivial))), valid_free _ (by decide) _⟩, fun _ => by rw [c_there]; exact writable c_whole (by decide) (by decide) (by decide)⟩
  · rw [c_there]; decide
  · rw [c_there]; decide
  · rw [c_there]; decide
  · rw [c_there]; exact readable c_whole
def structs_ : Ins blocks := (c_is, ())
def arrays_ : Rows arrays := (())
/-- The state is a variable here: Lean must not unfold the whole start state. -/
theorem areas_ {s : State} (c_at_ : cBlock.base s = BitVec.ofNat 64 4294967296) :
    areas s blocks structs_ ++ arrayAreas s arrays arrays_ =
      [⟨true, BitVec.ofNat 64 4294967296, 12⟩] := by
  show [(⟨true, cBlock.base s, 12⟩ : Area)] = _
  rw [c_at_]
theorem allowed_ {s : State}  : allowed s structs_ arrays_ := trivial
end Example
open Example

theorem satisfiable_of {plan : AccessPlan} {E : Env} {s : State} (loaded : Claim.Loaded plan E [code, OpenDoor.zero_count.code]) (safe : E.Safe) (det : CodeDet E.code)
    (at0 : At E (Layout.pc code.pc code.text 0) s) (low : E.ret.toNat < 2^55) (link : s.regs.gpr[30] = E.ret) (given : All E s blocks structs_)
    (supply : Supply E s arrays arrays_) (ok : allowed s structs_ arrays_) (sp : s.regs.SP_EL0 = 4294967344#64) (room : StackGiven 32 E s)
    (there : areas s blocks structs_ ++ arrayAreas s arrays arrays_ =
      [⟨true, BitVec.ofNat 64 4294967296, 12⟩]) :
    Satisfiable code [OpenDoor.zero_count.code] blocks arrays [] [] allowed (fun _ _ _ => 32) 32 := by
  refine ⟨plan, E, s, structs_, arrays_, loaded, safe, det, at0, low, link, (fun _ h => nomatch h), given, supply, ok, by rw [sp]; decide,
    fun _ => room, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [there]; decide
  · rw [there]; show ApartAll _ (⟨true, below s 32, 32⟩ :: _); rw [below, sp]; exact apart_below (by decide +kernel)
  · rw [there]; show ApartAll _ (⟨true, below s 32, 32⟩ :: _); rw [below, sp]; exact apart_below (by decide +kernel)
  · rw [there]; decide
  · rw [there]; decide
  · exact trivial
theorem Example.satisfiable : Satisfiable code [OpenDoor.zero_count.code] blocks arrays [] [] allowed (fun _ _ _ => 32) 32 :=
  satisfiable_of placed safe (Platform.Linked.det checked) entered stopLow link ⟨c_given, trivial⟩ trivial
    (allowed_ ) stackPointer room_ (areas_ c_there)
/-- ALL CONDITIONS CAN HOLD TOGETHER: the call of this example meets them. The type is that of `result` with `False` in the place of what
it says about the end, and then `¬`. -/
theorem Example.can_hold : ¬ ∀ (plan : AccessPlan) (E : Env) (s : State), Claim.Called code [OpenDoor.zero_count.code] plan E s <|
    (∀ w ∈ ([] : List RegBits), w.ok s.regs.gpr) → ∀ xs, All E s blocks xs → ∀ ys, Supply E s arrays ys → allowed s xs ys →
    ((32 : Nat) ≠ 0 → StackGiven 32 E s) → ApartAll [] (⟨true, below s 32, 32⟩ :: (areas s blocks xs ++ arrayAreas s arrays ys)) →
    E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret → False := by
  intro bad
  obtain ⟨plan, E, s, xs, ys, loaded, safe, det, start, low, link, inputs, given, supply, ok, _, stack, _, _, apart, _⟩ := Example.satisfiable
  exact bad plan E s loaded safe det start inputs xs given ys supply ok stack apart low link
/-- The whole record of the library: the claim, the check of its header, and one ordinary call. -/
theorem Example.runs : Certified code [OpenDoor.zero_count.code] blocks arrays [] [] false 18 (.bits 0 0 32) [] [] [] allowed (fun _ _ _ => 32) 32 none (value model) where
  sound := by decide +kernel
  aligned := by decide +kernel
  bounded := fun _ _ _ _ _ _ _ _ => ⟨Nat.le_refl 32, rfl⟩
  named := fun _ _ h => ⟨(named model h).1, (named model h).2, rfl, rfl⟩
  told := rfl
  shiftsTold := by decide +kernel
  satisfiable := Example.satisfiable
  works := result
end OpenDoor.reset_count
end
#print axioms OpenDoor.reset_count.result
#print axioms OpenDoor.reset_count.Example.runs
#print axioms OpenDoor.reset_count.Example.can_hold
