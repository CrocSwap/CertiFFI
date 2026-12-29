module
public import OpenDoor.sum.Proof
public import CertiFFI.Card.Entry.CallSafety.WorksWrite
public import CertiFFI.Card.Entry.CallSafety.TransferOps
public import CertiFFI.Card.Entry.CallSafety.CompareValue
public import CertiFFI.Card.Entry.CallSafety.KnownCall
public import CertiFFI.Card.Entry.CallSafety.PlatformStack
public import CertiFFI.Card.Entry.CallSafety.PlatformOutput

@[expose] public noncomputable section
namespace OpenDoor.sum
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open CertiFFI.Card.Entry.CallSafety.Claim (memory reg Kept)
open CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Memory.WriteGen
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
open Steps.sum

namespace Example
def wordByte (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8
def stored0 : BitVec (16 * 8) := 0x9000000030000000100000010#(16 * 8)
def stored1 : BitVec (12 * 8) := 0xffffffff0000000700000005#(12 * 8)
def page (i : Nat) : BitVec 8 :=
  if 4259840 ≤ i ∧ i < 4259892 then wordByte [0xb9400803, 0x34000143, 0xf9400001, 0xd2800000, 0x8b234823, 0xd503201f, 0xb8404422, 0x8b020000, 0xeb03003f, 0x54ffffa1, 0xd65f03c0, 0xd2800000, 0xd65f03c0] (i - 4259840) else
  if 4294967296 ≤ i ∧ i < 4294967312 then stored0.extractLsb' (8 * (i - 4294967296)) 8 else
  if 4294967312 ≤ i ∧ i < 4294967324 then stored1.extractLsb' (8 * (i - 4294967312)) 8 else
  0
def sites : List Nat := [4259840, 4259844, 4259848, 4259852, 4259856, 4259860, 4259864, 4259868, 4259872, 4259876, 4259880, 4259884, 4259888]
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 4294967296 [1048576]
abbrev stopPC : BitVec 64 := 0x3000#64
abbrev args : SynCore.Input := ⟨page, ((Vector.replicate 31 (0 : BitVec 64)).setIfInBounds 0 0x100000000).setIfInBounds 30 stopPC, 0x100000000, false, 2#2⟩
abbrev start : State := @Platform.Linked.state args mapping 4259840#64
abbrev machine : Env := Platform.Linked.outputEnv page sites stopPC 4294967296 32
theorem mapped : (Platform.Linked.valid mapping page sites stopPC && mapping.outputOK 4294967296 32) = true := by decide +kernel
theorem checked : Platform.Linked.valid mapping page sites stopPC = true := (Bool.and_eq_true_iff.mp mapped).1
theorem window : mapping.outputOK 4294967296 32 = true := (Bool.and_eq_true_iff.mp mapped).2
theorem inside {a n : Nat} (low : 4294967296 ≤ a) (high : a + n ≤ 4294967296 + 32) : mapping.rangeOK a n = true :=
  range_part (range_of_output window) low high
theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ 4294967296 ∨ 4294967296 + 32 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
theorem loaded : Claim.Loaded accessPlan machine [code] :=
  OpenDoor.sum.loaded (Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc code.pc code.text) (words := listing.words)
    (count := listing.count) (ret := stopPC) (by decide +kernel))
theorem entered : At machine (Layout.pc code.pc code.text 0) start := by
  have entry : Layout.pc code.pc code.text 0 = BitVec.ofNat 64 4259840 := by decide +kernel
  rw [entry]
  exact Platform.Linked.initialAt (d := args) (m := mapping) (i := 4259840) rfl checked (by decide +kernel)
theorem stopLow : machine.ret.toNat < 2^55 := by
  show stopPC.toNat < 2^55
  decide
theorem registers : start.regs.gpr = ((Vector.replicate 31 (0 : BitVec 64)).setIfInBounds 0 0x100000000).setIfInBounds 30 stopPC := rfl
theorem link : start.regs.gpr[30] = machine.ret := by
  rw [show machine.ret = stopPC from rfl]
  simp only [registers]
  exact Vector.getElem_setIfInBounds_self (by decide)
theorem stackPointer : start.regs.SP_EL0 = 4294967296#64 := rfl
/-- `byteBudget` is stated for a window that is exactly the lent bytes. Here the window is larger. -/
theorem wider {s : State} {p : BitVec 64} {ret : BitVec 64} {a n b m size : Nat} (lo : b ≤ a) (hi : a + n ≤ b + m)
    (h : ByteBudget (Platform.Linked.outputEnv page sites ret a n) s p size) :
    ByteBudget (Platform.Linked.outputEnv page sites ret b m) s p size := by
  refine ⟨⟨h.alignBot, h.alignBits, h.normal, h.w16, h.low, fun q hq => ?_⟩, h.byte⟩
  obtain ⟨y, ⟨l, u⟩, tag⟩ := h.inW q hq
  exact ⟨y, ⟨Nat.le_trans lo l, Nat.lt_of_lt_of_le u hi⟩, tag⟩
theorem stack : StackGiven 0 machine start := by
  refine ⟨wider (a := 4294967296) (n := 0) (by decide) (by decide)
    (Platform.Linked.byteBudget (d := args) 4259840#64 window 4294967296 0 (by decide) (by decide) (by decide +kernel) rfl), ?_, ?_, ?_⟩ <;>
    (rw [stackPointer]; decide)
theorem view {a n : Nat} {x : BitVec (n * 8)} (ok : mapping.rangeOK a n = true) (eq : ∀ j : Fin n, page (a + j.val) = x.extractLsb' (8 * j.val) 8) :
    ReadOK start (memory start) (BitVec.ofNat 64 a) n x := Platform.Linked.readElement (d := args) mapping 4259840#64 a n x rfl ok eq
theorem pointer0 : outer.base start = BitVec.ofNat 64 4294967296 := rfl
theorem there0 : outer.base start = BitVec.ofNat 64 4294967296 := rfl
theorem readWhole0 : ReadOK start (memory start) (BitVec.ofNat 64 4294967296) 16 stored0 := view (inside (by decide) (by decide)) (by decide +kernel)
theorem readable0 : Access.ReadGrant start (BitVec.ofNat 64 4294967296) 16 :=
  ⟨⟨readWhole0.low, readWhole0.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, readWhole0.bytes j hj⟩⟩
theorem holds0 : Versions.wordView (memory start) (outer.base start + BitVec.ofNat 64 0) 8 0x100000010#64 := by
  rw [there0, ← BitVec.ofNat_add]
  exact (view (a := 4294967296) (n := 8) (x := 0x100000010#64) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem holds1 : Versions.wordView (memory start) (outer.base start + BitVec.ofNat 64 8) 4 0x3#32 := by
  rw [there0, ← BitVec.ofNat_add]
  exact (view (a := 4294967304) (n := 4) (x := 0x3#32) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem holds2 : Versions.wordView (memory start) (outer.base start + BitVec.ofNat 64 12) 4 0x9#32 := by
  rw [there0, ← BitVec.ofNat_add]
  exact (view (a := 4294967308) (n := 4) (x := 0x9#32) (inside (by decide) (by decide)) (by decide +kernel)).bytes
def fields : Header := (#v[0x100000010#64], #v[0x3#32], #v[0x9#32], ())
theorem given0 : BlockGiven outer machine start fields := by
  refine ⟨?_, ?_, ?_, fun _ => ⟨?_, Holds.field holds0 (Holds.field holds1 (Holds.field holds2 trivial)), valid_free _ (by decide) _⟩, fun h => absurd rfl h⟩
  · rw [there0]; decide
  · rw [there0]; decide
  · rw [there0]; decide
  · rw [there0]; exact readable0
def elements : List (BitVec (4 * 8)) := [0x5#32, 0x7#32, 0xffffffff#32]
theorem there1 : items.place.address start = BitVec.ofNat 64 4294967312 := given0.pointer holds0
theorem element0 : Versions.wordView (memory start) (items.place.address start + BitVec.ofNat 64 (4 * 0)) 4 0x5#32 := by
  rw [there1, ← BitVec.ofNat_add]
  exact (view (a := 4294967312) (n := 4) (x := 0x5#32) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem element1 : Versions.wordView (memory start) (items.place.address start + BitVec.ofNat 64 (4 * 1)) 4 0x7#32 := by
  rw [there1, ← BitVec.ofNat_add]
  exact (view (a := 4294967316) (n := 4) (x := 0x7#32) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem element2 : Versions.wordView (memory start) (items.place.address start + BitVec.ofNat 64 (4 * 2)) 4 0xffffffff#32 := by
  rw [there1, ← BitVec.ofNat_add]
  exact (view (a := 4294967320) (n := 4) (x := 0xffffffff#32) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem readArray : ReadOK start (memory start) (BitVec.ofNat 64 4294967312) 12 stored1 := view (inside (by decide) (by decide)) (by decide +kernel)
theorem given1 : ArrayGiven items machine start elements := by
  refine ⟨?_, ?_, ?_, fun _ => ⟨?_, ?_⟩, fun h => absurd rfl h⟩
  · show (if outer.base start = 0 then 0 else (number (memory start) (outer.base start + BitVec.ofNat 64 8) 4).toNat) = 3
    rw [ite_eq_right given0.some, number_of_view holds1]; rfl
  · rw [there1]; decide
  · rw [there1]; decide
  · rw [there1]; exact ⟨⟨readArray.low, readArray.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, readArray.bytes j hj⟩⟩
  · intro i hi
    have small : i < 3 := hi
    match i, small with
    | 0, _ => exact element0
    | 1, _ => exact element1
    | 2, _ => exact element2
end Example

/-- The general step: the state is a variable, so that Lean never unfolds a concrete one. -/
theorem satisfiable_of {plan : AccessPlan} {E : Env} {s : State} {q : Header} {xs : List (BitVec (4 * 8))} (loaded : Claim.Loaded plan E [code])
    (safe : E.Safe) (det : CodeDet E.code) (at0 : At E (Layout.pc code.pc code.text 0) s) (low : E.ret.toNat < 2^55) (link : s.regs.gpr[30] = E.ret)
    (given0 : BlockGiven outer E s q) (given1 : ArrayGiven items E s xs) (three : xs.length = 3) (stack : StackGiven 0 E s)
    (there0 : outer.base s = 4294967296#64) (there1 : items.place.address s = 4294967312#64) :
    Satisfiable code [] [outer] [items] [] [] (fun _ _ _ => True) (fun _ _ _ => 0) 0 := by
  have ap2 : Versions.Apart (outer.base s) 16 (items.place.address s) (4 * xs.length) := by
    rw [there0, there1, three]
    intro i hi
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have apart (w0 w1 : Bool) : ApartAll [] [(⟨true, below s 0, 0⟩ : Area), ⟨w0, outer.base s, 16⟩, ⟨w1, items.place.address s, 4 * xs.length⟩] := by
    intro i j hi hj lt
    have small : j < 3 := hj
    have pair : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inr (.inl fun _ _ => Nat.zero_le _)
    · exact .inr (.inl fun _ _ => Nat.zero_le _)
    · exact .inr (.inl ap2)
  refine ⟨plan, E, s, (q, ()), (xs, ()), ?_⟩
  intro n data
  have one : ∀ a ∈ data, a ∈ ([⟨false, outer.base s, 16⟩, ⟨false, items.place.address s, 4 * xs.length⟩] : List Area) := fun a mem => mem
  refine ⟨loaded, safe, det, at0, low, link, (fun _ h => nomatch h), ⟨given0, trivial⟩, ⟨given1, trivial⟩, trivial, stack.aligned,
    fun _ => stack, rfl, ?_, apart false false, apart true true, ?_, ?_, ⟨fun _ => by show 2 ≤ xs.length; omega, trivial⟩⟩
  · intro a mem
    have mem := one a mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · show 0 < 16; decide
    · show 0 < 4 * xs.length; omega
  · intro a mem
    have mem := one a mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · show 2^32 ≤ (outer.base s).toNat; rw [there0]; decide
    · show 2^32 ≤ (items.place.address s).toNat; rw [there1]; decide
  · show 16 + (4 * xs.length + 0) < 2^32
    omega

/-- The whole record of the library: the claim, the check of the header, and one ordinary call. By hand: this is no pass. -/
theorem Example.runs : Certified code [] [outer] [items] [] [] false 4 (.bits 0 0 64) [] [] [] (fun _ _ _ => True) (fun _ _ _ => 0) 0 (some steps) value where
  sound := by decide +kernel
  aligned := by decide +kernel
  bounded := fun _ _ _ _ _ _ _ _ => ⟨Nat.le_refl 0, rfl⟩
  named := fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
  told := rfl
  shiftsTold := by decide +kernel
  satisfiable := satisfiable_of Example.loaded Example.safe (Platform.Linked.det Example.checked) Example.entered Example.stopLow Example.link
    Example.given0 Example.given1 rfl Example.stack Example.there0 Example.there1
  works := result

/-- ALL CONDITIONS CAN HOLD TOGETHER: the state of `Example.runs.satisfiable` meets them. The type is that of `result` with `False` in the place of what it says about the end, and then `¬`. -/
theorem Example.can_hold : ¬ ∀ (plan : AccessPlan) (E : Env) (s : State), Claim.Called code [] plan E s <|
    (∀ w ∈ ([] : List RegBits), w.ok s.regs.gpr) → ∀ xs, All E s [outer] xs → ∀ ys, Supply E s [items] ys → True →
    ((0 : Nat) ≠ 0 → StackGiven 0 E s) → ApartAll [] (⟨true, below s 0, 0⟩ :: (areas s [outer] xs ++ arrayAreas s [items] ys)) →
    E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret → False := by
  intro bad
  obtain ⟨plan, E, s, xs, ys, loaded, safe, det, start, low, link, inputs, given, supply, _, _, stack, _, _, apart, _⟩ := Example.runs.satisfiable
  exact bad plan E s loaded safe det start inputs xs given ys supply trivial stack apart low link

/-! ## Two calls at the edge -/
namespace Empty
def wordByte (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8
def stored0 : BitVec (16 * 8) := 0x9000000000000000000000000#(16 * 8)
def page (i : Nat) : BitVec 8 :=
  if 4259840 ≤ i ∧ i < 4259892 then wordByte [0xb9400803, 0x34000143, 0xf9400001, 0xd2800000, 0x8b234823, 0xd503201f, 0xb8404422, 0x8b020000, 0xeb03003f, 0x54ffffa1, 0xd65f03c0, 0xd2800000, 0xd65f03c0] (i - 4259840) else
  if 4294967296 ≤ i ∧ i < 4294967312 then stored0.extractLsb' (8 * (i - 4294967296)) 8 else
  0
def sites : List Nat := [4259840, 4259844, 4259848, 4259852, 4259856, 4259860, 4259864, 4259868, 4259872, 4259876, 4259880, 4259884, 4259888]
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 4294967296 [1048576]
abbrev stopPC : BitVec 64 := 0x3000#64
abbrev args : SynCore.Input := ⟨page, ((Vector.replicate 31 (0 : BitVec 64)).setIfInBounds 0 0x100000000).setIfInBounds 30 stopPC, 0x100000000, false, 2#2⟩
abbrev start : State := @Platform.Linked.state args mapping 4259840#64
abbrev machine : Env := Platform.Linked.outputEnv page sites stopPC 4294967296 32
theorem mapped : (Platform.Linked.valid mapping page sites stopPC && mapping.outputOK 4294967296 32) = true := by decide +kernel
theorem checked : Platform.Linked.valid mapping page sites stopPC = true := (Bool.and_eq_true_iff.mp mapped).1
theorem window : mapping.outputOK 4294967296 32 = true := (Bool.and_eq_true_iff.mp mapped).2
theorem inside {a n : Nat} (low : 4294967296 ≤ a) (high : a + n ≤ 4294967296 + 32) : mapping.rangeOK a n = true :=
  range_part (range_of_output window) low high
theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ 4294967296 ∨ 4294967296 + 32 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
theorem loaded : Claim.Loaded accessPlan machine [code] :=
  OpenDoor.sum.loaded (Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc code.pc code.text) (words := listing.words)
    (count := listing.count) (ret := stopPC) (by decide +kernel))
theorem entered : At machine (Layout.pc code.pc code.text 0) start := by
  have entry : Layout.pc code.pc code.text 0 = BitVec.ofNat 64 4259840 := by decide +kernel
  rw [entry]
  exact Platform.Linked.initialAt (d := args) (m := mapping) (i := 4259840) rfl checked (by decide +kernel)
theorem stopLow : machine.ret.toNat < 2^55 := by
  show stopPC.toNat < 2^55
  decide
theorem registers : start.regs.gpr = ((Vector.replicate 31 (0 : BitVec 64)).setIfInBounds 0 0x100000000).setIfInBounds 30 stopPC := rfl
theorem link : start.regs.gpr[30] = machine.ret := by
  rw [show machine.ret = stopPC from rfl]
  simp only [registers]
  exact Vector.getElem_setIfInBounds_self (by decide)
theorem stackPointer : start.regs.SP_EL0 = 4294967296#64 := rfl
/-- `byteBudget` is stated for a window that is exactly the lent bytes. Here the window is larger. -/
theorem wider {s : State} {p : BitVec 64} {ret : BitVec 64} {a n b m size : Nat} (lo : b ≤ a) (hi : a + n ≤ b + m)
    (h : ByteBudget (Platform.Linked.outputEnv page sites ret a n) s p size) :
    ByteBudget (Platform.Linked.outputEnv page sites ret b m) s p size := by
  refine ⟨⟨h.alignBot, h.alignBits, h.normal, h.w16, h.low, fun q hq => ?_⟩, h.byte⟩
  obtain ⟨y, ⟨l, u⟩, tag⟩ := h.inW q hq
  exact ⟨y, ⟨Nat.le_trans lo l, Nat.lt_of_lt_of_le u hi⟩, tag⟩
theorem stack : StackGiven 0 machine start := by
  refine ⟨wider (a := 4294967296) (n := 0) (by decide) (by decide)
    (Platform.Linked.byteBudget (d := args) 4259840#64 window 4294967296 0 (by decide) (by decide) (by decide +kernel) rfl), ?_, ?_, ?_⟩ <;>
    (rw [stackPointer]; decide)
theorem view {a n : Nat} {x : BitVec (n * 8)} (ok : mapping.rangeOK a n = true) (eq : ∀ j : Fin n, page (a + j.val) = x.extractLsb' (8 * j.val) 8) :
    ReadOK start (memory start) (BitVec.ofNat 64 a) n x := Platform.Linked.readElement (d := args) mapping 4259840#64 a n x rfl ok eq
theorem pointer0 : outer.base start = BitVec.ofNat 64 4294967296 := rfl
theorem there0 : outer.base start = BitVec.ofNat 64 4294967296 := rfl
theorem readWhole0 : ReadOK start (memory start) (BitVec.ofNat 64 4294967296) 16 stored0 := view (inside (by decide) (by decide)) (by decide +kernel)
theorem readable0 : Access.ReadGrant start (BitVec.ofNat 64 4294967296) 16 :=
  ⟨⟨readWhole0.low, readWhole0.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, readWhole0.bytes j hj⟩⟩
theorem holds0 : Versions.wordView (memory start) (outer.base start + BitVec.ofNat 64 0) 8 0x0#64 := by
  rw [there0, ← BitVec.ofNat_add]
  exact (view (a := 4294967296) (n := 8) (x := 0x0#64) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem holds1 : Versions.wordView (memory start) (outer.base start + BitVec.ofNat 64 8) 4 0x0#32 := by
  rw [there0, ← BitVec.ofNat_add]
  exact (view (a := 4294967304) (n := 4) (x := 0x0#32) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem holds2 : Versions.wordView (memory start) (outer.base start + BitVec.ofNat 64 12) 4 0x9#32 := by
  rw [there0, ← BitVec.ofNat_add]
  exact (view (a := 4294967308) (n := 4) (x := 0x9#32) (inside (by decide) (by decide)) (by decide +kernel)).bytes
def fields : Header := (#v[0x0#64], #v[0x0#32], #v[0x9#32], ())
theorem given0 : BlockGiven outer machine start fields := by
  refine ⟨?_, ?_, ?_, fun _ => ⟨?_, Holds.field holds0 (Holds.field holds1 (Holds.field holds2 trivial)), valid_free _ (by decide) _⟩, fun h => absurd rfl h⟩
  · rw [there0]; decide
  · rw [there0]; decide
  · rw [there0]; decide
  · rw [there0]; exact readable0
def elements : List (BitVec (4 * 8)) := []
theorem there1 : items.place.address start = BitVec.ofNat 64 0 := given0.pointer holds0
theorem readArray : ReadOK start (memory start) (BitVec.ofNat 64 0) 0 (0#(0 * 8)) := view (by decide +kernel) (by decide +kernel)
theorem given1 : ArrayGiven items machine start elements := by
  refine ⟨?_, ?_, ?_, fun _ => ⟨?_, ?_⟩, fun h => absurd rfl h⟩
  · show (if outer.base start = 0 then 0 else (number (memory start) (outer.base start + BitVec.ofNat 64 8) 4).toNat) = 0
    rw [ite_eq_right given0.some, number_of_view holds1]; rfl
  · rw [there1]; decide
  · rw [there1]; decide
  · rw [there1]; exact ⟨⟨readArray.low, readArray.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, readArray.bytes j hj⟩⟩
  · intro i hi
    have small : i < 0 := hi
    match i, small with
    | _, no => exact absurd no (Nat.not_lt_zero _)
/-- NO ELEMENT, item = NULL: the function returns 0. No condition is left. -/
theorem runs : ∃ t g V, Run machine 4 start t ∧ t.regs._PC = machine.ret ∧ atState start g start.regs.SP_EL0 none V t ∧ reg 64 g 0 = 0#64 := by
  have apart : ApartAll [] [(⟨true, below start 0, 0⟩ : Area), ⟨false, outer.base start, 16⟩, ⟨false, items.place.address start, 4 * 0⟩] := by
    intro i j hi hj lt
    have small : j < 3 := hj
    have pair : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inr (.inl fun _ _ => Nat.zero_le _)
    · exact .inr (.inl fun _ _ => Nat.zero_le _)
    · exact .inl ⟨rfl, rfl⟩
  obtain ⟨t, go, _, stop, g, V, last, _, res, _⟩ := result accessPlan machine start loaded safe (Platform.Linked.det checked) entered (fun _ h => nomatch h)
    (fields, ()) ⟨given0, trivial⟩ (elements, ()) ⟨given1, trivial⟩ trivial (fun h => absurd rfl h) apart stopLow link
  have number : model elements = 0#64 := by decide +kernel
  exact ⟨t, g, V, go, stop, last, res.trans number⟩
end Empty
namespace Self
def wordByte (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8
def stored0 : BitVec (16 * 8) := 0x9000000040000000100000000#(16 * 8)
def page (i : Nat) : BitVec 8 :=
  if 4259840 ≤ i ∧ i < 4259892 then wordByte [0xb9400803, 0x34000143, 0xf9400001, 0xd2800000, 0x8b234823, 0xd503201f, 0xb8404422, 0x8b020000, 0xeb03003f, 0x54ffffa1, 0xd65f03c0, 0xd2800000, 0xd65f03c0] (i - 4259840) else
  if 4294967296 ≤ i ∧ i < 4294967312 then stored0.extractLsb' (8 * (i - 4294967296)) 8 else
  0
def sites : List Nat := [4259840, 4259844, 4259848, 4259852, 4259856, 4259860, 4259864, 4259868, 4259872, 4259876, 4259880, 4259884, 4259888]
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 4294967296 [1048576]
abbrev stopPC : BitVec 64 := 0x3000#64
abbrev args : SynCore.Input := ⟨page, ((Vector.replicate 31 (0 : BitVec 64)).setIfInBounds 0 0x100000000).setIfInBounds 30 stopPC, 0x100000000, false, 2#2⟩
abbrev start : State := @Platform.Linked.state args mapping 4259840#64
abbrev machine : Env := Platform.Linked.outputEnv page sites stopPC 4294967296 32
theorem mapped : (Platform.Linked.valid mapping page sites stopPC && mapping.outputOK 4294967296 32) = true := by decide +kernel
theorem checked : Platform.Linked.valid mapping page sites stopPC = true := (Bool.and_eq_true_iff.mp mapped).1
theorem window : mapping.outputOK 4294967296 32 = true := (Bool.and_eq_true_iff.mp mapped).2
theorem inside {a n : Nat} (low : 4294967296 ≤ a) (high : a + n ≤ 4294967296 + 32) : mapping.rangeOK a n = true :=
  range_part (range_of_output window) low high
theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ 4294967296 ∨ 4294967296 + 32 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
theorem loaded : Claim.Loaded accessPlan machine [code] :=
  OpenDoor.sum.loaded (Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc code.pc code.text) (words := listing.words)
    (count := listing.count) (ret := stopPC) (by decide +kernel))
theorem entered : At machine (Layout.pc code.pc code.text 0) start := by
  have entry : Layout.pc code.pc code.text 0 = BitVec.ofNat 64 4259840 := by decide +kernel
  rw [entry]
  exact Platform.Linked.initialAt (d := args) (m := mapping) (i := 4259840) rfl checked (by decide +kernel)
theorem stopLow : machine.ret.toNat < 2^55 := by
  show stopPC.toNat < 2^55
  decide
theorem registers : start.regs.gpr = ((Vector.replicate 31 (0 : BitVec 64)).setIfInBounds 0 0x100000000).setIfInBounds 30 stopPC := rfl
theorem link : start.regs.gpr[30] = machine.ret := by
  rw [show machine.ret = stopPC from rfl]
  simp only [registers]
  exact Vector.getElem_setIfInBounds_self (by decide)
theorem stackPointer : start.regs.SP_EL0 = 4294967296#64 := rfl
/-- `byteBudget` is stated for a window that is exactly the lent bytes. Here the window is larger. -/
theorem wider {s : State} {p : BitVec 64} {ret : BitVec 64} {a n b m size : Nat} (lo : b ≤ a) (hi : a + n ≤ b + m)
    (h : ByteBudget (Platform.Linked.outputEnv page sites ret a n) s p size) :
    ByteBudget (Platform.Linked.outputEnv page sites ret b m) s p size := by
  refine ⟨⟨h.alignBot, h.alignBits, h.normal, h.w16, h.low, fun q hq => ?_⟩, h.byte⟩
  obtain ⟨y, ⟨l, u⟩, tag⟩ := h.inW q hq
  exact ⟨y, ⟨Nat.le_trans lo l, Nat.lt_of_lt_of_le u hi⟩, tag⟩
theorem stack : StackGiven 0 machine start := by
  refine ⟨wider (a := 4294967296) (n := 0) (by decide) (by decide)
    (Platform.Linked.byteBudget (d := args) 4259840#64 window 4294967296 0 (by decide) (by decide) (by decide +kernel) rfl), ?_, ?_, ?_⟩ <;>
    (rw [stackPointer]; decide)
theorem view {a n : Nat} {x : BitVec (n * 8)} (ok : mapping.rangeOK a n = true) (eq : ∀ j : Fin n, page (a + j.val) = x.extractLsb' (8 * j.val) 8) :
    ReadOK start (memory start) (BitVec.ofNat 64 a) n x := Platform.Linked.readElement (d := args) mapping 4259840#64 a n x rfl ok eq
theorem pointer0 : outer.base start = BitVec.ofNat 64 4294967296 := rfl
theorem there0 : outer.base start = BitVec.ofNat 64 4294967296 := rfl
theorem readWhole0 : ReadOK start (memory start) (BitVec.ofNat 64 4294967296) 16 stored0 := view (inside (by decide) (by decide)) (by decide +kernel)
theorem readable0 : Access.ReadGrant start (BitVec.ofNat 64 4294967296) 16 :=
  ⟨⟨readWhole0.low, readWhole0.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, readWhole0.bytes j hj⟩⟩
theorem holds0 : Versions.wordView (memory start) (outer.base start + BitVec.ofNat 64 0) 8 0x100000000#64 := by
  rw [there0, ← BitVec.ofNat_add]
  exact (view (a := 4294967296) (n := 8) (x := 0x100000000#64) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem holds1 : Versions.wordView (memory start) (outer.base start + BitVec.ofNat 64 8) 4 0x4#32 := by
  rw [there0, ← BitVec.ofNat_add]
  exact (view (a := 4294967304) (n := 4) (x := 0x4#32) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem holds2 : Versions.wordView (memory start) (outer.base start + BitVec.ofNat 64 12) 4 0x9#32 := by
  rw [there0, ← BitVec.ofNat_add]
  exact (view (a := 4294967308) (n := 4) (x := 0x9#32) (inside (by decide) (by decide)) (by decide +kernel)).bytes
def fields : Header := (#v[0x100000000#64], #v[0x4#32], #v[0x9#32], ())
theorem given0 : BlockGiven outer machine start fields := by
  refine ⟨?_, ?_, ?_, fun _ => ⟨?_, Holds.field holds0 (Holds.field holds1 (Holds.field holds2 trivial)), valid_free _ (by decide) _⟩, fun h => absurd rfl h⟩
  · rw [there0]; decide
  · rw [there0]; decide
  · rw [there0]; decide
  · rw [there0]; exact readable0
def elements : List (BitVec (4 * 8)) := [0x0#32, 0x1#32, 0x4#32, 0x9#32]
theorem there1 : items.place.address start = BitVec.ofNat 64 4294967296 := given0.pointer holds0
theorem element0 : Versions.wordView (memory start) (items.place.address start + BitVec.ofNat 64 (4 * 0)) 4 0x0#32 := by
  rw [there1, ← BitVec.ofNat_add]
  exact (view (a := 4294967296) (n := 4) (x := 0x0#32) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem element1 : Versions.wordView (memory start) (items.place.address start + BitVec.ofNat 64 (4 * 1)) 4 0x1#32 := by
  rw [there1, ← BitVec.ofNat_add]
  exact (view (a := 4294967300) (n := 4) (x := 0x1#32) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem element2 : Versions.wordView (memory start) (items.place.address start + BitVec.ofNat 64 (4 * 2)) 4 0x4#32 := by
  rw [there1, ← BitVec.ofNat_add]
  exact (view (a := 4294967304) (n := 4) (x := 0x4#32) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem element3 : Versions.wordView (memory start) (items.place.address start + BitVec.ofNat 64 (4 * 3)) 4 0x9#32 := by
  rw [there1, ← BitVec.ofNat_add]
  exact (view (a := 4294967308) (n := 4) (x := 0x9#32) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem readArray : ReadOK start (memory start) (BitVec.ofNat 64 4294967296) 16 (stored0) := view (inside (by decide) (by decide)) (by decide +kernel)
theorem given1 : ArrayGiven items machine start elements := by
  refine ⟨?_, ?_, ?_, fun _ => ⟨?_, ?_⟩, fun h => absurd rfl h⟩
  · show (if outer.base start = 0 then 0 else (number (memory start) (outer.base start + BitVec.ofNat 64 8) 4).toNat) = 4
    rw [ite_eq_right given0.some, number_of_view holds1]; rfl
  · rw [there1]; decide
  · rw [there1]; decide
  · rw [there1]; exact ⟨⟨readArray.low, readArray.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, readArray.bytes j hj⟩⟩
  · intro i hi
    have small : i < 4 := hi
    match i, small with
    | 0, _ => exact element0
    | 1, _ => exact element1
    | 2, _ => exact element2
    | 3, _ => exact element3
/-- THE ARRAY LIES OVER THE STRUCT THAT HOLDS ITS LENGTH: item is the address of the struct itself, count = 4. The elements are the struct's own four words 0, 1, 4, 9, and the function returns 14. Covered, because nothing is written. No condition is left. -/
theorem runs : ∃ t g V, Run machine 23 start t ∧ t.regs._PC = machine.ret ∧ atState start g start.regs.SP_EL0 none V t ∧ reg 64 g 0 = 14#64 := by
  have apart : ApartAll [] [(⟨true, below start 0, 0⟩ : Area), ⟨false, outer.base start, 16⟩, ⟨false, items.place.address start, 4 * 4⟩] := by
    intro i j hi hj lt
    have small : j < 3 := hj
    have pair : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inr (.inl fun _ _ => Nat.zero_le _)
    · exact .inr (.inl fun _ _ => Nat.zero_le _)
    · exact .inl ⟨rfl, rfl⟩
  obtain ⟨t, go, _, stop, g, V, last, _, res, _⟩ := result accessPlan machine start loaded safe (Platform.Linked.det checked) entered (fun _ h => nomatch h)
    (fields, ()) ⟨given0, trivial⟩ (elements, ()) ⟨given1, trivial⟩ trivial (fun h => absurd rfl h) apart stopLow link
  have number : model elements = 14#64 := by decide +kernel
  exact ⟨t, g, V, go, stop, last, res.trans number⟩
end Self

end OpenDoor.sum
end
#print axioms OpenDoor.sum.Example.runs
#print axioms OpenDoor.sum.Example.can_hold
#print axioms OpenDoor.sum.Empty.runs
#print axioms OpenDoor.sum.Self.runs
