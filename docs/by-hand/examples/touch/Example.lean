module
public import OpenDoor.touch.Proof
public import CertiFFI.Card.Entry.CallSafety.WorksWrite
public import CertiFFI.Card.Entry.CallSafety.TransferOps
public import CertiFFI.Card.Entry.CallSafety.CompareValue
public import CertiFFI.Card.Entry.CallSafety.KnownCall
public import CertiFFI.Card.Entry.CallSafety.PlatformStack
public import CertiFFI.Card.Entry.CallSafety.PlatformOutput

@[expose] public noncomputable section
namespace OpenDoor.touch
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
open Steps.touch

namespace Example
def wordByte (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8
def stored0 : BitVec (24 * 8) := 0x1200000001000000200000000000000010#(24 * 8)
def stored1 : BitVec (24 * 8) := 0x160000001500000000000000140000000000000013#(24 * 8)
def page (i : Nat) : BitVec 8 :=
  if 4259856 ≤ i ∧ i < 4259892 then wordByte [0xa9408402, 0x91000421, 0xf9000801, 0xd2800000, 0xb4000082, 0xf9400040, 0x52800061, 0xb9001441, 0xd65f03c0] (i - 4259856) else
  if 4294967296 ≤ i ∧ i < 4294967320 then stored0.extractLsb' (8 * (i - 4294967296)) 8 else
  if 4294967328 ≤ i ∧ i < 4294967352 then stored1.extractLsb' (8 * (i - 4294967328)) 8 else
  0
def sites : List Nat := [4259856, 4259860, 4259864, 4259868, 4259872, 4259876, 4259880, 4259884, 4259888]
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 4294967296 [1048576]
abbrev stopPC : BitVec 64 := 0x3000#64
abbrev args : SynCore.Input := ⟨page, ((Vector.replicate 31 (0 : BitVec 64)).setIfInBounds 0 0x100000000).setIfInBounds 30 stopPC, 0x100000000, false, 2#2⟩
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
theorem loaded : Claim.Loaded accessPlan machine [code] :=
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
    (Platform.Linked.byteBudget (d := args) 4259856#64 window 4294967296 0 (by decide) (by decide) (by decide +kernel) rfl), ?_, ?_, ?_⟩ <;>
    (rw [stackPointer]; decide)
theorem view {a n : Nat} {x : BitVec (n * 8)} (ok : mapping.rangeOK a n = true) (eq : ∀ j : Fin n, page (a + j.val) = x.extractLsb' (8 * j.val) 8) :
    ReadOK start (memory start) (BitVec.ofNat 64 a) n x := Platform.Linked.readElement (d := args) mapping 4259856#64 a n x rfl ok eq
theorem pointer0 : outer.base start = BitVec.ofNat 64 4294967296 := rfl
theorem there0 : outer.base start = BitVec.ofNat 64 4294967296 := rfl
theorem readWhole0 : ReadOK start (memory start) (BitVec.ofNat 64 4294967296) 24 stored0 := view (inside (by decide) (by decide)) (by decide +kernel)
theorem readable0 : Access.ReadGrant start (BitVec.ofNat 64 4294967296) 24 :=
  ⟨⟨readWhole0.low, readWhole0.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, readWhole0.bytes j hj⟩⟩
theorem writable0 : Access.WriteGrant machine start (BitVec.ofNat 64 4294967296) 24 := by
  refine ⟨⟨readWhole0.low, readWhole0.normal⟩, fun j hj => ?_, ?_⟩
  · rw [← BitVec.ofNat_add]
    exact (Platform.Linked.Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := stopPC) 4259856#64 window
      (4294967296 + j) 1 (by omega) (by omega)).access
  · exact (Platform.Linked.Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := stopPC) 4259856#64 window
      4294967296 24 (by decide) (by decide)).inW
theorem holds0_0 : Versions.wordView (memory start) (outer.base start + BitVec.ofNat 64 0) 8 0x10#64 := by
  rw [there0, ← BitVec.ofNat_add]
  exact (view (a := 4294967296) (n := 8) (x := 0x10#64) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem holds0_1 : Versions.wordView (memory start) (outer.base start + BitVec.ofNat 64 8) 8 0x100000020#64 := by
  rw [there0, ← BitVec.ofNat_add]
  exact (view (a := 4294967304) (n := 8) (x := 0x100000020#64) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem holds0_2 : Versions.wordView (memory start) (outer.base start + BitVec.ofNat 64 16) 8 0x12#64 := by
  rw [there0, ← BitVec.ofNat_add]
  exact (view (a := 4294967312) (n := 8) (x := 0x12#64) (inside (by decide) (by decide)) (by decide +kernel)).bytes
def fields_0 : Contents outer.parts := (#v[0x10#64], #v[0x100000020#64], #v[0x12#64], ())
theorem given_0 : BlockGiven outer machine start fields_0 := by
  refine ⟨?_, ?_, ?_, fun _ => ⟨?_, (Holds.field holds0_0 (Holds.field holds0_1 (Holds.field holds0_2 trivial))), valid_free _ (by decide) _⟩, fun _ => by rw [there0]; exact writable0⟩
  · rw [there0]; decide
  · rw [there0]; decide
  · rw [there0]; decide
  · rw [there0]; exact readable0
theorem pointer1 : inner.base start = BitVec.ofNat 64 4294967328 := given_0.pointer holds0_1
theorem there1 : inner.base start = BitVec.ofNat 64 4294967328 := given_0.pointer holds0_1
theorem readWhole1 : ReadOK start (memory start) (BitVec.ofNat 64 4294967328) 24 stored1 := view (inside (by decide) (by decide)) (by decide +kernel)
theorem readable1 : Access.ReadGrant start (BitVec.ofNat 64 4294967328) 24 :=
  ⟨⟨readWhole1.low, readWhole1.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, readWhole1.bytes j hj⟩⟩
theorem writable1 : Access.WriteGrant machine start (BitVec.ofNat 64 4294967328) 24 := by
  refine ⟨⟨readWhole1.low, readWhole1.normal⟩, fun j hj => ?_, ?_⟩
  · rw [← BitVec.ofNat_add]
    exact (Platform.Linked.Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := stopPC) 4259856#64 window
      (4294967328 + j) 1 (by omega) (by omega)).access
  · exact (Platform.Linked.Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := stopPC) 4259856#64 window
      4294967328 24 (by decide) (by decide)).inW
theorem holds1_0 : Versions.wordView (memory start) (inner.base start + BitVec.ofNat 64 0) 8 0x13#64 := by
  rw [there1, ← BitVec.ofNat_add]
  exact (view (a := 4294967328) (n := 8) (x := 0x13#64) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem holds1_1 : Versions.wordView (memory start) (inner.base start + BitVec.ofNat 64 8) 8 0x14#64 := by
  rw [there1, ← BitVec.ofNat_add]
  exact (view (a := 4294967336) (n := 8) (x := 0x14#64) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem holds1_2 : Versions.wordView (memory start) (inner.base start + BitVec.ofNat 64 16) 4 0x15#32 := by
  rw [there1, ← BitVec.ofNat_add]
  exact (view (a := 4294967344) (n := 4) (x := 0x15#32) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem holds1_3 : Versions.wordView (memory start) (inner.base start + BitVec.ofNat 64 20) 4 0x16#32 := by
  rw [there1, ← BitVec.ofNat_add]
  exact (view (a := 4294967348) (n := 4) (x := 0x16#32) (inside (by decide) (by decide)) (by decide +kernel)).bytes
def fields_1 : Contents inner.parts := (#v[0x13#64], #v[0x14#64], #v[0x15#32], #v[0x16#32], ())
theorem given_1 : BlockGiven inner machine start fields_1 := by
  refine ⟨?_, ?_, ?_, fun _ => ⟨?_, (Holds.field holds1_0 (Holds.field holds1_1 (Holds.field holds1_2 (Holds.field holds1_3 trivial)))), valid_free _ (by decide) _⟩, fun _ => by rw [there1]; exact writable1⟩
  · rw [there1]; decide
  · rw [there1]; decide
  · rw [there1]; decide
  · rw [there1]; exact readable1
end Example

/-- The general step: the state is a variable, so that Lean never unfolds a concrete one. -/
theorem satisfiable_of {plan : AccessPlan} {E : Env} {s : State} {x0 : Contents outer.parts} {x1 : Contents inner.parts} (loaded : Claim.Loaded plan E [code])
    (safe : E.Safe) (det : CodeDet E.code) (at0 : At E (Layout.pc code.pc code.text 0) s) (low : E.ret.toNat < 2^55) (link : s.regs.gpr[30] = E.ret)
    (given0 : BlockGiven outer E s x0) (given1 : BlockGiven inner E s x1) (stack : StackGiven 0 E s) (sp : s.regs.SP_EL0 = 4294967296#64)
    (pointer0 : outer.base s = 4294967296#64) (pointer1 : inner.base s = 4294967328#64) :
    Satisfiable code [] [outer, inner] [] [] [] (fun _ _ _ => True) (fun _ _ _ => 0) 0 := by
  have ap0_1 : Versions.Apart (below s 0) 0 (outer.base s) 24 := by
    unfold below
    rw [sp, pointer0]
    intro i hi
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have ap0_2 : Versions.Apart (below s 0) 0 (inner.base s) 24 := by
    unfold below
    rw [sp, pointer1]
    intro i hi
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have ap1_2 : Versions.Apart (outer.base s) 24 (inner.base s) 24 := by
    skip
    rw [pointer0, pointer1]
    intro i hi
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have apart (w0 w1 : Bool) : ApartAll [] [(⟨true, below s 0, 0⟩ : Area), ⟨w0, outer.base s, 24⟩, ⟨w1, inner.base s, 24⟩] := by
    intro i j hi hj lt
    have small : j < 3 := hj
    have pair : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ap0_1)
    · exact Or.inr (Or.inl ap0_2)
    · exact Or.inr (Or.inl ap1_2)
  refine ⟨plan, E, s, (x0, some x1, ()), (), ?_⟩
  intro n data
  have one : ∀ a ∈ data, a ∈ ([⟨true, outer.base s, 24⟩, ⟨true, inner.base s, 24⟩] : List Area) := fun a mem => mem
  refine ⟨loaded, safe, det, at0, low, link, (fun _ h => nomatch h), ⟨given0, given1, trivial⟩, trivial, trivial, stack.aligned,
    fun _ => stack, rfl, ?_, apart true true, apart true true, ?_, ?_, trivial⟩
  · intro a mem
    have mem := one a mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · show 0 < 24; decide
    · show 0 < 24; decide
  · intro a mem
    have mem := one a mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · show 2^32 ≤ (outer.base s).toNat; rw [pointer0]; decide
    · show 2^32 ≤ (inner.base s).toNat; rw [pointer1]; decide
  · show 24 + (24 + 0) < 2^32
    decide
theorem satisfiable : Satisfiable code [] [outer, inner] [] [] [] (fun _ _ _ => True) (fun _ _ _ => 0) 0 :=
  satisfiable_of Example.loaded Example.safe (Platform.Linked.det Example.checked) Example.entered Example.stopLow Example.link
    Example.given_0 Example.given_1 Example.stack Example.stackPointer Example.pointer0 Example.pointer1

/-- ALL CONDITIONS CAN HOLD TOGETHER: the state of `satisfiable` meets them. The type is that of `result` with `False` in the place of what it says about the end, and then `¬`. -/
theorem Example.can_hold : ¬ ∀ (plan : AccessPlan) (E : Env) (s : State), Claim.Called code [] plan E s <|
    (∀ w ∈ ([] : List RegBits), w.ok s.regs.gpr) → ∀ xs, All E s [outer, inner] xs → ∀ ys, Supply E s [] ys → True →
    ((0 : Nat) ≠ 0 → StackGiven 0 E s) → ApartAll [] (⟨true, below s 0, 0⟩ :: (areas s [outer, inner] xs ++ arrayAreas s [] ys)) →
    E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret → False := by
  intro bad
  obtain ⟨plan, E, s, xs, ys, loaded, safe, det, start, low, link, inputs, given, supply, _, _, stack, _, _, apart, _⟩ := satisfiable
  exact bad plan E s loaded safe det start inputs xs given ys supply trivial stack apart low link

/-- All that the common form of a certificate asks. Written by hand, not by the tool: this is no pass. -/
theorem Example.runs : Certified code [] [outer, inner] [] [] [] false 3 (.bits 0 0 64 : Answer) [] [] [] (fun _ _ _ => True) (fun _ _ _ => 0) 0 (some steps) value where
  sound := by decide +kernel
  aligned := by decide +kernel
  bounded := fun _ _ _ _ _ _ _ _ => ⟨Nat.le_refl 0, rfl⟩
  named := fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
  told := rfl
  shiftsTold := by decide +kernel
  satisfiable := satisfiable
  works := result
/-! ## The call with a NULL pointer -/
namespace NullCall
def wordByte (ws : List (BitVec 32)) (j : Nat) : BitVec 8 := (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8
def stored0 : BitVec (24 * 8) := 0x1200000000000000000000000000000010#(24 * 8)
def stored1 : BitVec (24 * 8) := 0x160000001500000000000000140000000000000013#(24 * 8)
def page (i : Nat) : BitVec 8 :=
  if 4259856 ≤ i ∧ i < 4259892 then wordByte [0xa9408402, 0x91000421, 0xf9000801, 0xd2800000, 0xb4000082, 0xf9400040, 0x52800061, 0xb9001441, 0xd65f03c0] (i - 4259856) else
  if 4294967296 ≤ i ∧ i < 4294967320 then stored0.extractLsb' (8 * (i - 4294967296)) 8 else
  if 4294967328 ≤ i ∧ i < 4294967352 then stored1.extractLsb' (8 * (i - 4294967328)) 8 else
  0
def sites : List Nat := [4259856, 4259860, 4259864, 4259868, 4259872, 4259876, 4259880, 4259884, 4259888]
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 4294967296 [1048576]
abbrev stopPC : BitVec 64 := 0x3000#64
abbrev args : SynCore.Input := ⟨page, ((Vector.replicate 31 (0 : BitVec 64)).setIfInBounds 0 0x100000000).setIfInBounds 30 stopPC, 0x100000000, false, 2#2⟩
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
theorem loaded : Claim.Loaded accessPlan machine [code] :=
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
    (Platform.Linked.byteBudget (d := args) 4259856#64 window 4294967296 0 (by decide) (by decide) (by decide +kernel) rfl), ?_, ?_, ?_⟩ <;>
    (rw [stackPointer]; decide)
theorem view {a n : Nat} {x : BitVec (n * 8)} (ok : mapping.rangeOK a n = true) (eq : ∀ j : Fin n, page (a + j.val) = x.extractLsb' (8 * j.val) 8) :
    ReadOK start (memory start) (BitVec.ofNat 64 a) n x := Platform.Linked.readElement (d := args) mapping 4259856#64 a n x rfl ok eq
theorem pointer0 : outer.base start = BitVec.ofNat 64 4294967296 := rfl
theorem there0 : outer.base start = BitVec.ofNat 64 4294967296 := rfl
theorem readWhole0 : ReadOK start (memory start) (BitVec.ofNat 64 4294967296) 24 stored0 := view (inside (by decide) (by decide)) (by decide +kernel)
theorem readable0 : Access.ReadGrant start (BitVec.ofNat 64 4294967296) 24 :=
  ⟨⟨readWhole0.low, readWhole0.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, readWhole0.bytes j hj⟩⟩
theorem writable0 : Access.WriteGrant machine start (BitVec.ofNat 64 4294967296) 24 := by
  refine ⟨⟨readWhole0.low, readWhole0.normal⟩, fun j hj => ?_, ?_⟩
  · rw [← BitVec.ofNat_add]
    exact (Platform.Linked.Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := stopPC) 4259856#64 window
      (4294967296 + j) 1 (by omega) (by omega)).access
  · exact (Platform.Linked.Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := stopPC) 4259856#64 window
      4294967296 24 (by decide) (by decide)).inW
theorem holds0_0 : Versions.wordView (memory start) (outer.base start + BitVec.ofNat 64 0) 8 0x10#64 := by
  rw [there0, ← BitVec.ofNat_add]
  exact (view (a := 4294967296) (n := 8) (x := 0x10#64) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem holds0_1 : Versions.wordView (memory start) (outer.base start + BitVec.ofNat 64 8) 8 0x0#64 := by
  rw [there0, ← BitVec.ofNat_add]
  exact (view (a := 4294967304) (n := 8) (x := 0x0#64) (inside (by decide) (by decide)) (by decide +kernel)).bytes
theorem holds0_2 : Versions.wordView (memory start) (outer.base start + BitVec.ofNat 64 16) 8 0x12#64 := by
  rw [there0, ← BitVec.ofNat_add]
  exact (view (a := 4294967312) (n := 8) (x := 0x12#64) (inside (by decide) (by decide)) (by decide +kernel)).bytes
def fields_0 : Contents outer.parts := (#v[0x10#64], #v[0x0#64], #v[0x12#64], ())
theorem given_0 : BlockGiven outer machine start fields_0 := by
  refine ⟨?_, ?_, ?_, fun _ => ⟨?_, (Holds.field holds0_0 (Holds.field holds0_1 (Holds.field holds0_2 trivial))), valid_free _ (by decide) _⟩, fun _ => by rw [there0]; exact writable0⟩
  · rw [there0]; decide
  · rw [there0]; decide
  · rw [there0]; decide
  · rw [there0]; exact readable0
/-- q.s is 0 at this call. -/
theorem absent1 : inner.place.absent start := given_0.pointer holds0_1
/-- THE CALL WITH q.s = 0 IS COVERED, no condition is left: q = {len 16, s 0, seen 18}. It returns 0, and seen is 19. -/
theorem runs : ∃ t g V, Run machine 6 start t ∧ t.regs._PC = machine.ret ∧ atState start g start.regs.SP_EL0 none V t ∧
    Claim.reg 64 g 0 = 0#64 ∧ Versions.wordView V (outer.base start + BitVec.ofNat 64 (16 + 8 * 0)) 8 0x13#64 := by
  have apart : ApartAll [] [(⟨true, below start 0, 0⟩ : Area), ⟨true, outer.base start, 24⟩, ⟨true, inner.base start, 0⟩] := by
    intro i j hi hj lt
    have small : j < 3 := hj
    have pair : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by omega
    rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl fun _ _ => Nat.zero_le _)
    · exact Or.inr (Or.inl fun _ _ => Nat.zero_le _)
    · exact Or.inr (Or.inl fun _ h => absurd h (Nat.not_lt_zero _))
  obtain ⟨t, go, _, stop, g, V, last, _, res, _, _, blocks, _⟩ :=
    result accessPlan machine start loaded safe (Platform.Linked.det checked) entered (fun _ h => nomatch h) (fields_0, none, ()) ⟨given_0, absent1, trivial⟩
      () trivial trivial (fun h => absurd rfl h) apart stopLow link
  exact ⟨t, g, V, go, stop, last, res, blocks.1.1.2.2.1 0 (by decide)⟩
end NullCall
end OpenDoor.touch
end
#print axioms OpenDoor.touch.Example.runs
#print axioms OpenDoor.touch.Example.can_hold
#print axioms OpenDoor.touch.NullCall.runs
