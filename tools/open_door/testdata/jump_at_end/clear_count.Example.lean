module
public import OpenDoor.clear_count.Proof
public import CertiFFI.Card.Entry.CallSafety.WorksWrite
public import CertiFFI.Card.Entry.CallSafety.KnownCall
public import CertiFFI.Card.Entry.CallSafety.PlatformStack
public import CertiFFI.Card.Entry.CallSafety.PlatformOutput

/-! Adapted by hand from what tools/open_door/memory.py --example writes for the called function: one call that meets every condition of the claim, and the whole record of the library.
Without such a call a claim can be true and empty. -/
@[expose] public noncomputable section
namespace OpenDoor.clear_count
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
def stored : BitVec (12 * 8) := 0x30000000200000001#(12 * 8)
def page (i : Nat) : BitVec 8 :=
  if 2147483660 ≤ i ∧ i < 2147483676 then wordByte [0xa9bf7bfd, 0x910003fd, 0xa8c17bfd, 0x17fffffa] (i - 2147483660) else
  if 2147483648 ≤ i ∧ i < 2147483660 then wordByte [0xb900001f, 0xb900041f, 0xd65f03c0] (i - 2147483648) else
  if 4294967296 ≤ i ∧ i < 4294967308 then stored.extractLsb' (8 * (i - 4294967296)) 8 else 0
def sites : List Nat := [2147483648, 2147483652, 2147483656, 2147483660, 2147483664, 2147483668, 2147483672]
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor sites 4294967296 [1048576]
abbrev stopPC : BitVec 64 := 0x3000#64
abbrev args : SynCore.Input := ⟨page, ((Vector.replicate 31 (0 : BitVec 64)).setIfInBounds 0 0x100000000).setIfInBounds 30 stopPC, 0x100000020, false, 2#2⟩
abbrev start : State := @Platform.Linked.state args mapping 2147483660#64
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
abbrev place (t : Listing.Text) : BitVec 64 := if t.count = 4 then code.pc else OpenDoor.zero_count.code.pc
abbrev widths (t : Listing.Text) : Nat → Nat := if t.count = 4 then code.width else OpenDoor.zero_count.code.width
def bothPlan : AccessPlan := Layout.plan place widths [code.text, OpenDoor.zero_count.code.text]
theorem fits : Layout.fits place [code.text, OpenDoor.zero_count.code.text] = true := by decide +kernel
theorem there0 : Layout.Placed bothPlan machine code.pc code.text code.width :=
  Layout.placed (base := place) (width := widths) (ts := [code.text, OpenDoor.zero_count.code.text]) (t := code.text) fits (List.Mem.head _)
    (Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc code.pc code.text) (words := code.text.words) (count := code.text.count)
      (ret := stopPC) (by decide +kernel)) (by decide +kernel)
theorem there1 : Layout.Placed bothPlan machine OpenDoor.zero_count.code.pc OpenDoor.zero_count.code.text OpenDoor.zero_count.code.width :=
  Layout.placed (base := place) (width := widths) (ts := [code.text, OpenDoor.zero_count.code.text]) (t := OpenDoor.zero_count.code.text) fits (List.Mem.tail _ (List.Mem.head _))
    (Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc OpenDoor.zero_count.code.pc OpenDoor.zero_count.code.text) (words := OpenDoor.zero_count.code.text.words) (count := OpenDoor.zero_count.code.text.count)
      (ret := stopPC) (by decide +kernel)) (by decide +kernel)
theorem placed : Claim.Loaded bothPlan machine [code, OpenDoor.zero_count.code] := ⟨there0, there1⟩
theorem entered : At machine (Layout.pc code.pc code.text 0) start := by
  have entry : Layout.pc code.pc code.text 0 = BitVec.ofNat 64 2147483660 := by decide +kernel
  rw [entry]
  exact Platform.Linked.initialAt (d := args) (m := mapping) (i := 2147483660) rfl checked (by decide +kernel)
theorem stopLow : machine.ret.toNat < 2^55 := by
  show stopPC.toNat < 2^55
  decide
theorem registers : start.regs.gpr = ((Vector.replicate 31 (0 : BitVec 64)).setIfInBounds 0 0x100000000).setIfInBounds 30 stopPC := rfl
theorem link : start.regs.gpr[30] = machine.ret := by
  rw [show machine.ret = stopPC from rfl]
  simp only [registers]
  exact Vector.getElem_setIfInBounds_self (by decide)
theorem stackPointer : start.regs.SP_EL0 = 4294967328#64 := rfl
theorem bytes_ {a n : Nat} {x : BitVec (n * 8)} (ok : mapping.rangeOK a n = true) (eq : ∀ j : Fin n, page (a + j.val) = x.extractLsb' (8 * j.val) 8) :
    ReadOK start (memory start) (BitVec.ofNat 64 a) n x := Platform.Linked.readElement (d := args) mapping 2147483660#64 a n x rfl ok eq
theorem readable {a n : Nat} {x : BitVec (n * 8)} (h : ReadOK start (memory start) (BitVec.ofNat 64 a) n x) : Access.ReadGrant start (BitVec.ofNat 64 a) n :=
  ⟨⟨h.low, h.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, h.bytes j hj⟩⟩
theorem writable {a n : Nat} {x : BitVec (n * 8)} (h : ReadOK start (memory start) (BitVec.ofNat 64 a) n x) (low : 4294967296 ≤ a) (some_ : 0 < n)
    (high : a + n ≤ 4294967296 + 32) : Access.WriteGrant machine start (BitVec.ofNat 64 a) n := by
  refine ⟨⟨h.low, h.normal⟩, fun j hj => ?_, ?_⟩
  · rw [← BitVec.ofNat_add]
    exact (Platform.Linked.Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := stopPC) 2147483660#64 window
      (a + j) 1 (by omega) (by omega)).access
  · exact (Platform.Linked.Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := stopPC) 2147483660#64 window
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
theorem c_whole : ReadOK start (memory start) (BitVec.ofNat 64 4294967296) 12 (0x30000000200000001#(12 * 8)) := bytes_ (inside (by decide) (by decide)) (by decide +kernel)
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
/-- The stack: of the 32 bytes that may be written, the last 16. -/
theorem room : StackGiven 16 machine start := by
  have all : ByteBudget machine start (start.regs.SP_EL0 - BitVec.ofNat 64 32) 32 :=
    Platform.Linked.byteBudget (d := args) 2147483660#64 window 4294967296 32 (by decide) (by decide) (by decide +kernel) rfl
  have last := all.slice 1 16 (by decide)
  rw [stackPointer] at last
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [below, stackPointer]
    exact last
  · rw [stackPointer]; decide
  · rw [stackPointer]; decide
  · rw [stackPointer]; decide
theorem apart_of {s : State} (sp : s.regs.SP_EL0 = 4294967328#64) (there : areas s blocks structs_ ++ arrayAreas s arrays arrays_ = [⟨true, BitVec.ofNat 64 4294967296, 12⟩]) :
    ApartAll [] (⟨true, below s 16, 16⟩ :: (areas s blocks structs_ ++ arrayAreas s arrays arrays_)) := by
  rw [there, below, sp]
  intro i j hi hj lt
  have two : j < 2 := hj
  obtain rfl : i = 0 := by omega
  obtain rfl : j = 1 := by omega
  have far : Versions.Apart (4294967328#64 - BitVec.ofNat 64 16) 16 (BitVec.ofNat 64 4294967296) 12 := by unfold Versions.Apart; decide +kernel
  exact Or.inr (Or.inl far)
/-- NO CONDITION IS LEFT: from this state the function returns, `n` and `last` are 0 and `id` is 3 as before. -/
theorem runs_of {plan : AccessPlan} {E : Env} {s : State} (loaded : Claim.Loaded plan E [code, OpenDoor.zero_count.code]) (safe : E.Safe) (det : CodeDet E.code)
    (at0 : At E (Layout.pc code.pc code.text 0) s) (low : E.ret.toNat < 2^55) (link : s.regs.gpr[30] = E.ret) (given : BlockGiven cBlock E s c_is)
    (room : StackGiven 16 E s) (apart : ApartAll [] (⟨true, below s 16, 16⟩ :: (areas s blocks structs_ ++ arrayAreas s arrays arrays_))) :
    ∃ n t g V, Run E n s t ∧ t.regs._PC = E.ret ∧ atState s g s.regs.SP_EL0 none V t ∧ Holds V (cBlock.base s) cBlock.parts (#v[0#32], #v[0#32], #v[0x3#32], ()) := by
  obtain ⟨n, t, path, _, stop, g, V, last, _, _, _, _, ⟨held, _⟩, _⟩ := result plan E s loaded safe det at0 (fun _ h => nomatch h)
    structs_ ⟨given, trivial⟩ arrays_ trivial trivial (fun _ => room) apart low link
  exact ⟨n, t, g, V, path, stop, last, held.1⟩
theorem runs : ∃ n t g V, Run machine n start t ∧ t.regs._PC = stopPC ∧ atState start g 4294967328#64 none V t ∧
    Holds V 4294967296#64 cBlock.parts (#v[0#32], #v[0#32], #v[0x3#32], ()) := by
  have h := runs_of placed safe (Platform.Linked.det checked) entered stopLow link c_given room (apart_of stackPointer (areas_ c_there))
  rw [c_there] at h
  exact h
theorem can_hold : ¬ ∀ (plan : AccessPlan) (E : Env) (s : State), Claim.Called code [OpenDoor.zero_count.code] plan E s <|
    (∀ w ∈ ([] : List RegBits), w.ok s.regs.gpr) → ∀ xs, All E s blocks xs → ∀ ys, Supply E s arrays ys → allowed s xs ys →
    ((16 : Nat) ≠ 0 → StackGiven 16 E s) → ApartAll [] (⟨true, below s 16, 16⟩ :: (areas s blocks xs ++ arrayAreas s arrays ys)) →
    E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret → False :=
  fun bad => bad bothPlan machine start placed safe (Platform.Linked.det checked) entered (fun _ h => nomatch h) structs_ ⟨c_given, trivial⟩ arrays_ trivial trivial
    (fun _ => room) (apart_of stackPointer (areas_ c_there)) stopLow link
end Example
end OpenDoor.clear_count
end
