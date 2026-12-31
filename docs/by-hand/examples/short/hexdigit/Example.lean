module
public import OpenDoor.hexdigit.Proof
public import CertiFFI.Card.Entry.CallSafety.WorksWrite
public import CertiFFI.Card.Entry.CallSafety.KnownCall
public import CertiFFI.Card.Entry.CallSafety.PlatformStack
public import CertiFFI.Card.Entry.CallSafety.PlatformOutput
public import CertiFFI.Card.Entry.CallSafety.PlatformConstants

/-! Written by tools/open_door/memory.py --example: one call that meets every condition of the claim, including SmallWith.
Without such a call a claim can be true and empty. -/
@[expose] public noncomputable section
namespace OpenDoor.hexdigit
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
def stored : BitVec (0 * 8) := 0x0#(0 * 8)
def page (i : Nat) : BitVec 8 :=
  if 268436736 ≤ i ∧ i < 268436756 then wordByte [0x92400c00, 0x90000001, 0x9114c021, 0x38616800, 0xd65f03c0] (i - 268436736) else
  if 268436784 ≤ i ∧ i < 268436800 then hextab_.bytes[i - 268436784]?.getD 0 else
  if 4294967296 ≤ i ∧ i < 4294967296 then stored.extractLsb' (8 * (i - 4294967296)) 8 else 0
def sites : List Nat := [268436736, 268436740, 268436744, 268436748, 268436752]
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor (sites ++ [268435456]) 4294967296 [1048576]
abbrev stopPC : BitVec 64 := 0x3000#64
abbrev args : SynCore.Input := ⟨page, ((Vector.replicate 31 (0 : BitVec 64)).setIfInBounds 0 0x5).setIfInBounds 30 stopPC, 0x2000, false, 2#2⟩
abbrev start : State := @Platform.Linked.state args mapping 268436736#64
abbrev machine : Env := Platform.Linked.outputEnv page sites stopPC 4294967296 0
theorem mapped : (Platform.Linked.valid mapping page sites stopPC && mapping.outputOK 4294967296 0) = true := by decide +kernel
theorem checked : Platform.Linked.valid mapping page sites stopPC = true := (Bool.and_eq_true_iff.mp mapped).1
theorem window : mapping.outputOK 4294967296 0 = true := (Bool.and_eq_true_iff.mp mapped).2
theorem inside {a n : Nat} (low : 4294967296 ≤ a) (high : a + n ≤ 4294967296 + 0) : mapping.rangeOK a n = true :=
  range_part (range_of_output window) low high
theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ 4294967296 ∨ 4294967296 + 0 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
theorem placed : Claim.Loaded (accessPlan 0x10000000) machine [(code 0x10000000)] :=
  OpenDoor.hexdigit.loaded (by decide) (by decide) (Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc (code 0x10000000).pc (code 0x10000000).text) (words := listing.words)
    (count := listing.count) (ret := stopPC) (by decide +kernel))
theorem entered : At machine (Layout.pc (code 0x10000000).pc (code 0x10000000).text 0) start := by
  have entry : Layout.pc (code 0x10000000).pc (code 0x10000000).text 0 = BitVec.ofNat 64 268436736 := by decide +kernel
  rw [entry]
  exact Platform.Linked.initialAt (d := args) (m := mapping) (i := 268436736) rfl checked (by decide +kernel)
theorem stopLow : machine.ret.toNat < 2^55 := by
  show stopPC.toNat < 2^55
  decide
theorem registers : start.regs.gpr = ((Vector.replicate 31 (0 : BitVec 64)).setIfInBounds 0 0x5).setIfInBounds 30 stopPC := rfl
theorem link : start.regs.gpr[30] = machine.ret := by
  rw [show machine.ret = stopPC from rfl]
  simp only [registers]
  exact Vector.getElem_setIfInBounds_self (by decide)
theorem stackPointer : start.regs.SP_EL0 = 8192#64 := rfl
/-- The bytes of the program file stand in this state. -/
theorem file_ : FileData start 0x10000000#64 [hextab_] := by
  refine Platform.Linked.fileDataPages_at (d := args) mapping 268436736#64 0x10000000#64 [hextab_] rfl (by decide +kernel) (by decide) (by decide +kernel) ?_
  intro c hc j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  · have hlen : hextab_.bytes.length = 16 := by decide +kernel
    have hj' : j < 16 := hlen ▸ hj
    have hat : hextab_.at_ = 1328 := rfl
    rw [hat]
    change page (268436784 + j) = _
    unfold page
    rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj, Option.getD_some]
theorem bytes_ {a n : Nat} {x : BitVec (n * 8)} (ok : mapping.rangeOK a n = true) (eq : ∀ j : Fin n, page (a + j.val) = x.extractLsb' (8 * j.val) 8) :
    ReadOK start (memory start) (BitVec.ofNat 64 a) n x := Platform.Linked.readElement (d := args) mapping 268436736#64 a n x rfl ok eq
theorem readable {a n : Nat} {x : BitVec (n * 8)} (h : ReadOK start (memory start) (BitVec.ofNat 64 a) n x) : Access.ReadGrant start (BitVec.ofNat 64 a) n :=
  ⟨⟨h.low, h.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, h.bytes j hj⟩⟩
theorem writable {a n : Nat} {x : BitVec (n * 8)} (h : ReadOK start (memory start) (BitVec.ofNat 64 a) n x) (low : 4294967296 ≤ a) (some_ : 0 < n)
    (high : a + n ≤ 4294967296 + 0) : Access.WriteGrant machine start (BitVec.ofNat 64 a) n := by
  refine ⟨⟨h.low, h.normal⟩, fun j hj => ?_, ?_⟩
  · rw [← BitVec.ofNat_add]
    exact (Platform.Linked.Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := stopPC) 268436736#64 window
      (a + j) 1 (by omega) (by omega)).access
  · exact (Platform.Linked.Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := stopPC) 268436736#64 window
      a n low high).inW
theorem number0 : arg 64 start 0 = 0x5#64 := by
  rw [arg_64 start 0 (by decide), registers]
  decide +kernel
def structs_ : Ins blocks := (())
def arrays_ : Rows arrays := (())
/-- The state is a variable here: Lean must not unfold the whole start state. -/
theorem areas_ {s : State}  :
    areas s blocks structs_ ++ arrayAreas s arrays arrays_ =
      [] := by
  show [] = _
  rw []
theorem allowed_ {s : State} (n0 : arg 64 s 0 = 0x5#64) : allowed s structs_ arrays_ := trivial
end Example
open Example
theorem apart_of {s : State} (sp : s.regs.SP_EL0 = 8192#64)
    (there : areas s blocks structs_ ++ arrayAreas s arrays arrays_ =
      []) :
    ApartAll [] (⟨true, below s 0, 0⟩ :: (areas s blocks structs_ ++ arrayAreas s arrays arrays_ ++ constantAreas 0x10000000 [hextab_])) := by
  rw [there]; show ApartAll _ (⟨true, below s 0, 0⟩ :: _); rw [below, sp]; exact Platform.Linked.apart_known (by decide +kernel)
theorem apart_ : ApartAll [] (⟨true, below start 0, 0⟩ :: (areas start blocks structs_ ++ arrayAreas start arrays arrays_ ++ constantAreas 0x10000000 [hextab_])) :=
  apart_of stackPointer (areas_ )
theorem small_of {s : State} (ok : allowed s structs_ arrays_)
    (there : areas s blocks structs_ ++ arrayAreas s arrays arrays_ =
      []) :
    SmallWith [hextab_] (code 0x10000000) blocks arrays allowed (fun _ _ _ => 0) s structs_ arrays_ := by
  refine ⟨ok, by decide, ?_⟩; rw [there]; dsimp only; decide
theorem small_ : SmallWith [hextab_] (code 0x10000000) blocks arrays allowed (fun _ _ _ => 0) start structs_ arrays_ :=
  small_of (allowed_ number0) (areas_ )
/-- ALL CONDITIONS CAN HOLD TOGETHER: the call of this example meets them. The type is that of `result` with `False` in the place of what
it says about the end, and then `¬`. -/
theorem Example.can_hold : ¬ ∀ (plan : AccessPlan) (E : Env) (s : State), Claim.Called (code 0x10000000) [] plan E s <| (∀ a ∈ ([] : List Assumed), a.Holds 0x10000000 E s) → FileData s 0x10000000 [hextab_] → (∀ w ∈ ([] : List RegBits), w.ok s.regs.gpr) →
    ∀ xs, All E s blocks xs → ∀ ys, Supply E s arrays ys → SmallWith [hextab_] (code 0x10000000) blocks arrays allowed (fun _ _ _ => 0) s xs ys →
    ((0 : Nat) ≠ 0 → StackGiven 0 E s) → ApartAll [] (⟨true, below s 0, 0⟩ :: (areas s blocks xs ++ arrayAreas s arrays ys ++ constantAreas 0x10000000 [hextab_])) →
    E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret → False :=
  fun bad => bad (accessPlan 0x10000000) machine start placed safe (Platform.Linked.det checked) entered nofun file_ (fun _ h => nomatch h) structs_ trivial arrays_ trivial small_ (fun h => absurd rfl h) apart_ stopLow link
/-- The result is written out: no condition is left. -/
theorem Example.runs : ∃ k t, Run machine k start t ∧
    Recorded (accessPlan 0x10000000) machine (InAreas (⟨true, below start 0, 0⟩ :: (areas start blocks structs_ ++ arrayAreas start arrays arrays_ ++ constantAreas 0x10000000 [hextab_]))) k start t ∧
    t.regs._PC = stopPC ∧ ∃ g V, atState start g start.regs.SP_EL0 none V t ∧ KeptAbi false 18 start g ∧
      (Answer.bits 0 0 32).Holds start g (value model start structs_ arrays_).1 (lengths arrays arrays_) ∧
      OthersUnchanged start (⟨true, below start 0, 0⟩ :: (areas start blocks structs_ ++ arrayAreas start arrays arrays_ ++ constantAreas 0x10000000 [hextab_])) V ∧
      BlocksAfter start V blocks structs_ (value model start structs_ arrays_).2.1 ∧
      ArraysAfter start V arrays arrays_ (value model start structs_ arrays_).2.2 := by
  obtain ⟨k, t, path, log, stop, g, V, there, kept, ans, _, others, ba, aa⟩ :=
    result 0x10000000 (by decide) (by decide) (accessPlan 0x10000000) machine start placed safe (Platform.Linked.det checked) entered nofun file_ (fun _ h => nomatch h) structs_ trivial arrays_ trivial
      (allowed_ number0) (fun h => absurd rfl h) apart_ stopLow link
  exact ⟨k, t, path, log, stop, g, V, there, kept, ans, others, ba, aa⟩
end OpenDoor.hexdigit
end
#print axioms OpenDoor.hexdigit.result
#print axioms OpenDoor.hexdigit.Example.runs
#print axioms OpenDoor.hexdigit.Example.can_hold
