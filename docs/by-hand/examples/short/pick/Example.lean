module
public import OpenDoor.pick.Proof
public import CertiFFI.Card.Entry.CallSafety.WorksWrite
public import CertiFFI.Card.Entry.CallSafety.KnownCall
public import CertiFFI.Card.Entry.CallSafety.PlatformStack
public import CertiFFI.Card.Entry.CallSafety.PlatformOutput
public import CertiFFI.Card.Entry.CallSafety.PlatformConstants

/-! Written by tools/open_door/memory.py --example: one call that meets every condition of the claim, and the whole record of the library.
Without such a call a claim can be true and empty. -/
@[expose] public noncomputable section
namespace OpenDoor.pick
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
  if 268435840 ≤ i ∧ i < 268435860 then wordByte [0x92400c00, 0x90000001, 0x9109c021, 0xb8607820, 0xd65f03c0] (i - 268435840) else
  if 268436080 ≤ i ∧ i < 268436144 then tab_.bytes[i - 268436080]?.getD 0 else
  if 4294967296 ≤ i ∧ i < 4294967296 then stored.extractLsb' (8 * (i - 4294967296)) 8 else 0
def sites : List Nat := [268435840, 268435844, 268435848, 268435852, 268435856]
def mapping : Platform.Linked.Mapping := Platform.Linked.mappingFor (sites ++ [268435456]) 4294967296 [1048576]
abbrev stopPC : BitVec 64 := 0x3000#64
abbrev args : SynCore.Input := ⟨page, ((Vector.replicate 31 (0 : BitVec 64)).setIfInBounds 0 0x5).setIfInBounds 30 stopPC, 0x2000, false, 2#2⟩
abbrev start : State := @Platform.Linked.state args mapping 268435840#64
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
theorem placed : Claim.Loaded accessPlan machine [code] :=
  OpenDoor.pick.loaded (Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc code.pc code.text) (words := listing.words)
    (count := listing.count) (ret := stopPC) (by decide +kernel))
theorem entered : At machine (Layout.pc code.pc code.text 0) start := by
  have entry : Layout.pc code.pc code.text 0 = BitVec.ofNat 64 268435840 := by decide +kernel
  rw [entry]
  exact Platform.Linked.initialAt (d := args) (m := mapping) (i := 268435840) rfl checked (by decide +kernel)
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
theorem file_ : FileData start 0#64 [tab_] := by
  refine Platform.Linked.fileDataPages (d := args) mapping 268435840#64 [tab_] rfl (by decide +kernel) ?_
  intro c hc j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  · have hlen : tab_.bytes.length = 64 := by decide +kernel
    have hj' : j < 64 := hlen ▸ hj
    have hat : tab_.at_ = 268436080 := rfl
    rw [hat]
    change page (268436080 + j) = _
    unfold page
    rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj, Option.getD_some]
theorem bytes_ {a n : Nat} {x : BitVec (n * 8)} (ok : mapping.rangeOK a n = true) (eq : ∀ j : Fin n, page (a + j.val) = x.extractLsb' (8 * j.val) 8) :
    ReadOK start (memory start) (BitVec.ofNat 64 a) n x := Platform.Linked.readElement (d := args) mapping 268435840#64 a n x rfl ok eq
theorem readable {a n : Nat} {x : BitVec (n * 8)} (h : ReadOK start (memory start) (BitVec.ofNat 64 a) n x) : Access.ReadGrant start (BitVec.ofNat 64 a) n :=
  ⟨⟨h.low, h.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, h.bytes j hj⟩⟩
theorem writable {a n : Nat} {x : BitVec (n * 8)} (h : ReadOK start (memory start) (BitVec.ofNat 64 a) n x) (low : 4294967296 ≤ a) (some_ : 0 < n)
    (high : a + n ≤ 4294967296 + 0) : Access.WriteGrant machine start (BitVec.ofNat 64 a) n := by
  refine ⟨⟨h.low, h.normal⟩, fun j hj => ?_, ?_⟩
  · rw [← BitVec.ofNat_add]
    exact (Platform.Linked.Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := stopPC) 268435840#64 window
      (a + j) 1 (by omega) (by omega)).access
  · exact (Platform.Linked.Mapping.outputWindow (d := args) (bytes := page) (sites := sites) (ret := stopPC) 268435840#64 window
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

theorem satisfiable_of {plan : AccessPlan} {E : Env} {s : State} (loaded : Claim.Loaded plan E [code]) (safe : E.Safe) (det : CodeDet E.code)
    (at0 : At E (Layout.pc code.pc code.text 0) s) (low : E.ret.toNat < 2^55) (link : s.regs.gpr[30] = E.ret) (given : All E s blocks structs_)
    (supply : Supply E s arrays arrays_) (ok : allowed s structs_ arrays_) (sp : s.regs.SP_EL0 = 8192#64) (file : FileData s 0#64 [tab_])
    (there : areas s blocks structs_ ++ arrayAreas s arrays arrays_ =
      []) :
    SatisfiableWith [] 0#64 [tab_] code [] blocks arrays [] [] allowed (fun _ _ _ => 0) 0 := by
  refine ⟨plan, E, s, structs_, arrays_, loaded, safe, det, at0, low, link, file, (fun _ h => nomatch h), given, supply, ok, by rw [sp]; decide,
    fun h => absurd rfl h, rfl, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, nofun⟩
  · rw [there]; decide
  · rw [there]; show ApartAll _ (⟨true, below s 0, 0⟩ :: _); rw [below, sp]; exact Platform.Linked.apart_known (by decide +kernel)
  · rw [there]; show ApartAll _ (⟨true, below s 0, 0⟩ :: _); rw [below, sp]; exact Platform.Linked.apart_known (by decide +kernel)
  · rw [there]; decide
  · rw [there]; decide
  · exact trivial
theorem Example.satisfiable : SatisfiableWith [] 0#64 [tab_] code [] blocks arrays [] [] allowed (fun _ _ _ => 0) 0 :=
  satisfiable_of placed safe (Platform.Linked.det checked) entered stopLow link trivial trivial
    (allowed_ number0) stackPointer file_ (areas_ )
/-- **The certificate.** It holds what `works` says, the check of the header and of the constants, and one ordinary call.
`check --constant` compares the bytes of the constants with the program file. -/
theorem result : CertifiedWith [] 0#64 [tab_] code [] blocks arrays [] [] false 18 (.bits 0 0 32) [] [] [] allowed (fun _ _ _ => 0) 0 none (value model) where
  sound := by decide +kernel
  placed := ⟨rfl, by decide⟩
  constantsSound := by
    simp only [constantsSound, List.all_cons, List.all_nil, Platform.Linked.agreeSelf, Bool.true_and, Bool.and_true]
    decide +kernel
  assumedSound := rfl
  assumedFair := nofun
  assumedOnce := List.nodup_nil
  assumedUnknown := nofun
  assumedOutside := rfl
  assumedReturns := rfl
  assumedSites := nofun
  outsideCode := by unfold OutsideCode; decide +kernel
  aligned := by decide +kernel
  dataAligned := by decide +kernel
  bounded := fun _ _ _ _ _ _ _ _ => ⟨Nat.le_refl 0, rfl⟩
  named := fun _ _ h => ⟨(named model h).1, (named model h).2, rfl, rfl⟩
  told := rfl
  shiftsTold := by decide +kernel
  satisfiable := Example.satisfiable
  works := works
/-- The certificate holds the ordinary call itself (`satisfiable`), so the example is the certificate. -/
theorem Example.runs : CertifiedWith [] 0#64 [tab_] code [] blocks arrays [] [] false 18 (.bits 0 0 32) [] [] [] allowed (fun _ _ _ => 0) 0 none (value model) := result
end OpenDoor.pick
end
#print axioms OpenDoor.pick.result
#print axioms OpenDoor.pick.Example.runs
