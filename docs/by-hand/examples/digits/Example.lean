/- SPDX-License-Identifier: Apache-2.0 -/
import OpenDoor.digits.Proof
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformPages
import CertiFFI.Card.Entry.CallSafety.KnownCall
import CertiFFI.Card.Entry.CallSafety.WorksWrite

noncomputable section
namespace OpenDoor.digits.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
open Claim.Memory OpenDoor.digits.Steps.digits
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000

theorem align16 (p : BitVec 64) (h : p.toNat % 16 = 0) : p = ArmFull.Functions.Align_bits p 16 := by
  change p = Sail.get_slice_int 64 (ArmFull.Functions.fdiv_int (Int.ofNat p.toNat) 16 * 16) 0
  have e : ArmFull.Functions.fdiv_int (Int.ofNat p.toNat) 16 * 16 = Int.ofNat p.toNat := by
    unfold ArmFull.Functions.fdiv_int
    simp [Int.tdiv_eq_ediv]
    omega
  rw [e]
  unfold Sail.get_slice_int
  simp
  apply BitVec.eq_of_toNat_eq
  simp
  omega

abbrev home : BitVec 64 := 0x3000
abbrev base : Nat := 0x100000000
abbrev data : Nat := base
abbrev stored := BitVec.ofNat 160 (2^152)
def sample : Dig := List.ofFn fun i : Fin 20 => stored.extractLsb' (8 * i.val) 8
theorem len : sample.length = 20 := List.length_ofFn

def page (i : Nat) : BitVec 8 :=
  if data ≤ i ∧ i < data + 20 then stored.extractLsb' (8 * (i - data)) 8 else
  if 0x4007f0 ≤ i ∧ i < 0x4007f0 + 4 * listing.count then
    let off := i - 0x4007f0
    (listing.words (off / 4)).extractLsb' (8 * (off % 4)) 8
  else 0

def sites : List Nat := (List.range listing.count).map fun i => 0x4007f0 + 4 * i
def mapping := Platform.Linked.mappingFor sites data [1048576]
abbrev args (x : BitVec 64) : SynCore.Input :=
  ⟨page, (((Vector.replicate 31 0).setIfInBounds 0 (BitVec.ofNat 64 data)).setIfInBounds 1 x).setIfInBounds 30 home,
    BitVec.ofNat 64 (base + 64), false, 2#2⟩
abbrev start (x : BitVec 64) : State := @Platform.Linked.state (args x) mapping 0x4007f0#64
abbrev machine := Platform.Linked.outputEnv page sites home base 64

theorem checked : Platform.Linked.valid mapping page sites home = true := by decide +kernel
theorem writable : mapping.outputOK base 64 = true :=
  Platform.Linked.Mapping.output_of_pages (by decide +kernel)
theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ base ∨ base + 64 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
theorem placed : Claim.Loaded accessPlan machine [code] :=
  OpenDoor.digits.loaded (Platform.Linked.links (bytes := page) (sites := sites)
    (pc := Layout.pc code.pc code.text) (words := listing.words) (count := listing.count)
    (ret := home) (by decide +kernel))
variable (x : BitVec 64)
theorem entered : At machine (Layout.pc code.pc code.text 0) (start x) := by
  rw [show Layout.pc code.pc code.text 0 = BitVec.ofNat 64 0x4007f0 by decide +kernel]
  exact Platform.Linked.initialAt (d := args x) (m := mapping) (i := 0x4007f0) rfl checked (by decide +kernel)
theorem link : (start x).regs.gpr[30] = machine.ret := rfl
theorem stopLow : machine.ret.toNat < 2^55 := by show home.toNat < 2^55; decide
theorem sp : (start x).regs.SP_EL0 = BitVec.ofNat 64 (base + 64) := rfl
theorem stack : StackGiven 32 machine (start x) := by
  have whole : ByteBudget machine (start x) ((start x).regs.SP_EL0 - BitVec.ofNat 64 64) 64 :=
    Platform.Linked.byteBudget (d := args x) 0x4007f0#64 writable base 64 (by decide)
      (by decide) (by decide +kernel) (sp x)
  have last := whole.slice 2 32 (by decide)
  rw [sp] at last
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [below, sp]; exact last
  all_goals rw [sp]; decide

theorem ptr : output.place.address (start x) = BitVec.ofNat 64 data := rfl
theorem inputX : Claim.arg 64 (start x) 1 = x := rfl
theorem readAll : ReadOK (start x) (Claim.memory (start x)) (BitVec.ofNat 64 data) 20 stored :=
  Platform.Linked.readElement (d := args x) mapping 0x4007f0#64 data 20 stored rfl
    (by decide +kernel) (by
      intro j
      change page (data + j.val) = _
      unfold page
      rw [ite_eq_left (by omega : data ≤ data + j.val ∧ data + j.val < data + 20), Nat.add_sub_cancel_left])

theorem grant : Access.WriteGrant machine (start x) (BitVec.ofNat 64 data) 20 := by
  have whole := Platform.Linked.Mapping.outputWindow (d := args x) (bytes := page) (sites := sites)
    (ret := home) 0x4007f0#64 writable data 20 (by decide) (by decide)
  refine ⟨⟨whole.access.low, whole.normal⟩, fun j hj => ?_, whole.inW⟩
  rw [← BitVec.ofNat_add]
  exact (Platform.Linked.Mapping.outputWindow (d := args x) (bytes := page) (sites := sites)
    (ret := home) 0x4007f0#64 writable (base+j) 1 (by omega) (by omega)).access

theorem supplied : ArrayGiven output machine (start x) sample := by
  have rd := readAll x
  refine ⟨len, ?_, ?_, fun _ => ⟨?_, ?_⟩, fun _ => ?_⟩
  · rw [ptr, len]; decide
  · rw [ptr]; decide
  · rw [ptr, len]
    exact ⟨⟨rd.low, rd.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, rd.bytes j hj⟩⟩
  · rw [ptr]
    intro i hi
    have lt : i < 20 := by rwa [len] at hi
    rw [List.getElem?_eq_getElem hi, Option.getD_some]
    simp only [sample, List.getElem_ofFn]
    have lane := Versions.wordView.lane (Versions.wordView.ofReadOK rd) i 1 (by omega)
    change Versions.wordView _ (_ + BitVec.ofNat 64 (1 * i)) 1 _
    rw [Nat.one_mul]
    exact lane
  · rw [ptr, len]
    exact grant x

theorem apart : ApartAll [] (allAreas (start x) sample) := by
  intro i j hi hj lt
  have small : j < 2 := hj
  obtain rfl : i = 0 := by omega
  obtain rfl : j = 1 := by omega
  refine Or.inr (Or.inl ?_)
  change Versions.Apart (below (start x) 32) 32 (output.place.address (start x)) (1 * sample.length)
  rw [below, sp, ptr, len]
  intro i hi
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, data, base]
  omega

theorem valid : ∀ w ∈ ([⟨1, 0, 64, []⟩] : List RegBits), w.ok (start x).regs.gpr := by
  intro w hw
  obtain rfl := List.mem_singleton.mp hw
  exact .inl rfl

/-- What the certificate `result` says about this call. -/
theorem worksHere :
    ∃ n t, Run machine n (start x) t ∧ Recorded accessPlan machine (scope (start x) sample) n (start x) t ∧
      t.regs._PC = machine.ret ∧ Done (start x) sample (lowFirst 20 x) t := by
  obtain ⟨n, t, r, log, pc, g, V, snap, pres, val, _, rest, _, ⟨long, words⟩, _⟩ := result accessPlan machine (start x) placed safe (Platform.Linked.det checked) (entered x)
    (valid x) () trivial (sample, ()) ⟨supplied x, trivial⟩ trivial (fun _ => stack x) (apart x) stopLow (link x)
  have done : Done (start x) sample (lowFirst 20 (Claim.arg 64 (start x) 1)) t := ⟨g, V, snap, pres, val, rest, ⟨long, words⟩⟩
  rw [inputX] at done
  exact ⟨n, t, r, log, pc, done⟩

theorem runs : ∃ n t, Run machine n (start 83) t ∧
    Recorded accessPlan machine (scope (start 83) sample) n (start 83) t ∧
    t.regs._PC = machine.ret ∧ t.regs.gpr[0] = 3#64 ∧
    ∃ V, atState (start 83) t.regs.gpr (start 83).regs.SP_EL0 none V t ∧
      ArrayHolds (start 83) output V sample.length ([49#8, 50#8, 51#8] ++ sample.drop 3) := by
  obtain ⟨n, t, r, log, pc, g, V, snap, _, val, _, out⟩ := worksHere 83
  have ds : lowFirst 20 83 = [51#8, 50#8, 49#8] := by decide +kernel
  rw [ds] at val out
  refine ⟨n, t, r, log, pc, ?_, V, ?_, out⟩
  · rw [snap.2.1]; exact val
  · rw [snap.2.1]; exact snap

theorem can_hold : ¬ ∀ (plan : AccessPlan) (E : Env) (s : State), Claim.Called code [] plan E s <|
    (∀ w ∈ ([⟨1, 0, 64, []⟩] : List RegBits), w.ok s.regs.gpr) → ∀ xs, All E s [] xs →
    ∀ ys, Supply E s [output] ys → True → (32 ≠ 0 → StackGiven 32 E s) →
    ApartAll [] (⟨true, below s 32, 32⟩ :: (areas s [] xs ++ arrayAreas s [output] ys)) →
    E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret → False :=
  fun bad => bad accessPlan machine (start 83) placed safe (Platform.Linked.det checked) (entered 83)
    (valid 83) () trivial (sample, ()) ⟨supplied 83, trivial⟩ trivial (fun _ => stack 83)
    (apart 83) stopLow (link 83)

end OpenDoor.digits.Example
end
