/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OpenDoor.bigger.Proof
public import CertiFFI.Card.Entry.CallSafety.PlatformEntry
import IsaWitness.Base.Tools.InputDecide

/-! A caller loads d0 and d1 before the three instructions of `bigger`.
The entry state has FPCR = 0. The comparison can change FPSR.
With 3.0 and 2.0 as inputs the call returns one. -/
@[expose] public noncomputable section
namespace OpenDoor.bigger.Example
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl.Forms IsaWitness.Release.Export.FpValue Claim.Memory
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

/-- The caller executes LDP d0, d1, [x0] just before the entry point. -/
def pair : SimdFpPair.LdpOffset.Fields := ⟨1, 0, 1, 0, 0⟩

/-- The first word belongs to the caller and the last three belong to `bigger`. -/
def sites : List Nat := [0x1000082c, 0x10000830, 0x10000834, 0x10000838]

/-- The doubles follow the machine code on the same read-only page. -/
def page (a b : BitVec 64) (i : Nat) : BitVec 8 :=
  if i < 0x10000840 then
    let j := i - 0x1000082c
    let ws : List (BitVec 32) := [0x6d400400, 0x1e612010, 0x1a9fd7e0, 0xd65f03c0]
    (ws[j / 4]?.getD 0).extractLsb' (8 * (j % 4)) 8
  else if i < 0x10000848 then a.extractLsb' (8 * (i - 0x10000840)) 8
  else b.extractLsb' (8 * (i - 0x10000848)) 8

/-- The page is mapped for code and data reads. -/
def mapping := Platform.Linked.mapping sites 0x10000840

/-- The caller expects to regain control at this address. -/
abbrev stopPC : BitVec 64 := 0x3000

/-- x0 points to the input pair and x30 holds the return address. -/
abbrev args (a b : BitVec 64) : SynCore.Input :=
  ⟨page a b, ((Vector.replicate 31 (0 : BitVec 64)).setIfInBounds 0 0x10000840).setIfInBounds 30 stopPC,
    0x100001000, false, 2#2⟩

/-- This is the state before the caller loads the arguments. -/
abbrev caller (a b : BitVec 64) : State := @Platform.Linked.state (args a b) mapping 0x1000082c

/-- The code image admits no data writes. -/
def machine (a b : BitVec 64) : Env := Platform.Linked.imageEnv (page a b) sites stopPC

variable (a b : BitVec 64)

theorem instruction (i : Nat) (hi : i + 3 < 0x10000840) :
    Platform.Linked.wordAt (page a b) i = Platform.Linked.wordAt (page 0 0) i := by
  unfold Platform.Linked.wordAt page
  simp only [ite_eq_left hi, ite_eq_left (show i+2 < 0x10000840 by omega),
    ite_eq_left (show i+1 < 0x10000840 by omega), ite_eq_left (show i < 0x10000840 by omega)]

theorem checked : Platform.Linked.valid mapping (page a b) sites stopPC = true := by
  simp only [Platform.Linked.valid, sites, List.all_cons, List.all_nil,
    instruction a b 0x1000082c (by decide), instruction a b 0x10000830 (by decide),
    instruction a b 0x10000834 (by decide), instruction a b 0x10000838 (by decide)]
  decide +kernel

theorem placed : Claim.Loaded accessPlan (machine a b) [code] := by
  apply OpenDoor.bigger.loaded
  apply Platform.Linked.links (bytes := page a b) (sites := sites) (pc := Layout.pc code.pc listing)
    (words := listing.words) (count := listing.count) (ret := stopPC)
  rw [Platform.Linked.linked, show List.range listing.count = [0, 1, 2] by decide +kernel]
  simp only [List.all_cons, List.all_nil,
    instruction a b (Layout.pc code.pc listing 0).toNat (by decide +kernel),
    instruction a b (Layout.pc code.pc listing 1).toNat (by decide +kernel),
    instruction a b (Layout.pc code.pc listing 2).toNat (by decide +kernel)]
  decide +kernel

theorem enabled : Simd.Enabled (caller a b) := by
  constructor
  · intro h
    have on : SimdAccess.hostAt (caller a b).regs = true := by input_decide
    exact absurd h (by rw [on]; decide)
  · intro _ _; input_decide
  · intro _ h
    have on : SimdAccess.el2TrapUsesFpen (caller a b).regs = true := by input_decide
    exact absurd h (by rw [on]; decide)
  · input_decide
  · intro h; change false = true at h; cases h

/-- Every hypothesis about the call and the two register values holds in this state. -/
structure Prepared (s : State) : Prop where
  loadedPair : Simd.Run (machine a b) 1 (caller a b) s
  entered : At (machine a b) (Layout.pc code.pc listing 0) s
  enabled : Simd.Enabled s
  fp : s.regs.FPCR = 0#64
  aligned : s.regs.SP_EL0 = 0x100001000#64
  link : s.regs.gpr[30] = stopPC
  first : readDouble (Simd.bank s) 0 = a
  second : readDouble (Simd.bank s) 1 = b

/-- The load in the caller produces a state ready for the function. -/
theorem prepare : ∃ s, Prepared a b s := by
  have check := checked a b
  let u := caller a b
  let x : Simd.Snap := ⟨initial u, Simd.bank u⟩
  have cur : At (machine a b) 0x1000082c u :=
    Platform.Linked.initialAt (d := args a b) (m := mapping) (i := 0x1000082c) rfl check (by decide +kernel)
  have site : SimdRecord.Site (fun _ => some (.ldpV pair, 1)) (machine a b) 0x1000082c 0x10000830 (.ldpV pair) :=
    ⟨Platform.Linked.safe check, Platform.Linked.det check, rfl, ⟨0x1000082c, by decide, rfl, by rw [instruction _ _ _ (by decide)]; decide +kernel⟩,
      ⟨_, 0x10000830, by decide, rfl, rfl⟩, rfl, by decide +kernel⟩
  have lo := Platform.Linked.readWord (d := args a b) mapping 0x1000082c 0x10000840 a rfl (by decide +kernel)
    (by intro j; change page a b _ = _; simp [page, show 0x10000840 + j.val < 0x10000848 by omega]; omega)
  have hi := Platform.Linked.readWord (d := args a b) mapping 0x1000082c 0x10000848 b rfl (by decide +kernel)
    (by intro j; change page a b _ = _; simp [page, show ¬ 0x10000848 + j.val < 0x10000840 by omega]; omega)
  have load := SimdRecord.ldpV (s := u) (scope := fun _ => True) pair site x (sz := .double) (off := 0)
    rfl rfl rfl (by decide +kernel) rfl (fun h => absurd h (by decide))
    a b ⟨by change (0x10000840#64).toNat + 16 ≤ 2^55; decide, Nat.mod_one _, fun _ _ => trivial⟩ lo hi
  obtain ⟨s, log, entered, post⟩ := load u cur ⟨startSnap u, rfl, enabled a b⟩
  refine ⟨s, log.run, entered, post.2.2, log.run.extra.1.trans rfl, post.1.2.2.1, ?_, ?_, ?_⟩
  · rw [post.1.2.1]; rfl
  · rw [post.2.1]
    change (a.zeroExtend 128).extractLsb' 0 64 = a
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi, show i < 128 by omega]
  · rw [post.2.1]
    change (b.zeroExtend 128).extractLsb' 0 64 = b
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi, show i < 128 by omega]

/-- Use the state reached by the caller's load as the start of the three steps. -/
def entryState : State := Classical.choose (prepare a b)

theorem ready : Prepared a b (entryState a b) := Classical.choose_spec (prepare a b)

/-- Only the empty stack area occurs, so there are no two distinct areas to check. -/
theorem apart (s : State) {meet : List (Nat × Nat × Meet)} : ApartAll meet [(⟨true, below s 0, 0⟩ : Area)] := by
  intro i j hi hj lt
  have : j < 1 := hj
  omega

/-- The caller has loaded the bit patterns for 3.0 and 2.0. -/
abbrev start := entryState 0x4008000000000000 0x4000000000000000

/-- Use the same code and data as the caller. -/
abbrev env := machine 0x4008000000000000 0x4000000000000000

/-- The input to `bigger` has 3.0 in d0, 2.0 in d1 and FPCR cleared. -/
theorem inputs : readDouble (Simd.bank start) 0 = 0x4008000000000000 ∧
    readDouble (Simd.bank start) 1 = 0x4000000000000000 ∧ start.regs.FPCR = 0#64 :=
  ⟨(ready _ _).first, (ready _ _).second, (ready _ _).fp⟩

/-- A prepared call meets the vector claim with an aligned stack and no data arguments. -/
theorem satisfiable : SatisfiableVector code [] [] [] [] [] allowed (fun _ _ _ => 0) 0 := by
  have h := ready 0x4008000000000000 0x4000000000000000
  refine ⟨accessPlan, env, start, (), (), ?_⟩
  intro n data
  refine ⟨h.enabled, placed _ _, Platform.Linked.safe (checked _ _), Platform.Linked.det (checked _ _),
    h.entered, by show stopPC.toNat < 2^55; decide, h.link, (fun _ hx => nomatch hx), trivial, trivial,
    h.fp, ?_, (fun no => absurd rfl no), rfl, (fun _ hx => False.elim (List.not_mem_nil hx)), apart start, apart start,
    (fun _ hx => False.elim (List.not_mem_nil hx)), by show 0 < 2^32; decide, trivial⟩
  rw [show start.regs.SP_EL0 = 0x100001000#64 from h.aligned]
  decide

/-- The three instructions return the value of the comparison in w0. -/
theorem runs_of {s : State} (h : Prepared a b s) :
    ∃ t, Simd.Run (machine a b) 3 s t ∧ t.regs._PC = stopPC ∧
      Claim.reg 32 t.regs.gpr 0 = if greater a b then 1#32 else 0#32 := by
  obtain ⟨n, t, count, log, stop, _, _, g, _, last, _, answer, _⟩ :=
    result accessPlan (machine a b) s (placed a b) (Platform.Linked.safe (checked a b))
      (Platform.Linked.det (checked a b)) h.entered (fun _ h => nomatch h) () trivial () trivial
      h.fp (fun no => absurd rfl no) (apart s) h.enabled (by show stopPC.toNat < 2^55; decide) h.link
  obtain rfl : n = 3 := count 3 rfl
  refine ⟨t, log.run, stop, ?_⟩
  rw [last.2.1, ← h.first, ← h.second]
  exact answer

/-- The call on 3.0 and 2.0 returns one in w0 after three instructions. -/
theorem runs : ∃ t, Simd.Run env 3 start t ∧ t.regs._PC = stopPC ∧ Claim.reg 32 t.regs.gpr 0 = 1#32 := by
  have h := runs_of 0x4008000000000000 0x4000000000000000 (ready _ _)
  rw [ite_eq_left (show greater 0x4008000000000000 0x4000000000000000 = true by decide +kernel)] at h
  exact h

/-- The call on 3.0 and 2.0 meets every premise of `result` at once. -/
theorem can_hold : ¬ ∀ (plan : AccessPlan) (E : Env) (s : State), Claim.Called code [] plan E s <|
    (∀ w ∈ ([] : List RegBits), w.ok s.regs.gpr) → ∀ xs : Ins [], All E s [] xs → ∀ ys : Rows [], Supply E s [] ys →
    allowed s xs ys → (0 ≠ 0 → StackGiven 0 E s) →
    ApartAll [] (⟨true, below s 0, 0⟩ :: (areas s [] xs ++ arrayAreas s [] ys)) →
    Simd.Enabled s → E.ret.toNat < 2^55 → s.regs.gpr[30] = E.ret → False := by
  intro bad
  have h := ready 0x4008000000000000 0x4000000000000000
  exact bad accessPlan env start (placed _ _) (Platform.Linked.safe (checked _ _)) (Platform.Linked.det (checked _ _))
    h.entered (fun _ hx => nomatch hx) () trivial () trivial h.fp (fun no => absurd rfl no) (apart start)
    h.enabled (by show stopPC.toNat < 2^55; decide) h.link

end OpenDoor.bigger.Example
end

#print axioms OpenDoor.bigger.Example.satisfiable
#print axioms OpenDoor.bigger.Example.runs
#print axioms OpenDoor.bigger.Example.can_hold
