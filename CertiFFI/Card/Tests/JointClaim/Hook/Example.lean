/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.Hook.Proof
import CertiFFI.Card.Entry.CallSafety.JointClaimLand
import CertiFFI.Card.Entry.CallSafety.JointVectorJump
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
import CertiFFI.Card.Entry.CallSafety.PlatformPages

/-! One example at base 0x80000000. The variable contains 0x80030000.
The instruction there is RET, which implements the identity on w0. -/
noncomputable section
namespace CertiFFI.Card.Tests.Hook
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Release.Export.KitMem (InFootX Untagged)
open CertiFFI.Card.Interrupt (SpanAt)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
section
variable {own : Own}
variable {E : Env} {s v t : State} {pc : BitVec 64}

theorem retAll {h : History} {c : Library.Contract} {n : Nat}
    (way : Library.Way (Library.Until E v) 1 v t) (back : Library.Back c E n v t) :
    Behaves .quiet false .call c E n v own h := by
  have ret : Library.Returned v.regs.gpr[30] v.regs.SP_EL0 t := ⟨back.ready.1, back.sp⟩
  refine ⟨⟨t, .none, ⟨ret, 1, way⟩, rfl⟩, ?_⟩
  rintro d _ ⟨⟨home, k, other⟩, _⟩
  obtain ⟨_,_,_,p,_,a⟩ := way 0 (OSWitness.Standard.v1QuietK 0 0)
  obtain ⟨_,_,_,q,_,b⟩ := other 0 (OSWitness.Standard.v1QuietK 0 0)
  obtain rfl := (Library.first_unique p q a b (.inl ret) (.inl home)).1
  exact ⟨back,nofun⟩

theorem leaf {h : History} {base : BitVec 64}
    (good : E.Safe) (det : CodeDet E.code) (code : E.code pc retX30Word)
    (here : At E pc v) (resume : ∃ w, E.code v.regs.gpr[30] w) (ne : pc ≠ v.regs.gpr[30]) :
    Behaves .quiet false .call (callback.contract (model id) header.caller base own h) E 512 v own h := by
  have row : Return.RetRow (fun _ => some (.ret ⟨30⟩,1)) E pc := ⟨code, 1, rfl⟩
  obtain ⟨t,moved,ready,snap,log⟩ := Return.internal (scope := fun _ => False) good det row resume here (startSnap v) rfl
  refine retAll (retWay moved (fun bad => ne (here.1.symm.trans bad)))
    ⟨ready, snap.1, snap.2.2.1, ?_, low_run moved, fun q hq _ _ => snap.2.2.2.2 q hq, ?_⟩
  · intro j hj _ _
    rw [snap.2.1]; rfl
  · refine ⟨⟨nofun, ?_⟩, nofun, trivial⟩
    intro _ m _
    refine ⟨_, rfl, ?_, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    rw [snap.2.1]
    rfl

theorem realPointer {base : BitVec 64} (steady : own.Steady) (good : E.Safe) (det : CodeDet E.code)
    (codeAt : E.code (target base s) retX30Word)
    (sep : Through.Apart (target base s) [code base])
    (ne : (target base s) ≠ base + BitVec.ofNat 64 0x230 + 4#64)
    (page : el0FetchGuarded? (seeReset s) (target base s) = some false) :
    callback.Holds (model id) header.caller base own E s [code base] [callback.far base own s]
      (header.scope (areas base s) []) 0 := by
  intro _
  refine ⟨⟨_,codeAt⟩,fun _ => sep,?_⟩
  intro how d hd h v came due _ _
  cases how with
  | inner => cases hd
  | last => cases hd
  | call =>
    obtain rfl := List.mem_singleton.mp hd
    obtain ⟨u, _, here, step, walk⟩ := came
    have c : Through.Calls E (target base s) u v := step
    have w : Walks (seeReset s) (seeReset v) := walk
    have lr : v.regs.gpr[30] = base + BitVec.ofNat 64 0x230 + 4#64 := by rw [c.link,here.1]
    refine ⟨leaf good det codeAt (c.there.at_ (w.unguarded page)) due.home (by rw [lr]; exact ne),?_⟩
    exact fun _ _ _ => ⟨steady _ _, trivial⟩
end

namespace Example
open Platform.Linked Steps.run OSWitness.Machine
/-! ## The machine -/
abbrev base : BitVec 64 := 0x80000000#64
abbrev home : BitVec 64 := 0x5000#64
abbrev dataAt : Nat := 0x100000000
def page (i : Nat) : BitVec 8 :=
  if 0x80000220 ≤ i ∧ i < 0x80000240 then (listing.words ((i - 0x80000220) / 4)).extractLsb' (8 * ((i - 0x80000220) % 4)) 8 else
  if 0x80030000 ≤ i ∧ i < 0x80030004 then (0xd65f03c0#32).extractLsb' (8 * (i - 0x80030000)) 8 else
  if i = 0x80020002 then 3 else if i = 0x80020003 then 0x80 else 0
def sites : List Nat := (List.range 8).map (0x80000220 + 4 * ·) ++ [0x80030000]
def pages : Mapping := mappingFor sites dataAt [0x100000, 0x100001, 0x80020]
abbrev machine : Env := outputEnv page sites home dataAt 0x1300
abbrev args : SynCore.Input := ⟨page, ((Vector.replicate 31 0).setIfInBounds 0 7).setIfInBounds 30 home, 0x100001300, false, 0#2⟩
abbrev first : State := @Platform.Linked.state args pages 0x80000220#64
theorem checked : valid pages page sites home = true := by decide +kernel
theorem window : pages.outputOK dataAt 0x1300 = true := Mapping.output_of_pages (by decide +kernel)
theorem safe : machine.Safe := by
  apply outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ dataAt ∨ dataAt + 0x1300 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
theorem loaded_ : Steps.run.Loaded (image base) (accessPlan base) machine :=
  CertiFFI.Card.Tests.Hook.loaded (by decide) (by decide) (links (bytes := page) (sites := sites) (pc := Layout.pc (code base).pc listing) (words := listing.words) (count := listing.count) (ret := home) (by decide +kernel))
theorem entered : At machine (Layout.pc (code base).pc (code base).text 0) first := by
  have entry : Layout.pc (code base).pc (code base).text 0 = BitVec.ofNat 64 0x80000220 := by decide +kernel
  rw [entry]
  exact initialAt (d := args) (m := pages) (i := 0x80000220) rfl checked (by decide +kernel)
theorem sp : first.regs.SP_EL0 = 0x100001300#64 := rfl
theorem link : first.regs.gpr[30] = machine.ret := by decide +kernel
theorem below_ : below first 528 = 0x1000010f0#64 := by rw [below, sp]; decide
theorem budget : ByteBudget machine first 0x100000000 0x1300 :=
  byteBudget (d := args) 0x80000220#64 window 0x100000000 0x1300 (by decide) (by decide) (by decide +kernel) rfl
theorem stack : StackGiven 528 machine first := by
  have last := budget.slice 271 528 (by decide)
  exact ⟨by rw [below_]; exact last, by rw [sp]; decide, by rw [sp]; decide, by rw [sp]; decide⟩

/-! ## The variable -/
theorem value_ : ReadOK first (memory first) (BitVec.ofNat 64 0x80020000) 8 0x80030000#64 :=
  readElement (d := args) pages 0x80000220#64 0x80020000 8 0x80030000#64 rfl (by decide +kernel) (by decide +kernel)
theorem hook_ : hook.start base = BitVec.ofNat 64 0x80020000 := by decide
theorem view : Versions.wordView (memory first) (hook.start base + BitVec.ofNat 64 0) 8 0x80030000#64 := by
  rw [hook_, BitVec.add_zero]; exact value_.bytes
def held : header.Held := ⟨(), (), ((#v[0x80030000#64], ()), ()), (), (), (), ()⟩
theorem given : VariableGiven base hook machine first held.vars.1 := by
  refine ⟨by rw [hook_]; decide, by decide, ⟨?_, Memory.Holds.field view trivial⟩, nofun⟩
  rw [hook_]
  exact ⟨⟨value_.low, value_.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, value_.bytes j hj⟩⟩
theorem aim : target base first = 0x80030000#64 := by
  have v := view
  rw [BitVec.add_zero] at v
  exact number_of_view v
theorem there : (∃ i, machine.code (target base first) i) ∧ Through.Apart (target base first) [code base] := by
  rw [aim]
  refine ⟨⟨0xd65f03c0#32, 0x80030000, by decide +kernel, rfl, by decide +kernel⟩, ?_⟩
  intro f mf; cases List.mem_singleton.mp mf; decide +kernel
theorem distinct : header.Distinct base first := List.pairwise_singleton _ _

/-! ## The areas -/
abbrev regions : List Memory.Area := [⟨true, 0x1000010f0#64, 528⟩, ⟨false, 0x80020000#64, 8⟩]
theorem areas_ : header.allAreas base first () 528 held = regions := by
  show [(⟨true, below first 528, 528⟩ : Memory.Area), ⟨false, hook.start base, 8⟩] = _
  rw [below_, hook_]
theorem apart : Versions.Apart 0x1000010f0#64 528 0x80020000#64 8 := by
  intro i hi
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega
theorem apartAll (w : Bool) (meet : List (Nat × Nat × Meet)) : ApartAll meet [⟨true, 0x1000010f0#64, 528⟩, ⟨w, 0x80020000#64, 8⟩] := by
  intro i j hi hj lt
  have hj2 : j < 2 := hj
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
  exact .inr (.inl apart)


/-! The library may use the first 64 bytes of the output window. -/
def pool (q : BitVec 64) : Prop := Claim.bytes 0x100000000#64 64 q
def begin_ : Own where
  bytes := fun _ => pool
  errno := 0x100000000#64
  given := fun _ _ _ => False
  whole := pool
  comes := fun _ _ _ _ => False
theorem lies {a n : Nat} {q : BitVec 64} (small : a + n < 2^64) : Claim.bytes (BitVec.ofNat 64 a) n q → a ≤ q.toNat ∧ q.toNat < a + n := by
  rintro ⟨i, hi, rfl⟩
  rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

theorem steady : begin_.Steady := fun _ _ => ⟨fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩
theorem starts : begin_.Starts [] := fun _ => Iff.rfl
theorem away : AwayFrom begin_ (areas base first) := by
  change AwayFrom begin_ (header.allAreas base first () 528 held)
  rw [areas_]
  intro a mem q i w
  have := lies (a := 0x100000000) (n := 64) (by decide) w
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · have := lies (a := 0x1000010f0) (n := 528) (by decide) i; omega
  · have := lies (a := 0x80020000) (n := 8) (by decide) i; omega

theorem openPage : el0FetchGuarded? (seeReset first) (target base first) = some false := by
  rw [aim]
  unfold first
  rw [Mapping.reset (d := args)]
  exact (Mapping.byteOfRange (show pages.rangeOK 0x80030000 4 = true by decide +kernel) 0 (by decide)).unguarded (d := args) 0x80000220

theorem ptr : callback.Holds (model id) header.caller base begin_ machine first [code base]
    (calls base first begin_) (header.scope (areas base first) []) 0 := by
  refine realPointer steady safe (det checked) ?_ there.2 ?_ openPage
  · rw [aim]; exact ⟨0x80030000, by decide +kernel, rfl, by decide +kernel⟩
  · rw [aim]; decide +kernel

theorem sep : ApartAll [] (areas base first) := by
  change ApartAll [] (header.allAreas base first () 528 held)
  rw [areas_]
  exact apartAll _ _

/-- Run the first four instructions and the BLR. The call meets the
contract's premises for any choice of model. -/
theorem used (f : Choice) :
    ∃ v, Comes .quiet (calls base first begin_) begin_ machine first callback.entry .call
        (base + BitVec.ofNat 64 0x230) (target base first) [] v ∧
      Owed machine first callback.entry .call (target base first) 512 v ∧
      (contract f base begin_).Owes 512 machine v := by
  obtain ⟨eq, path⟩ := enter (m := held) loaded_ safe (det checked) (by decide) (by decide) stack given sep
  obtain ⟨u, moved, cursor, snap, _⟩ := path first entered (startSnap first)
  have row := callSite loaded_ stack eq
  obtain ⟨v, jump, walk, regs, height, mem⟩ :=
    Through.stepBlr safe (det checked) row.code there.1 row.hrn row.reg cursor snap
  have e : Through.Came machine (target base first) (site (image base) 4) first (before base first held) v :=
    ⟨jump.there, walk, regs, height, mem⟩
  have pc4 : site (image base) 4 = base + BitVec.ofNat 64 0x230 := site_ base 4
  have clear : Clear begin_ first := fun q hit => away _ List.mem_cons_self q hit
  have passed : Passed (calls base first begin_) machine first [] u :=
    Passed.way .start rfl (Library.quiet moved)
  refine ⟨v, ⟨u, passed, pc4 ▸ cursor, jump, walk⟩, ⟨jump.there, ?_, ?_, ?_⟩,
    owes f clear (height.trans (stack_at base first held))⟩
  · have k : ∃ w, machine.code (site (image base) 4 + 4#64) w := row.resume
    rwa [← e.link] at k
  · rw [height]; exact row.stack.carry walk
  · rw [height]; exact row.level

theorem call {full : Bool} {used_ : Option Nat} (which : used_ = none ∨ used_ = some 0) :
    Joint.Example header .anywhere full used_ none (models id) allowed (fun _ _ => 528) 528 (value id) := by
  refine ⟨base, accessPlan base, machine, first, begin_, (), held, ⟨by decide, by decide⟩, loaded_, safe, det checked, entered, by decide, link,
    ⟨[], .returns ⟨8#32, (), left, []⟩, fun _ => rfl, rfl, trivial⟩, nofun, nofun, nofun, ⟨fun _ => ptr, trivial⟩, ?_, ?_,
    ⟨nofun, nofun, trivial, trivial, fun w mem => .inl (by rw [List.mem_singleton.mp mem]), trivial, trivial, trivial, ⟨given, trivial⟩, trivial, trivial, trivial⟩,
    show (0x80030000#64 : BitVec 64) ≠ 0#64 by decide, by rw [sp]; decide, fun _ => stack, rfl, ?_, fun _ => ?_, nofun, ?_,
    fun _ => ⟨fun _ => steady, starts⟩, fun _ => ⟨away, fun i hi => ⟨i, by omega, rfl⟩⟩, nofun,
    fun _ => ⟨nofun, ⟨nofun, by decide, trivial⟩, trivial, trivial, nofun⟩, nofun, distinct⟩
  · intro k e
    rcases which with rfl | rfl
    · cases e
    · cases e
      obtain ⟨v, came, owed, due⟩ := used id
      exact ⟨.call, 0x230, List.mem_singleton_self _, [], v, came, owed, due, nofun⟩
  · intro a mem no
    cases List.mem_singleton.mp mem; cases no
  · rw [areas_]; exact apartAll _ _
  · unfold Header.Small; decide +kernel
  · show ApartAll (oneRoot [] []) [(⟨true, below first 528, 528⟩ : Memory.Area), ⟨true, hook.start base, 8⟩]
    rw [below_, hook_]; exact apartAll _ _

end Example

theorem fair (f : Choice) : (Says.described desc).Fair (model f) := by
  refine ⟨nofun, fun _ _ _ => ⟨⟨_, rfl⟩, fun _ _ => ⟨trivial, trivial, trivial⟩⟩, ?_⟩
  intro a b m m' same _ _ _ _ _ _
  have eq : (a.x 0).extractLsb' 0 32 = (b.x 0).extractLsb' 0 32 :=
    same.1 _ (List.mem_singleton_self _)
  exact ⟨by unfold model; rw [eq], rfl⟩

theorem possible (f : Choice) : (Says.described desc).Possible 512 header.library (model f) := by
  obtain ⟨v, _, _, owes⟩ := Example.used f
  exact ⟨Example.base, Example.begin_, [], Example.machine, v, ⟨by decide, by decide⟩, owes.1⟩

theorem places (base : BitVec 64) (page : base.toNat % 4096 = 0) (low : base.toNat < 2^54) : MemoryOutside header base ∧ AssumedOutside header base ∧ PlacesInside header base := by
  refine ⟨⟨nofun, ?_⟩, ?_, ?_⟩
  · intro v mv f mf
    cases List.mem_singleton.mp mv
    cases List.mem_singleton.mp mf
    right
    show (Layout.pc (base + 0x220#64) listing 0).toNat + 4 * 8 ≤ (base + 0x20000#64).toNat
    rw [pc_shift, show Layout.pc 0x220#64 listing 0 = 0x220#64 from by decide +kernel, BitVec.toNat_add, BitVec.toNat_add]
    show (base.toNat + 0x220) % 2^64 + 4 * 8 ≤ (base.toNat + 0x20000) % 2^64
    omega
  · intro a mem d no
    cases List.mem_singleton.mp mem; cases no
  · intro a mem d place
    cases List.mem_singleton.mp mem; cases List.mem_singleton.mp place
    exact ⟨code base, List.mem_cons_self, 4, (by show 5 < 8; decide), (site_ base 4).symm⟩

/-- Conditional on the described callback, run returns its result plus one modulo 2^32. -/
theorem result : CertifiedJoint header (Choice := Choice) .anywhere .back models [] [] allowed (fun _ _ => 528) 528 none value where
  sound := header_sound
  settled := nofun
  fair f := ⟨⟨fair f, possible f⟩, trivial⟩
  outside := places
  aligned _ _ _ := (by decide +kernel : alignedIn header.coded header.arrays (code 0) [] = true)
  byArguments := by decide +kernel
  dataAligned := by decide +kernel
  bounded _ _ _ _ _ _ _ _ := ⟨Nat.le_refl _, rfl⟩
  told := rfl
  shiftsTold := by decide +kernel
  returns := ⟨id, Example.call (.inl rfl)⟩
  leaves i := i.elim0
  pointers k a some_ _ := by
    match k, some_ with
    | 0, _ => exact ⟨id, none, Example.call (.inr rfl)⟩
  works := works

theorem Example.can_hold : ∃ f : Choice, Joint.Example header .anywhere true none none
    (models f) allowed (fun _ _ => 528) 528 (value f) := result.returns

theorem Example.runs : CertifiedJoint header (Choice := Choice) .anywhere .back models [] []
    allowed (fun _ _ => 528) 528 none value := result
end CertiFFI.Card.Tests.Hook
end
