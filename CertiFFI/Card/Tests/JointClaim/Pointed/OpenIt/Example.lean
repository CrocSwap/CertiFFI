/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.Pointed.OpenIt.Proof
import CertiFFI.Card.Entry.CallSafety.PlatformPages
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformOutput
import CertiFFI.Card.Entry.CallSafety.PlatformVectorEntry
noncomputable section
namespace CertiFFI.Card.Tests.Pointed.OpenIt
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
variable {E : Env} {s v t : State} {pc : BitVec 64}

def own : Own := { bytes := fun _ => IsaWitness.Release.Export.KitMem.InFootX 0x1000#64 4, errno := 0x1000#64, given := fun _ _ _ => False, comes := fun _ _ _ _ => False, whole := IsaWitness.Release.Export.KitMem.InFootX 0x1000#64 4 }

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
    Behaves .quiet false .call (one.contract model header.caller base own h) E 512 v own h := by
  have row : Return.RetRow (fun _ => some (.ret ⟨30⟩,1)) E pc := ⟨code, 1, rfl⟩
  obtain ⟨t,moved,ready,snap,log⟩ := Return.internal (scope := fun _ => False) good det row resume here (startSnap v) rfl
  refine retAll (retWay moved (fun bad => ne (here.1.symm.trans bad)))
    ⟨ready, snap.1, snap.2.2.1, ?_, low_run moved, fun q hq _ _ => snap.2.2.2.2 q hq, ?_⟩
  · intro j hj _ _
    rw [snap.2.1]; rfl
  · refine ⟨⟨nofun, ?_⟩, nofun, trivial⟩
    · intro E' m found
      exact ⟨⟨t.regs.gpr[0], (), ⟨(),(),(),(),(),()⟩, []⟩, rfl, rfl, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem realPointer0 {base : BitVec 64} (good : E.Safe) (det : CodeDet E.code)
    (codeAt : E.code (one.entry.start base s) retX30Word)
    (sep : Through.Apart (one.entry.start base s) [code base])
    (ne : (one.entry.start base s) ≠ base + BitVec.ofNat 64 0x4b0 + 4#64)
    (page : el0FetchGuarded? (seeReset s) (one.entry.start base s) = some false) :
    one.Holds model header.caller base own E s [code base] (header.fars base own s)
      (header.scope (cells s) []) 0 := by
  intro _
  refine ⟨⟨_,codeAt⟩,fun _ => sep,?_⟩
  intro how d hd h v came due _ _
  cases how with
  | inner => cases hd
  | last => cases hd
  | call =>
    obtain rfl := List.mem_singleton.mp hd
    obtain ⟨u, _, here, step, walk⟩ := came
    have c : Through.Calls E (one.entry.start base s) u v := step
    have w : Walks (seeReset s) (seeReset v) := walk
    have lr : v.regs.gpr[30] = base + BitVec.ofNat 64 0x4b0 + 4#64 := by rw [c.link,here.1]
    refine ⟨leaf good det codeAt (c.there.at_ (w.unguarded page)) due.home (by rw [lr]; exact ne),?_⟩
    exact fun _ _ _ => ⟨⟨fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩, trivial⟩

end
namespace Concrete
open Platform.Linked
abbrev home : BitVec 64 := 0x5000#64
abbrev base : BitVec 64 := 0x100000000#64
def words_ : List (BitVec 32) := (List.range listing.count).map listing.words

def page (i : Nat) : BitVec 8 :=
  if 0x100000494 ≤ i ∧ i < 0x1000004c0 then (words_[(i - 0x100000494) / 4]?.getD 0).extractLsb' (8 * ((i - 0x100000494) % 4)) 8 else
  if 0x100000600 ≤ i ∧ i < 0x100000604 then (0xd65f03c0#32).extractLsb' (8 * (i % 4)) 8 else
  if 0x10001ffe0 ≤ i ∧ i < 0x10001ffe0 + 8 then (0x100040020#64).extractLsb' (8 * (i - 0x10001ffe0)) 8 else
  if 0x100040020 ≤ i ∧ i < 0x100040020 + 8 then (0x100040040#64).extractLsb' (8 * (i - 0x100040020)) 8 else
  if 0x100040040 ≤ i ∧ i < 0x100040040 + 8 then (0x2a#64).extractLsb' (8 * (i - 0x100040040)) 8 else
  if 0x100040048 ≤ i ∧ i < 0x100040048 + 8 then (0x100040060#64).extractLsb' (8 * (i - 0x100040048)) 8 else
  if 0x100040050 ≤ i ∧ i < 0x100040050 + 8 then (0x2c#64).extractLsb' (8 * (i - 0x100040050)) 8 else
  if 0x100040060 ≤ i ∧ i < 0x100040060 + 8 then (0x2a#64).extractLsb' (8 * (i - 0x100040060)) 8 else
  if 0x100040068 ≤ i ∧ i < 0x100040068 + 8 then (0x100000600#64).extractLsb' (8 * (i - 0x100040068)) 8 else
  0
def sites : List Nat := (List.range 11).map (0x100000494 + 4 * ·) ++ [0x100000600]
def mapping : Mapping := mappingFor sites 0x10001ffe0 [1,0x100020,0x100040]
abbrev machine := Platform.Linked.outputEnv page sites home 7664 528
theorem checked : Platform.Linked.valid mapping page sites home = true := by decide +kernel
theorem writable : mapping.outputOK 4096 4096 = true := Platform.Linked.Mapping.output_of_pages (by decide +kernel)
theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ 7664 ∨ 7664 + 528 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
abbrev args : SynCore.Input := ⟨page, ((Vector.replicate 31 0).setIfInBounds 0 0x100040100).setIfInBounds 30 home, 0x2000, false, 0#2⟩
abbrev first : State := @Platform.Linked.state args mapping 0x100000494#64
theorem loaded : Claim.Loaded (CertiFFI.Card.Tests.Pointed.OpenIt.accessPlan base) machine [CertiFFI.Card.Tests.Pointed.OpenIt.code base] :=
  CertiFFI.Card.Tests.Pointed.OpenIt.loaded (by decide) (by decide) (Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc (CertiFFI.Card.Tests.Pointed.OpenIt.code base).pc listing) (words := listing.words) (count := listing.count) (ret := home) (by decide +kernel))
theorem entered : At machine (Layout.pc (CertiFFI.Card.Tests.Pointed.OpenIt.code base).pc (CertiFFI.Card.Tests.Pointed.OpenIt.code base).text 0) first := by
  have entry : Layout.pc (CertiFFI.Card.Tests.Pointed.OpenIt.code base).pc (CertiFFI.Card.Tests.Pointed.OpenIt.code base).text 0 = BitVec.ofNat 64 0x100000494 := by decide +kernel
  rw [entry]
  exact Platform.Linked.initialAt (d := args) (m := mapping) (i := 0x100000494) rfl checked (by decide +kernel)
theorem sp : first.regs.SP_EL0 = 0x2000#64 := rfl
theorem stack : StackGiven 528 machine first := by
  refine ⟨?_, by rw [sp]; decide, by rw [sp]; decide, by rw [sp]; decide⟩
  exact Platform.Linked.byteBudget (d := args) (bytes := page) (sites := sites) (ret := home) 0x100000494#64 writable 7664 528 (by decide) (by decide) (by decide +kernel) rfl

theorem r0_0 : ReadOK first (memory first) 0x10001ffe0#64 8 0x100040020#64 :=
  readElement (d := args) mapping 0x100000494#64 0x10001ffe0 8 0x100040020#64 rfl (by decide +kernel) (by decide +kernel)
theorem addr0 : b0.base first = 0x10001ffe0#64 := by
  decide +kernel
theorem given0 : BlockGiven b0 machine first (#v[0x100040020#64],()) := by
  refine ⟨?_, ?_, ?_, fun _ => ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨?_,trivial⟩, ⟨fun _ _ => .inl rfl,trivial⟩⟩, nofun⟩
  · rw [addr0]; decide
  · rw [addr0]; exact r0_0.low
  · rw [addr0]; decide
  · rw [addr0]; exact r0_0.low
  · rw [addr0]; exact r0_0.normal
  · rw [addr0]
    intro j hj
    exact (congrArg Option.isSome (r0_0.bytes j hj)).trans rfl
  · intro k hk
    have hk : k < 1 := hk
    obtain rfl : k = 0 := by omega
    change Versions.wordView _ (b0.base first + BitVec.ofNat 64 (0 + 8 * 0)) 8 0x100040020#64
    rw [addr0]
    exact r0_0.bytes
theorem r1_0 : ReadOK first (memory first) 0x100040020#64 8 0x100040040#64 :=
  readElement (d := args) mapping 0x100000494#64 0x100040020 8 0x100040040#64 rfl (by decide +kernel) (by decide +kernel)
theorem addr1 : b1.base first = 0x100040020#64 := by
  change (Place.stored b0.place _).address first = _
  conv => lhs; rw [Place.address]
  have e : b0.place.address first = _ := addr0
  rw [e, ite_eq_right (by decide)]
  exact number_of_view r0_0.bytes
theorem given1 : BlockGiven b1 machine first (#v[0x100040040#64],()) := by
  refine ⟨?_, ?_, ?_, fun _ => ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨?_,trivial⟩, ⟨fun _ _ => .inl rfl,trivial⟩⟩, nofun⟩
  · rw [addr1]; decide
  · rw [addr1]; exact r1_0.low
  · rw [addr1]; decide
  · rw [addr1]; exact r1_0.low
  · rw [addr1]; exact r1_0.normal
  · rw [addr1]
    intro j hj
    exact (congrArg Option.isSome (r1_0.bytes j hj)).trans rfl
  · intro k hk
    have hk : k < 1 := hk
    obtain rfl : k = 0 := by omega
    change Versions.wordView _ (b1.base first + BitVec.ofNat 64 (0 + 8 * 0)) 8 0x100040040#64
    rw [addr1]
    exact r1_0.bytes
theorem r2_0 : ReadOK first (memory first) 0x100040040#64 8 0x2a#64 :=
  readElement (d := args) mapping 0x100000494#64 0x100040040 8 0x2a#64 rfl (by decide +kernel) (by decide +kernel)
theorem r2_1 : ReadOK first (memory first) 0x100040048#64 8 0x100040060#64 :=
  readElement (d := args) mapping 0x100000494#64 0x100040048 8 0x100040060#64 rfl (by decide +kernel) (by decide +kernel)
theorem r2_2 : ReadOK first (memory first) 0x100040050#64 8 0x2c#64 :=
  readElement (d := args) mapping 0x100000494#64 0x100040050 8 0x2c#64 rfl (by decide +kernel) (by decide +kernel)
theorem whole2 : ReadOK first (memory first) 0x100040040#64 24 0x2c0000000100040060000000000000002a#192 :=
  readElement (d := args) mapping 0x100000494#64 0x100040040 24 0x2c0000000100040060000000000000002a#192 rfl (by decide +kernel) (by decide +kernel)
theorem addr2 : b2.base first = 0x100040040#64 := by
  change (Place.stored b1.place _).address first = _
  conv => lhs; rw [Place.address]
  have e : b1.place.address first = _ := addr1
  rw [e, ite_eq_right (by decide)]
  exact number_of_view r1_0.bytes
theorem given2 : BlockGiven b2 machine first (#v[0x2a#64],#v[0x100040060#64],#v[0x2c#64],()) := by
  refine ⟨?_, ?_, ?_, fun _ => ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨?_,?_,?_,trivial⟩, ⟨fun _ _ => .inl rfl,fun _ _ => .inl rfl,fun _ _ => .inl rfl,trivial⟩⟩, nofun⟩
  · rw [addr2]; decide
  · rw [addr2]; exact whole2.low
  · rw [addr2]; decide
  · rw [addr2]; exact whole2.low
  · rw [addr2]; exact whole2.normal
  · rw [addr2]
    intro j hj
    exact (congrArg Option.isSome (whole2.bytes j hj)).trans rfl
  · intro k hk
    have hk : k < 1 := hk
    obtain rfl : k = 0 := by omega
    change Versions.wordView _ (b2.base first + BitVec.ofNat 64 (0 + 8 * 0)) 8 0x2a#64
    rw [addr2]
    exact r2_0.bytes
  · intro k hk
    have hk : k < 1 := hk
    obtain rfl : k = 0 := by omega
    change Versions.wordView _ (b2.base first + BitVec.ofNat 64 (8 + 8 * 0)) 8 0x100040060#64
    rw [addr2]
    exact r2_1.bytes
  · intro k hk
    have hk : k < 1 := hk
    obtain rfl : k = 0 := by omega
    change Versions.wordView _ (b2.base first + BitVec.ofNat 64 (16 + 8 * 0)) 8 0x2c#64
    rw [addr2]
    exact r2_2.bytes
theorem r3_0 : ReadOK first (memory first) 0x100040060#64 8 0x2a#64 :=
  readElement (d := args) mapping 0x100000494#64 0x100040060 8 0x2a#64 rfl (by decide +kernel) (by decide +kernel)
theorem r3_1 : ReadOK first (memory first) 0x100040068#64 8 0x100000600#64 :=
  readElement (d := args) mapping 0x100000494#64 0x100040068 8 0x100000600#64 rfl (by decide +kernel) (by decide +kernel)
theorem whole3 : ReadOK first (memory first) 0x100040060#64 16 0x100000600000000000000002a#128 :=
  readElement (d := args) mapping 0x100000494#64 0x100040060 16 0x100000600000000000000002a#128 rfl (by decide +kernel) (by decide +kernel)
theorem addr3 : b3.base first = 0x100040060#64 := by
  change (Place.stored b2.place _).address first = _
  conv => lhs; rw [Place.address]
  have e : b2.place.address first = _ := addr2
  rw [e, ite_eq_right (by decide)]
  exact number_of_view r2_1.bytes
theorem given3 : BlockGiven b3 machine first (#v[0x2a#64],#v[0x100000600#64],()) := by
  refine ⟨?_, ?_, ?_, fun _ => ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨?_,?_,trivial⟩, ⟨fun _ _ => .inl rfl,fun _ _ => .inl rfl,trivial⟩⟩, nofun⟩
  · rw [addr3]; decide
  · rw [addr3]; exact whole3.low
  · rw [addr3]; decide
  · rw [addr3]; exact whole3.low
  · rw [addr3]; exact whole3.normal
  · rw [addr3]
    intro j hj
    exact (congrArg Option.isSome (whole3.bytes j hj)).trans rfl
  · intro k hk
    have hk : k < 1 := hk
    obtain rfl : k = 0 := by omega
    change Versions.wordView _ (b3.base first + BitVec.ofNat 64 (0 + 8 * 0)) 8 0x2a#64
    rw [addr3]
    exact r3_0.bytes
  · intro k hk
    have hk : k < 1 := hk
    obtain rfl : k = 0 := by omega
    change Versions.wordView _ (b3.base first + BitVec.ofNat 64 (8 + 8 * 0)) 8 0x100000600#64
    rw [addr3]
    exact r3_1.bytes
def held : header.Held := ⟨((#v[0x100040020#64],()),(#v[0x100040040#64],()),(#v[0x2a#64],#v[0x100040060#64],#v[0x2c#64],()),(#v[0x2a#64],#v[0x100000600#64],()),()), (), (), (), (), (), ()⟩
def regions : List Area := [⟨false,0x10001ffe0#64,8⟩,⟨false,0x100040020#64,8⟩,⟨false,0x100040040#64,24⟩,⟨false,0x100040060#64,16⟩]
theorem check : ∀ j : Fin regions.length, ∀ k : Fin (regions.get j).size, 528 ≤ ((regions.get j).start + BitVec.ofNat 64 k.val - 7664#64).toNat := by decide +kernel
theorem regions_eq : header.argumentAreas first held = regions := by
  change [⟨false,b0.base first,8⟩,⟨false,b1.base first,8⟩,⟨false,b2.base first,24⟩,⟨false,b3.base first,16⟩] = regions
  rw [addr0,addr1,addr2,addr3]
  rfl
theorem apart (w : Bool) (meet : List (Nat × Nat × Meet)) :
    ApartAll meet (⟨true, below first 528, 528⟩ :: regions.map fun a => {a with written := w}) := by
  have sep : ∀ i j : Fin regions.length, i.val < j.val → ∀ k : Fin regions[j].size,
      regions[i].size ≤ (regions[j].start + BitVec.ofNat 64 k.val - regions[i].start).toNat := by decide +kernel
  intro i j hi hj lt
  refine .inr (.inl ?_)
  cases i with
  | zero =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [List.length_cons, List.length_map, Nat.succ_lt_succ_iff] at hj
      simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_cons_zero]
      exact fun k hk => check ⟨j,hj⟩ ⟨k,hk⟩
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [List.length_cons, List.length_map, Nat.succ_lt_succ_iff] at hi hj lt
      simp only [List.getElem_cons_succ, List.getElem_map]
      exact fun k hk => sep ⟨i,hi⟩ ⟨j,hj⟩ lt ⟨k,hk⟩

theorem inputs (g : Vector (BitVec 64) 31) : ∀ w ∈ header.inputs, w.ok g := by
  intro w hw
  have ok : ∀ w ∈ header.inputs, w.valid = [] := by decide
  exact .inl (ok w hw)


theorem separated (w : Bool) (meet : List (Nat × Nat × Meet)) :
    ApartAll meet (⟨true,below first 528,528⟩ :: [⟨w,b0.base first,8⟩,⟨w,b1.base first,8⟩,⟨w,b2.base first,24⟩,⟨w,b3.base first,16⟩]) := by
  rw [addr0,addr1,addr2,addr3]
  exact apart w meet
theorem supplied : header.given base machine first own () held :=
  ⟨nofun,nofun,trivial,trivial,inputs _,⟨given0,given1,given2,given3,trivial⟩,trivial,trivial,trivial,trivial,trivial,trivial⟩
theorem ok : allowed (header.seen first) held := by unfold allowed; decide +kernel
theorem target0 : one.entry.start base first = 0x100000600#64 := by
    change (Place.stored b3.place _).address first = _
    conv => lhs; rw [Place.address]
    have e : b3.place.address first = _ := addr3
    rw [e, ite_eq_right (by decide)]
    exact number_of_view r3_1.bytes
theorem ptr0 : one.Holds model header.caller base own machine first [CertiFFI.Card.Tests.Pointed.OpenIt.code base] (header.fars base own first) (header.scope (cells first) []) 0 := by
  have eq := target0
  apply realPointer0 safe (Platform.Linked.det checked)
  · rw [eq]
    exact ⟨0x100000600, by decide +kernel, rfl, by decide +kernel⟩
  · rw [eq]
    intro c h
    obtain rfl := List.mem_singleton.mp h
    exact .inr (by decide +kernel)
  · rw [eq]; decide +kernel
  · rw [eq, Mapping.reset (d := args)]
    exact (Mapping.byteOfRange (show mapping.rangeOK 0x100000600 4 = true by decide +kernel) 0 (by decide)).unguarded (d := args) 0x100000494#64
theorem separate : AwayFrom own (cells first) := by
  change AwayFrom own (⟨true, 7664#64, 528⟩ :: header.argumentAreas first held)
  rw [regions_eq]
  intro a m q ⟨j, hj, e⟩ ⟨i, hi, e2⟩
  have eq := congrArg BitVec.toNat (e.symm.trans e2)
  simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq hj <;> omega

theorem used : Used one model base own machine first := by
  have sep : ApartAll [] (cells first) := separated false []
  have steps := walk (base := base) (Done := fun _ _ => Used one model base own machine first) (plan := CertiFFI.Card.Tests.Pointed.OpenIt.accessPlan base)
    (by decide) loaded safe (Platform.Linked.det checked) entered own held supplied ok stack sep (fun _ _ h => h) separate ptr0
    (by decide) (by decide +kernel) (fun _ _ u _ => u)
  obtain ⟨_,_,_,yes⟩ := Sure.way (Rest.start entered (startSnap first) steps rfl)
  exact yes
theorem possible : Says.Possible 512 header.library (.described says) model :=
  ⟨base, Own.none, [], machine, first, ⟨by decide, by decide⟩, (owes (base := base) (own := Own.none) (h := []) (E := machine) (v := first) (fun _ _ => id)).1⟩
theorem call {full : Bool} {used_ : Option Nat} (which : used_ = none ∨ used_ = some 0) :
    Joint.Example header .anywhere full used_ none models allowed (fun _ _ => 528) 528 (exactly value) := by
  have sep := separated
  refine ⟨base, CertiFFI.Card.Tests.Pointed.OpenIt.accessPlan base, machine, first, own, (), held,
    ⟨by decide, by decide⟩, loaded, safe, Platform.Linked.det checked, entered, by decide, by decide +kernel,
    ⟨[⟨0,0x100040100#64,0#64,0#64,none,.none,[]⟩], answer 0x100040101, nofun, rfl, trivial⟩,
    nofun, nofun, nofun, ⟨fun _ => ptr0,trivial⟩, ?_, ?_, supplied, ok,
    by decide +kernel, fun _ => stack, rfl, sep false _, fun _ => ?_, nofun, ?_,
    fun _ => ⟨fun _ _ _ => ⟨fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩, fun _ => Iff.rfl⟩,
    fun _ => ⟨separate, fun i hi => ⟨i,hi,rfl⟩⟩, nofun, fun _ => ⟨?_, ⟨?_, ?_, trivial⟩, trivial, trivial, nofun⟩, nofun, ?_⟩
  · intro k e
    rcases which with w | w <;> rw [w] at e <;> cases e
    · obtain ⟨d,md,h,v,came,due,pays⟩ := used
      exact ⟨.call,d,md,h,v,came,due,pays,nofun⟩
  · intro a ma
    change a ∈ [one] at ma
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ma
    cases ma <;> nofun
  · unfold Header.Small; decide +kernel
  · rw [regions_eq]; exact apart true _
  · rw [regions_eq]; decide +kernel
  · change ∀ a ∈ header.argumentAreas first held, 2^32 ≤ a.start.toNat
    rw [regions_eq]; decide +kernel
  · change ((header.argumentAreas first held).map (·.size)).sum < 2^32
    rw [regions_eq]; decide +kernel
  · simp [Header.Distinct]
end Concrete

/-- THE STATEMENT, for every load address, and its certificate. -/
theorem result : CertifiedJoint header (Choice := Unit) .anywhere .back (fun _ => models) [] [(.file,4,8)] allowed (fun _ _ => 528) 528 none (fun _ => exactly value) where
  sound := by decide +kernel
  settled := nofun
  fair _ := ⟨⟨fair,Concrete.possible⟩,trivial⟩
  outside := by
    intro base _ _
    refine ⟨⟨nofun,nofun⟩, ?_, ?_⟩
    · intro a ma d no
      change a ∈ [one] at ma
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ma
      cases ma <;> cases no
    · intro a ma d md
      change a ∈ [one] at ma
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ma
      cases ma
      · obtain rfl := List.mem_singleton.mp md
        exact ⟨code base, List.mem_cons_self, 7, show 7 + 1 < 11 by decide, (pc_moved (addr := 0x494) (i := 7) rfl).symm⟩
  aligned := by
    intro base _ _
    show (alignedFor header.arrays (CertiFFI.Card.Tests.Pointed.OpenIt.code base) && true) = true
    rw [Bool.and_true]
    exact (by decide +kernel : ((List.range listing.count).all fun i => CertiFFI.Card.Tests.Pointed.OpenIt.width i == Claim.align (listing.op i)) = true)
  byArguments := by decide +kernel
  dataAligned := by decide +kernel
  bounded _ _ _ _ _ _ _ _ := ⟨Nat.le_refl _, rfl⟩
  told := rfl
  shiftsTold := by decide +kernel
  returns := ⟨(), Concrete.call (.inl rfl)⟩
  leaves i := i.elim0
  pointers := by
    intro k a some_ _
    match k, some_ with
    | 0, _ => exact ⟨(), none, Concrete.call (.inr rfl)⟩
  works := works
theorem Example.runs : CertifiedJoint header (Choice := Unit) .anywhere .back (fun _ => models) [] [(.file,4,8)] allowed (fun _ _ => 528) 528 none (fun _ => exactly value) := result
end CertiFFI.Card.Tests.Pointed.OpenIt
end

