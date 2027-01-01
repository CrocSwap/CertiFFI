/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.Stderr.Say.Proof
import CertiFFI.Card.Entry.CallSafety.PlatformStack
import CertiFFI.Card.Entry.CallSafety.PlatformPages
import CertiFFI.Card.Entry.CallSafety.PlatformOutput

noncomputable section
namespace CertiFFI.Card.Tests.Stderr.Say
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle
open Platform.Linked
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Example
abbrev base : BitVec 64 := 0x100000000#64
abbrev home : BitVec 64 := 0x5000#64
def page (i : Nat) : BitVec 8 :=
  if 0x100000870 ≤ i ∧ i < 0x100000890 then (listing.words ((i - 0x100000870) / 4)).extractLsb' (8 * ((i - 0x100000870) % 4)) 8 else
  if 0x10001ffd0 ≤ i ∧ i < 0x10001ffd0 + 8 then (0x100020000#64).extractLsb' (8 * (i - 0x10001ffd0)) 8 else
  if 0x100020000 ≤ i ∧ i < 0x100020000 + 8 then (0x1111#64).extractLsb' (8 * (i - 0x100020000)) 8 else
  if 0x100000760 ≤ i ∧ i < 0x100000764 then (0xd65f03c0#32).extractLsb' (8 * (i - 0x100000760)) 8 else
  if 0x100000958 ≤ i then text.bytes[i - 0x100000958]?.getD 0 else 0
def sites : List Nat := (List.range 8).map (0x100000870 + 4 * ·) ++ [0x100000760]
def pages : Mapping := mappingFor sites 0x10001ffd0 [0x100020,16,17,18,19]
abbrev machine : Env := outputEnv page sites home 0x10000 room
abbrev args : SynCore.Input :=
  ⟨page, (((Vector.replicate 31 0).setIfInBounds 0 1).setIfInBounds 2 0x100000958).setIfInBounds 30 home, 0x14000, false, 0#2⟩
abbrev first : State := @Platform.Linked.state args pages 0x100000870#64
theorem checked : valid pages page sites home = true := by decide +kernel
theorem safe : machine.Safe := by
  apply outputSafe checked (by decide)
  have ok : (sites.all fun i => decide (i + 4 ≤ 0x10000 ∨ 0x10000 + room ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
theorem sp : first.regs.SP_EL0 = 0x14000#64 := rfl
theorem stack : StackGiven room machine first := by
  have writable : pages.outputOK 0x10000 room = true := Mapping.output_of_pages (by decide +kernel)
  exact ⟨byteBudget (d := args) 0x100000870#64 writable 0x10000 room
    (by decide) (by decide) (by decide +kernel) rfl,
    by rw [sp]; decide, by rw [sp]; decide, by rw [sp]; decide⟩
theorem placed : Claim.Loaded (CertiFFI.Card.Tests.Stderr.Say.accessPlan base) machine [code base] :=
  CertiFFI.Card.Tests.Stderr.Say.loaded (by decide) (by decide) (links (bytes := page) (sites := sites)
    (pc := Layout.pc (code base).pc listing) (words := listing.words) (count := listing.count) (ret := home) (by decide +kernel))
theorem entered : At machine (Layout.pc (code base).pc (code base).text 0) first := by
  have entry : Layout.pc (code base).pc (code base).text 0 = BitVec.ofNat 64 0x100000870 := by decide +kernel
  rw [entry]
  exact initialAt (d := args) (m := pages) (i := 0x100000870) rfl checked (by decide +kernel)

theorem supply {p : Place} {n : Nat} {v : BitVec (n * 8)} (r : ReadOK first (memory first) (p.address first) n v)
    (nz : p.address first ≠ 0) (al : (p.address first).toNat % n = 0) :
    BlockGiven (cell p n) machine first (#v[v], ()) := by
  refine ⟨nz, r.low, al, fun _ => ⟨⟨⟨r.low, r.normal⟩, ?_⟩, ⟨?_, trivial⟩, ⟨fun _ _ => .inl rfl, trivial⟩⟩, fun h => absurd rfl h⟩
  · intro j hj
    show (memory first (p.address first + BitVec.ofNat 64 j)).isSome
    rw [r.bytes j hj]; rfl
  · intro i hi
    have hi : i < 1 := hi
    obtain rfl : i = 0 := by omega
    change Versions.wordView _ (p.address first + BitVec.ofNat 64 (0 + n * 0)) n v
    rw [Nat.mul_zero, Nat.add_zero, BitVec.add_zero]
    exact r.bytes

theorem read0 : ReadOK first (memory first) 0x10001ffd0#64 8 0x100020000#64 :=
  readElement (d := args) pages 0x100000870#64 0x10001ffd0 8 0x100020000#64 rfl (by decide +kernel) (by decide +kernel)
theorem addr0 : (slot 0x1f760).base first = 0x10001ffd0#64 := by
  decide +kernel
theorem given0 : BlockGiven (slot 0x1f760) machine first (#v[0x100020000#64], ()) := by
  have eq : (slot 0x1f760).place.address first = _ := addr0
  apply supply
  · rw [eq]; exact read0
  · rw [eq]; decide
  · rw [eq]; decide
theorem read1 : ReadOK first (memory first) 0x100020000#64 8 0x1111#64 :=
  readElement (d := args) pages 0x100000870#64 0x100020000 8 0x1111#64 rfl (by decide +kernel) (by decide +kernel)
theorem addr1 : (object 0x1f760 8).base first = 0x100020000#64 := by
  change (Place.stored _ _).address first = _
  conv => lhs; rw [Place.address]
  have e : (Place.start 0x1f760).address first = _ := addr0
  rw [e, ite_eq_right (by decide), BitVec.add_zero]
  exact number_of_view read0.bytes
theorem given1 : BlockGiven (object 0x1f760 8) machine first (#v[0x1111#64], ()) := by
  have eq : (object 0x1f760 8).place.address first = _ := addr1
  apply supply
  · rw [eq]; exact read1
  · rw [eq]; decide
  · rw [eq]; decide

def held : header.Held := ⟨((#v[0x100020000#64], ()), (#v[0x1111#64], ()), ()), (), (), (), (), (), ()⟩
def own : Own :=
  {bytes := fun _ => Claim.bytes 0x20000#64 4, errno := 0x20000#64, given := fun _ _ _ => False,
   comes := fun _ _ _ _ => False, whole := Claim.bytes 0x20000#64 4}

theorem file : FileData first base [text] := by
  apply fileDataPages_at (d := args) pages 0x100000870#64 base [text] rfl
    (by decide +kernel) (by decide) (by decide +kernel)
  have ok : ∀ i : Fin text.bytes.length, page (base.toNat + text.at_ + i.val) = text.bytes[i] := by decide +kernel
  intro c hc j hj
  obtain rfl := List.mem_singleton.mp hc
  exact ok ⟨j,hj⟩

def regions (w : Bool) : List Memory.Area :=
  [⟨true,0x10000#64,room⟩, ⟨w,0x10001ffd0#64,8⟩, ⟨w,0x100020000#64,8⟩, ⟨false,0x100000958#64,15⟩]
theorem regions_eq (w : Bool) :
    (⟨true,below first room,room⟩ : Memory.Area) ::
      ((header.argumentAreas first held).map (fun a => {a with written := w}) ++ constantAreas base [text]) = regions w := by
  change [⟨true,below first room,room⟩, ⟨w,(slot 0x1f760).base first,8⟩,
    ⟨w,(object 0x1f760 8).base first,8⟩, ⟨false,text.start base,15⟩] = regions w
  rw [addr0,addr1,below,sp]
  rfl

theorem apart (w : Bool) (meet : List (Nat × Nat × Meet)) : ApartAll meet (regions w) := by
  have sep : ∀ b : Bool, ∀ i j : Fin (regions b).length, i.val < j.val → ∀ k : Fin (regions b)[j].size,
      (regions b)[i].size ≤ ((regions b)[j].start + BitVec.ofNat 64 k.val - (regions b)[i].start).toNat := by decide +kernel
  intro i j hi hj lt
  exact .inr (.inl fun k hk => sep w ⟨i,hi⟩ ⟨j,hj⟩ lt ⟨k,hk⟩)

theorem all_eq : areasOf base first held = regions false := regions_eq false

theorem clear : AwayFrom own (regions false) := by
  intro a ha q hq ho
  obtain ⟨i,hi,ei⟩ := hq
  obtain ⟨j,hj,ej⟩ := ho
  have e := congrArg BitVec.toNat (ei.symm.trans ej)
  simp only [regions,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,room] at e hi <;> omega

theorem possible : printCall.says.Possible room header.library models.1 := by
  have h : ApartAll [] (areasOf base first held) := all_eq.symm ▸ apart false []
  have arg2 : arg 64 first 2 = text.start base := by decide +kernel
  have d : (contract base own).Owes room machine first :=
    due arg2 file (sep h) (clear _ (.head _)) (clear _ (.tail _ (.tail _ (.tail _ (.head _)))))
  exact ⟨base, own, [], machine, first, ⟨by decide, by decide⟩, d.1⟩

theorem target : (∃ i, machine.code (printCall.entry.start base first) i) ∧
    printCall.entry.start base first ≠ machine.ret ∧ ∀ c ∈ regions false, ∀ i < 4,
    ¬ Claim.bytes c.start c.size (printCall.entry.start base first + BitVec.ofNat 64 i) := by
  refine ⟨⟨_,0x100000760,by decide +kernel,rfl,rfl⟩,by decide +kernel,?_⟩
  intro c hc i hi hit
  obtain ⟨j,hj,e⟩ := hit
  change 0x100000760#64 + BitVec.ofNat 64 i = c.start + BitVec.ofNat 64 j at e
  have eq := congrArg BitVec.toNat e
  simp only [regions,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, room] at eq hj <;> omega

theorem inputs (g : Vector (BitVec 64) 31) : ∀ w ∈ header.inputs, w.ok g := by
  intro w hw
  have ok : ∀ w ∈ header.inputs, w.valid = [] := by decide
  exact .inl (ok w hw)
theorem args_eq : header.argumentAreas first held =
    [⟨false,0x10001ffd0#64,8⟩,⟨false,0x100020000#64,8⟩] := by
  change ([⟨false,(slot 0x1f760).base first,8⟩,⟨false,(object 0x1f760 8).base first,8⟩] : List Memory.Area) = _
  rw [addr0, addr1]

theorem call : Joint.Example header .anywhere true none none models allowed (fun _ _ => room) room (exactly value) := by
  have same : header.allAreas base first () room held ++ header.errnoArea own = regions false := all_eq
  refine ⟨base, CertiFFI.Card.Tests.Stderr.Say.accessPlan base, machine, first, own, (), held,
    ⟨by decide,by decide⟩, placed, safe, det checked, entered, by decide, by decide +kernel,
    ⟨[⟨0,0#64,0#64,0#64,none,.none,[]⟩], answer 0#32, nofun, rfl, trivial⟩,
    nofun, nofun, nofun, ⟨nofun,trivial⟩, nofun, ?_,
    ⟨file,nofun,trivial,trivial,inputs _,⟨given0,given1,trivial⟩,trivial,trivial,trivial,trivial,trivial,trivial⟩,
    trivial, by rw [sp]; decide, fun _ => stack, rfl, ?_, fun _ => ?_, nofun, ?_, ?_, ?_,
    nofun, fun _ => ⟨?_,⟨?_,?_,trivial⟩,trivial,trivial,nofun⟩, nofun, ?_⟩
  · intro a ha _
    obtain rfl := List.mem_singleton.mp ha
    rw [same]; exact target
  · rw [same]; exact apart false _
  · unfold Header.Small; decide +kernel
  · have h := apart true (oneRoot header.blocks header.arrays)
    rw [← regions_eq] at h
    exact h
  · exact fun _ => ⟨fun _ _ _ => ⟨fun _ => Iff.rfl,fun _ _ => Iff.rfl⟩,fun _ => Iff.rfl⟩
  · intro _
    exact ⟨show AwayFrom own (areasOf base first held) by rw [all_eq]; exact clear, fun i hi => ⟨i,hi,rfl⟩⟩
  · rw [args_eq]; decide
  · change ∀ a ∈ header.argumentAreas first held, 2^32 ≤ a.start.toNat
    rw [args_eq]; decide
  · change ((header.argumentAreas first held).map (·.size)).sum < 2^32
    rw [args_eq]; decide
  · exact List.pairwise_singleton _ _

theorem outside : Load.All .anywhere fun b => MemoryOutside header b ∧ AssumedOutside header b ∧ PlacesInside header b := by
  intro b _ lo
  refine ⟨⟨outsideCode_moved (address := 0x870) (show constantsSound [text] = true by decide +kernel) lo rfl (show Layout.movable 0x870 listing = true by decide +kernel) (show outsideInFile [text] [(0x870,listing.count)] = true by decide +kernel), nofun⟩, ?_, ?_⟩
  · intro a ha d e c hc
    obtain rfl := List.mem_singleton.mp ha
    obtain rfl := List.mem_singleton.mp hc
    have ed : d = 0x760 := (Entry.at_.inj e).symm
    left
    have start : Layout.pc (code b).pc listing 0 = b + BitVec.ofNat 64 0x870 := pc_moved (addr := 0x870) (i := 0) rfl
    change _ ≤ (Layout.pc (code b).pc listing 0).toNat
    rw [start, ed, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · intro a ha d hd
    obtain rfl := List.mem_singleton.mp ha
    have ed : d = 0x88c := List.mem_singleton.mp hd
    subst d
    exact ⟨_, List.mem_cons_self, 7, show 7 < listing.count by decide +kernel, (pc_moved (addr := 0x870) (i := 7) rfl).symm⟩
theorem observed : (request (header.seen first) held).1 = [0x1111, 2, 1] ∧
    (address held).toNat ≠ 0x1111 := by decide +kernel
end Example

theorem result : CertifiedJoint header (Choice := Unit) .anywhere .back (fun _ => models) [] []
    allowed (fun _ _ => room) room none (fun _ => exactly value) where
  sound := sound
  settled := nofun
  fair _ := ⟨⟨Library.C.fprintfChk_fair fmt, Example.possible⟩, trivial⟩
  outside := Example.outside
  aligned _ _ _ := named
  byArguments := by decide +kernel
  dataAligned := by decide +kernel
  bounded _ _ _ _ _ _ _ _ := ⟨Nat.le_refl _, rfl⟩
  told := rfl
  shiftsTold := by decide +kernel
  returns := ⟨(), Example.call⟩
  leaves i := i.elim0
  pointers k a h := by
    cases k with
    | zero => cases Option.some.inj h; nofun
    | succ k => cases h
  works := works

#print axioms Example.checked
#print axioms Example.safe
#print axioms Example.sp
#print axioms Example.stack
#print axioms Example.placed
#print axioms Example.entered
#print axioms Example.supply
#print axioms Example.read0
#print axioms Example.addr0
#print axioms Example.given0
#print axioms Example.read1
#print axioms Example.addr1
#print axioms Example.given1
#print axioms Example.file
#print axioms Example.regions_eq
#print axioms Example.apart
#print axioms Example.all_eq
#print axioms Example.clear
#print axioms Example.possible
#print axioms Example.target
#print axioms Example.inputs
#print axioms Example.args_eq
#print axioms Example.call
#print axioms Example.outside
#print axioms Example.observed
#print axioms result

theorem Example.runs : CertifiedJoint header (Choice := Unit) .anywhere .back (fun _ => models) [] []
    allowed (fun _ _ => room) room none (fun _ => exactly value) := result
#print axioms Example.runs
end CertiFFI.Card.Tests.Stderr.Say
end
