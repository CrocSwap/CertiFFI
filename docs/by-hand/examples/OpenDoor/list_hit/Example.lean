import OpenDoor.list_hit.Proof
import CertiFFI.Card.Entry.CallSafety.PlatformPages
import CertiFFI.Card.Entry.CallSafety.LibraryByHand
import OSWitness.Standard.V1CallLinuxDefs

noncomputable section
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open CertiFFI.Card.Entry.CallSafety.Claim (memory reg)
open CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Memory.WriteGen
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
namespace OpenDoor.list_hit.Example
open Steps.list_hit Linked

abbrev entryPC : Nat := 0x400900
abbrev base : Nat := 0x100000000
abbrev tailBase : Nat := base + 32
abbrev stopPC := 0x3000#64
abbrev ptr (a : Nat) := BitVec.ofNat 64 a
abbrev item (link k : BitVec 64) (n f : BitVec 32) : Item :=
  (#v[link], #v[k], #v[n], #v[f], ())
def first : Item := item (ptr tailBase) 7 3 1
def second : Item := item 0 42 9 2
def nodes := [first, second]

def nodeByte (x : Item) (j : Nat) : BitVec 8 :=
  if j < 8 then x.1[0].extractLsb' (8*j) 8
  else if j < 16 then (key x).extractLsb' (8*(j-8)) 8
  else if j < 20 then (count x).extractLsb' (8*(j-16)) 8
  else x.2.2.2.1[0].extractLsb' (8*(j-20)) 8

def page (a : Nat) : BitVec 8 :=
  if entryPC ≤ a ∧ a < entryPC + 4*listing.count then
    let j := a - entryPC
    (listing.words (j / 4)).extractLsb' (8 * (j % 4)) 8
  else if base ≤ a ∧ a < base + 24 then nodeByte first (a-base)
  else if tailBase ≤ a ∧ a < tailBase + 24 then nodeByte second (a-tailBase)
  else 0
def sites := (List.range listing.count).map (fun i => entryPC + 4 * i)
def mapping := Platform.Linked.mappingFor sites base [1048576]
abbrev regs := (((Vector.replicate 31 (0 : BitVec 64)).setIfInBounds 0 (ptr base)).setIfInBounds 1 42).setIfInBounds 30 stopPC
abbrev args : SynCore.Input := ⟨page, regs, 0x100000040, false, 2#2⟩
abbrev start : State := @Platform.Linked.state args mapping (ptr entryPC)
abbrev machine := Platform.Linked.outputEnv page sites stopPC base 56

theorem mapped : (Platform.Linked.valid mapping page sites stopPC && mapping.outputPagesOK base 56) = true := by
  decide +kernel
theorem checked : Platform.Linked.valid mapping page sites stopPC = true := (Bool.and_eq_true_iff.mp mapped).1
theorem window : mapping.outputOK base 56 = true :=
  Platform.Linked.Mapping.output_of_pages (Bool.and_eq_true_iff.mp mapped).2
theorem safe : machine.Safe := by
  apply Platform.Linked.outputSafe checked (by decide +kernel)
  have ok : (sites.all fun i => decide (i + 4 ≤ base ∨ base + 56 ≤ i)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok
theorem loaded : Claim.Loaded accessPlan machine [code] :=
  OpenDoor.list_hit.loaded (Platform.Linked.links (bytes := page) (sites := sites) (pc := Layout.pc code.pc code.text)
    (words := listing.words) (count := listing.count) (ret := stopPC) (by decide +kernel))
theorem det : CodeDet machine.code := Platform.Linked.det checked
theorem entered : At machine (Layout.pc code.pc code.text 0) start := by
  rw [show Layout.pc code.pc code.text 0 = ptr entryPC by decide +kernel]
  exact Platform.Linked.initialAt (d := args) (m := mapping) (i := entryPC) rfl checked (by decide +kernel)
theorem low : machine.ret.toNat < 2^55 := by change stopPC.toNat < 2^55; decide +kernel
theorem lr : start.regs.gpr[30] = machine.ret := Vector.getElem_setIfInBounds_self (by decide)
theorem wanted : start.regs.gpr[1] = 42#64 := rfl
theorem head : (links.node cell 0).base start = ptr base := rfl

theorem readAt {a n : Nat} {x : BitVec (n * 8)} (lo : base ≤ a) (hi : a+n ≤ base+56)
    (eq : ∀ j : Fin n, page (a + j.val) = x.extractLsb' (8 * j.val) 8) :
    ReadOK start (memory start) (ptr a) n x :=
  Platform.Linked.readElement (d := args) mapping (ptr entryPC) a n x rfl
    (range_part (range_of_output window) lo hi) eq

theorem grants {a : Nat} (lo : base ≤ a) (hi : a+24 ≤ base+56) :
    Access.ReadGrant start (ptr a) 24 ∧ Access.WriteGrant machine start (ptr a) 24 := by
  have h := readAt (n := 24) (x := Versions.pack (fun j => page (a+j)) 24) lo hi
    (fun j => (Versions.pack_byte (fun j => page (a+j)) j.isLt).symm)
  have win := Platform.Linked.Mapping.outputWindow (d := args) (bytes := page) (sites := sites)
    (ret := stopPC) (ptr entryPC) window
  refine ⟨⟨⟨h.low, h.normal⟩, fun j hj => Option.isSome_iff_exists.mpr ⟨_, h.bytes j hj⟩⟩,
    ⟨⟨h.low, h.normal⟩, fun j hj => ?_, (win a 24 lo hi).inW⟩⟩
  unfold ptr
  rw [← BitVec.ofNat_add]
  exact (win (a+j) 1 (by omega) (by omega)).access

theorem fieldAt {a o n : Nat} {x : BitVec (n*8)} (lo : base ≤ a+o) (hi : a+o+n ≤ base+56)
    (eq : ∀ j : Fin n, page (a+o+j.val) = x.extractLsb' (8*j.val) 8) :
    Versions.wordView (memory start) (ptr a + ptr o) n x := by
  unfold ptr
  rw [← BitVec.ofNat_add]
  exact (readAt lo hi eq).bytes

theorem supply {i a : Nat} {x : Item} (loc : (links.node cell i).base start = ptr a)
    (lo : base ≤ a) (hi : a+24 ≤ base+56) (al : (ptr a).toNat % 8 = 0)
    (fields : Holds (memory start) (ptr a) cell.parts x) :
    BlockGiven (links.node cell i) machine start x := by
  have h := grants lo hi
  refine ⟨?_, ?_, ?_, fun _ => ?_, fun _ => ?_⟩
  · rw [loc]
    intro z
    have eq := congrArg BitVec.toNat z
    change (ptr a).toNat = 0 at eq
    rw [ptr, BitVec.toNat_ofNat] at eq
    unfold base at lo hi
    omega
  · rw [loc]
    exact h.1.low
  · rw [loc]
    exact al
  · rw [loc]
    exact ⟨h.1, fields, valid_free cell.parts (by decide +kernel) x⟩
  · rw [loc]
    exact h.2

theorem firstFields : Holds (memory start) (ptr base) cell.parts first := by
  refine Holds.field ?_ (Holds.field ?_ (Holds.field ?_ (Holds.field ?_ trivial)))
  · exact fieldAt (a := base) (o := 0) (n := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fieldAt (a := base) (o := 8) (n := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fieldAt (a := base) (o := 16) (n := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fieldAt (a := base) (o := 20) (n := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem firstGiven : BlockGiven (links.node cell 0) machine start first :=
  supply head (by decide +kernel) (by decide +kernel) (by decide +kernel) firstFields
theorem nextAddr : (links.node cell 1).base start = ptr tailBase := by
  apply firstGiven.pointer (o := 0)
  rw [head]
  exact firstFields.1 0 (by decide)

theorem secondFields : Holds (memory start) (ptr tailBase) cell.parts second := by
  refine Holds.field ?_ (Holds.field ?_ (Holds.field ?_ (Holds.field ?_ trivial)))
  · exact fieldAt (a := tailBase) (o := 0) (n := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fieldAt (a := tailBase) (o := 8) (n := 8) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fieldAt (a := tailBase) (o := 16) (n := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fieldAt (a := tailBase) (o := 20) (n := 4) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem secondGiven : BlockGiven (links.node cell 1) machine start second :=
  supply nextAddr (by decide +kernel) (by decide +kernel) (by decide +kernel) secondFields
theorem nullLink : addr start 2 = 0 := by
  apply secondGiven.pointer (o := 0)
  rw [nextAddr]
  exact secondFields.1 0 (by decide)

theorem size : nodes.length = 2 := by decide +kernel
theorem given (i : Nat) (hi : i < nodes.length) :
    BlockGiven (links.node cell i) machine start nodes[i] := by
  have h := size
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact firstGiven
  · exact secondGiven
theorem ends : links.Ends start nodes.length :=
  ⟨fun i hi => (given i hi).some, nullLink⟩
theorem separated : Versions.Apart (ptr base) 24 (ptr tailBase) 24 :=
  Versions.Apart.offset (base := ptr base) 0 24 32 24 (by decide +kernel)
theorem apart : ApartAll [] (footprint links cell start nodes.length) := by
  intro i j hi hj lt
  have small : j < 2 := by simpa only [footprint, List.length_map, List.length_range, size] using hj
  obtain rfl : i = 0 := by omega
  obtain rfl : j = 1 := by omega
  right
  left
  change Versions.Apart ((links.node cell 0).base start) 24 ((links.node cell 1).base start) 24
  rw [head, nextAddr]
  exact separated

theorem foundIndex : index start nodes = 1 := by
  unfold index
  rw [wanted]
  decide +kernel
theorem steps : cost start nodes = 15 := by
  unfold cost
  rw [foundIndex, size]
  decide +kernel
theorem updatedNodes : output (index start nodes) nodes = [first, bump second] := by
  rw [foundIndex]
  rfl
theorem inside : Inside 24 cell.parts := by decide +kernel

-- Transfer the postcondition to the byte reads of the returned machine.
theorem actual {V : Bytes} {t : State} {g : G} {i a : Nat} {x : Item}
    (post : atState start g start.regs.SP_EL0 none V t)
    (loc : (links.node cell i).base start = ptr a) (lowAddr : (ptr a).toNat + 24 ≤ 2^55)
    (written : WrittenBlock start (links.node cell i) V x) :
    Holds (memory t) (ptr a) cell.parts x := by
  have h : Holds V ((links.node cell i).base start) cell.parts x := written.1
  rw [loc] at h
  exact Holds.carry (fun j hj => post.2.2.2.2 _ (Claim.Library.untagged_at lowAddr hj)) _ _ inside h

theorem returned : ∃ t, Run machine 15 start t ∧ t.regs._PC = stopPC ∧
    t.regs.gpr[0].extractLsb' 0 32 = 1#32 ∧
    Holds (memory t) (ptr base) cell.parts first ∧
    Holds (memory t) (ptr tailBase) cell.parts (bump second) := by
  obtain ⟨t, go, _, stop, g, V, post, _, val, _, _, _, _, out⟩ :=
    result accessPlan machine start loaded safe det entered (fun _ h => nomatch h) ()
      trivial nodes ends given apart low lr
  change Run machine (cost start nodes) start t at go
  rw [steps] at go
  refine ⟨t, go, stop, ?_, ?_⟩
  · change reg 32 g 0 = (if index start nodes < nodes.length then 1#32 else 0#32) at val
    rw [foundIndex, size, ite_eq_left (by decide)] at val
    rw [post.2.1]
    exact val
  · rw [ite_eq_left (show cell.use = .update from rfl)] at out
    have blocks : ∀ i (hi : i < (output (index start nodes) nodes).length),
        WrittenBlock start (links.node cell i) V (output (index start nodes) nodes)[i] := out.2
    rw [updatedNodes] at blocks
    exact ⟨actual post head (by decide +kernel) (blocks 0 (by decide)),
      actual post nextAddr (by decide +kernel) (blocks 1 (by decide))⟩

theorem sameField {V U : Bytes} {p : BitVec 64} {n : Nat} {d : BitVec (n*8)}
    (before : Versions.wordView V p n d) (after : Versions.wordView U p n d) :
    Versions.SameOn V U p n :=
  fun i hi => (after i hi).trans (before i hi).symm

theorem unchanged {V : Bytes} (h : Holds V (ptr base) cell.parts first) :
    Versions.SameOn (memory start) V (ptr base) 24 := by
  have link : Versions.SameOn (memory start) V (ptr base) 8 :=
    sameField (firstFields.1 0 (by decide)) (h.1 0 (by decide))
  have k : Versions.SameOn (memory start) V (ptr base + ptr 8) 8 :=
    sameField (firstFields.2.1 0 (by decide)) (h.2.1 0 (by decide))
  have c : Versions.SameOn (memory start) V (ptr base + ptr 16) 4 :=
    sameField (firstFields.2.2.1 0 (by decide)) (h.2.2.1 0 (by decide))
  have f : Versions.SameOn (memory start) V (ptr base + ptr 20) 4 :=
    sameField (firstFields.2.2.2.1 0 (by decide)) (h.2.2.2.1 0 (by decide))
  exact ((link.append k).append c).append f

abbrev countAt (s : State) (a : Nat) : BitVec 32 := number (memory s) (ptr a + ptr 16) 4
theorem oldSecond : countAt start tailBase = 9#32 :=
  number_of_view (secondFields.2.2.1 0 (by decide))
theorem oldFirst : countAt start base = 3#32 :=
  number_of_view (firstFields.2.2.1 0 (by decide))

/-- The first 24 bytes are unchanged. At the second node the link and key
occupy bytes 0 to 15, the count 16 to 19 and the flags 20 to 23. -/
theorem runs : ∃ t, Run machine 15 start t ∧ t.regs._PC = stopPC ∧
    t.regs.gpr[0].extractLsb' 0 32 = 1#32 ∧
    Versions.SameOn (memory start) (memory t) (ptr base) 24 ∧
    Versions.SameOn (memory start) (memory t) (ptr tailBase) 16 ∧
    countAt t tailBase = countAt start tailBase + 1 ∧
    Versions.wordView (memory t) (ptr tailBase + ptr 16) 4 10#32 ∧
    Versions.SameOn (memory start) (memory t) (ptr tailBase + ptr 20) 4 := by
  obtain ⟨t, go, stop, w0, fst, snd⟩ := returned
  have link : Versions.SameOn (memory start) (memory t) (ptr tailBase) 8 :=
    sameField (secondFields.1 0 (by decide)) (snd.1 0 (by decide))
  have k : Versions.SameOn (memory start) (memory t) (ptr tailBase + ptr 8) 8 :=
    sameField (secondFields.2.1 0 (by decide)) (snd.2.1 0 (by decide))
  have updatedCount : Versions.wordView (memory t) (ptr tailBase + ptr 16) 4 10#32 :=
    snd.2.2.1 0 (by decide)
  refine ⟨t, go, stop, w0, unchanged fst, link.append k, ?_, updatedCount,
    sameField (secondFields.2.2.2.1 0 (by decide)) (snd.2.2.2.1 0 (by decide))⟩
  rw [oldSecond]
  exact number_of_view updatedCount

-- Each path stays away from the return address until its last state.
theorem uniqueReturn {E : Env} {s t u : State} {n m : Nat}
    (r : Run E n s t) (p : t.regs._PC = E.ret)
    (r' : Run E m s u) (q : u.regs._PC = E.ret) : t = u := by
  obtain ⟨_, _, _, x, _, hx⟩ := r.path 0 (OSWitness.Standard.v1QuietK 0 0)
  obtain ⟨_, _, _, y, _, hy⟩ := r'.path 0 (OSWitness.Standard.v1QuietK 0 0)
  exact (Claim.Library.first_unique (D := fun z => z.regs._PC = E.ret) x y
    (fun st h => (hx st h).1) (fun st h => (hy st h).1) p q).1

/-- No return of this call, at any step count, increments the first count. -/
theorem wrong : ¬ ∃ n t, Run machine n start t ∧ t.regs._PC = stopPC ∧
    countAt t base = countAt start base + 1 := by
  rintro ⟨n, u, bad, stop', changed⟩
  obtain ⟨t, go, stop, _, same, _⟩ := runs
  have eq := uniqueReturn go stop bad stop'
  subst u
  have old : Versions.wordView (memory start) (ptr base + ptr 16) 4 3#32 :=
    firstFields.2.2.1 0 (by decide)
  have now : countAt t base = 3#32 :=
    number_of_view (Versions.wordView.carry old (same.slice 16 4 (by decide)))
  rw [now, oldFirst] at changed
  exact (by decide +kernel : (3#32) ≠ 3#32 + 1) changed

end OpenDoor.list_hit.Example
end
