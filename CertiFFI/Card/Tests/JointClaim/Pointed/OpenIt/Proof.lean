/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim
import CertiFFI.Card.Entry.CallSafety.JointClaimLand
import CertiFFI.Card.Entry.CallSafety.AnywhereConstants
import CertiFFI.Card.Entry.CallSafety.LibraryByHand
import CertiFFI.Card.Entry.CallSafety.JointClaimRules
import CertiFFI.Card.Entry.CallSafety.TransferOps
import CertiFFI.Card.Entry.CallSafety.JointBranch
import CertiFFI.Card.Entry.CallSafety.MemoryValues
import CertiFFI.Card.Entry.CallSafety.LoopBitfield
import CertiFFI.Card.Tests.JointClaim.Pointed.OpenIt.Code
import CertiFFI.Card.Tests.JointClaim.Pointed.OpenIt.Paths
import CertiFFI.Card.Tests.JointClaim.Pointed.Call

/-! `long open_it(long x) { return parent_class->ops->open(x) + 1; }`, see pointers.c: the address stands in a struct behind a struct behind a variable of another file.
The claim, for every x if that address isn't 0: the function asks the function there with x and returns its answer plus one. Each pointer on the way stands in `blocks`. Assumed, and printed by `check`: no assumed function
changes the variable or one of the structs during the call. The function begins at 4 more than a multiple of 8, hence the entry for `.file` in `shifts`. Wrong headers: WrongPointers.lean. -/

noncomputable section
namespace CertiFFI.Card.Tests.Pointed.OpenIt
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open KitMem (InFootX Untagged)
open CertiFFI.Card.Entry.CallSafety.Joint (copyW)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
open Steps.open_it
open KitL1 (addSubImmU)
def says : Described := { library := true, inputs := [⟨0, 0, 64, []⟩], answer := .bits 0 0 64, allowed := fun _ _ => True }
def model : says.Model := fun _ _ out => out.fresh = []
open CertiFFI.Card.Interrupt (SpanAt)
abbrev b0 : Block := ⟨.start (0x1ffe0 - 0x494),8,8,[⟨0,8,1,[]⟩],.read,false,false⟩
abbrev b1 : Block := ⟨(.stored b0.place 0),8,8,[⟨0,8,1,[]⟩],.read,false,false⟩
abbrev b2 : Block := ⟨(.stored b1.place 0),24,8,[⟨0,8,1,[]⟩,⟨8,8,1,[]⟩,⟨16,8,1,[]⟩],.read,false,false⟩
abbrev b3 : Block := ⟨(.stored b2.place 8),16,8,[⟨0,8,1,[]⟩,⟨8,8,1,[]⟩],.read,false,false⟩
def one : Assumption := { entry := .behind (.stored b3.place 8), room := 512, calls := [0x4b0], says := .described says }
abbrev header : Header :=
  { code := OpenIt.code, blocks := [b0,b1,b2,b3],
    inputs := [⟨0,0,64,[]⟩], answer := .bits 0 0 64, free18 := true, kept := 18,
    assumed := [one], listed := [0] }
def models : Models header.assumed := (model,())
def allowed (_ : header.Seen) (m : header.Held) : Prop := m.blocks.2.2.2.1.2.1[0] ≠ 0
def answer (r : BitVec 64) : End header := .returns ⟨r, (), ⟨((),(),(),(),()),(),(),(),(),()⟩, []⟩
def value (c : header.Seen) (_ : header.Held) : End header :=
  match c.replies with
  | [] => .asks ⟨0,by decide⟩ ([(c.x 0).toNat], (), ⟨(),(),(),(),(),(),()⟩)
  | r::_ => answer (r.x0 + 1)
theorem sound : header.sound 528 = true := by decide +kernel
theorem fair : Says.Fair (.described says) model := by
  refine ⟨fun _ h => absurd h List.not_mem_nil, fun _ _ _ => ⟨⟨⟨0#64, (), ⟨(),(),(),(),(),()⟩, []⟩, rfl⟩, fun _ _ => ⟨trivial, trivial, trivial⟩⟩, ?_⟩
  intros
  exact ⟨rfl,rfl⟩

variable {base : BitVec 64}
theorem finds {E : Env} {v : State} {own : Own} {h : History} : says.Finds base own h E v ⟨(), (), (), (), (), (), ()⟩ := ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
theorem owes {E : Env} {v : State} {own : Own} {h : History} (clear : ∀ q, Library.Stack 512 v q → ¬ own.bytes h q) : (one.contract model header.caller base own h).Owes 512 E v := by
  refine ⟨⟨?_, nofun, _, finds, ?_, ?_⟩, trivial⟩
  · intro w m
    cases List.mem_singleton.mp m
    simp [RegBits.ok, Ranges.has]
  · intro i j _ hj lt
    have : j < 1 := hj
    omega
  · intro _ a ha q hq
    cases List.mem_singleton.mp ha
    exact clear q hq

theorem onlyOwn {v : State} {own : Own} {h : History}
    (incl : ∀ k q, own.bytes k q → own.whole q) (q : BitVec 64)
    (ch : (one.contract model header.caller base own h).Changes v q) : own.whole q := by
  rcases ch with (⟨_, b⟩ | ⟨_, _, _, a, ha, _⟩) | no
  · exact incl h q b
  · cases ha
  · cases no

variable {E : Env} {s v : State} {V U : Bytes} {p q : BitVec 64}
  {n m : Nat} {a b : Area}

theorem disjoint (sep : Versions.Apart p n q m) {x : BitVec 64} (first : Claim.bytes p n x)
    (second : Claim.bytes q m x) : False := by
  obtain ⟨i, hi, e⟩ := first
  obtain ⟨j, hj, f⟩ := second
  have h := sep j hj
  rw [← f, e, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at h
  omega

theorem offset_far {x : BitVec 64} (no : ¬ Claim.bytes p n x) : n ≤ (x - p).toNat := by
  refine Nat.le_of_not_lt fun h => no ⟨_, h, ?_⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

theorem apartAt {as_ : List Area} (sep : ApartAll [] as_) (i j : Nat)
    (hi : i < as_.length) (hj : j < as_.length) (lt : i < j) (w : as_[i].written = true) :
    Versions.Apart as_[i].start as_[i].size as_[j].start as_[j].size := by
  rcases sep i j hi hj lt with h | h | h | h
  · exact absurd (w.symm.trans h.1) (by decide)
  · exact h
  · cases h.1
  · cases h
theorem roomFacts (stack : StackGiven 528 E s) :
    ByteBudget E s (below s 16 - 512#64) 512 ∧ (below s 16).toNat < s.regs.SP_EL0.toNat ∧
    (below s 16).toNat % 16 = 0 := by
  have fits := stack.room
  have low := stack.low
  have aligned := stack.aligned
  refine ⟨?_, ?_, ?_⟩
  · have g := stack.bytes.slice 0 512 (by decide)
    have e : below s 528 + BitVec.ofNat 64 (16 * 0) = below s 16 - 512#64 := by
      unfold below
      rw [BitVec.add_zero, BitVec.sub_sub]
      rfl
    rwa [e] at g
  all_goals simp only [below, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

theorem readSlot {all : List Area} {own : Own} (separate : AwayFrom own all) {p : Place} {o size : Nat} {x : BitVec 64}
    (nonzero : p.address s ≠ 0) (rd : Access.ReadGrant s (p.address s) size)
    (align : (p.address s).toNat % 8 = 0) (fit : o + 8 ≤ size) (multiple : o % 8 = 0)
    (mem : (⟨false,p.address s,size⟩ : Area) ∈ all)
    (sep : Versions.Apart (below s 528) 528 (p.address s) size)
    (view : Versions.wordView (memory s) (p.address s + BitVec.ofNat 64 o) 8 x) :
    (Place.stored p o).address s = x ∧
    SpanAt (InAreas all) (p.address s + BitVec.ofNat 64 o) 8 8 ∧
    ∀ {V : Bytes}, (∀ q, ¬ own.whole q → ¬ Library.Stack 528 s q → V q = memory s q) →
      ReadOK s V (p.address s + BitVec.ofNat 64 o) 8 ((Place.stored p o).address s) := by
  have eq : (Place.stored p o).address s = x := by
    rw [Place.address, ite_eq_right nonzero]
    exact number_of_view view
  have sub := rd.sub o 8 fit
  have within (i : Nat) (hi : i < 8) : Claim.bytes (p.address s) size (p.address s + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    ⟨o + i,by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩
  refine ⟨eq, ⟨sub.low, ?_, fun i hi => ⟨_,mem,within i hi⟩⟩, ?_⟩
  · have := rd.low
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · intro V away
    rw [eq]
    apply sub.readOK
    intro i hi
    exact (away _ (separate _ mem _ (within i hi)) (fun hit => disjoint sep hit (within i hi))).trans (view i hi)

variable {plan : AccessPlan} {own : Own}
abbrev cells (s : State) : List Area := ⟨true,below s 528,528⟩ :: [⟨false,b0.place.address s,8⟩,⟨false,b1.place.address s,8⟩,⟨false,b2.place.address s,24⟩,⟨false,b3.place.address s,16⟩]
theorem aim (a : Assumption) (base : BitVec 64) (own : Own) (s : State) : (a.far base own s).target = a.entry.start base s := rfl
def Used (a : Assumption) (i : a.says.Model) (base : BitVec 64) (own : Own) (E : Env) (s : State) :=
  ∃ d ∈ a.places .call, ∃ h v, Comes .quiet (header.fars base own s) own E s a.entry .call (base + BitVec.ofNat 64 d) (a.entry.start base s) h v ∧
    Owed E s a.entry .call (a.entry.start base s) a.room v ∧ (a.contract i header.caller base own h).Owes a.room E v

theorem walk (page : base.toNat % 4096 = 0) (l : Loaded (image base) plan E) (good : E.Safe) (det : CodeDet E.code)
    (start : At E (site (image base) 0) s) (own : Own) (m : header.Held)
    (given : header.given base E s own () m) (ok : allowed (header.seen s) m)
    (stack : StackGiven (16 + 512) E s) (apart : ApartAll [] (cells s))
    (incl : ∀ k q, own.bytes k q → own.whole q) (separate : AwayFrom own (cells s))
    (assume0 : one.Holds model header.caller base own E s [code base] (header.fars base own s) (header.scope (cells s) []) 0)
    (low : E.ret.toNat < 2^55) (link : s.regs.gpr[30] = E.ret) {Done : History → State → Prop}
    (done : ∀ h t, (Used one model base own E s) → ((true = true → header.Follows base own E (exactly value) s m h) ∧ ∃ e, exactly value (header.seen s (header.replies own h)) m e ∧ (true = true → header.Arrives base E s t e) ∧ header.Holds base s own m 528 (cells s) [] h t e) → Done h t) :
    Rest plan E (InAreas (cells s)) (header.fars base own s) Done s [] (site (image base) 0) (initial s) := by
  have entry : s.regs._PC = base + BitVec.ofNat 64 0x494 := start.1.trans (pc_moved (addr := 0x494) (i := 0) rfl)
  obtain ⟨budget, belowTop, level⟩ := roomFacts stack
  obtain ⟨_,_,_,_,_,⟨g0,g1,g2,g3,_⟩,_⟩ := given
  have stackArea : (⟨true, below s 528, 528⟩ : Area) ∈ cells s := List.mem_cons_self ..
  have grant := Library.StackGiven.frame stack (by decide) (by decide)
  have small := Library.StackGiven.small stack
  have wide : ∀ {p : BitVec 64} {n a : Nat}, SpanAt (InFootX (below s 16) 16) p n a →
      SpanAt (InAreas (cells s)) p n a := fun h =>
    ⟨h.low, h.aligned, fun i hi => ⟨_, stackArea, Library.frame_stack (F := 16) (room := 512) (h.covers i hi)⟩⟩
  have finish : ∀ (h : History) (t : State) (a : StateSnap) (r : BitVec 64), t.regs._PC = E.ret → Library.LowFloats s t → atSnap s a t →
      a.sp = s.regs.SP_EL0 → (∀ j (hj : j < 31), 19 ≤ j → a.g[j] = s.regs.gpr[j]) →
      (∀ q, ¬ own.whole q → ¬ Library.Stack 528 s q → a.V q = memory s q) →
      header.Follows base own E (exactly value) s m h → value (header.seen s (header.replies own h)) m = answer r → a.g[0] = r →
      ((true = true → header.Follows base own E (exactly value) s m h) ∧ ∃ e, exactly value (header.seen s (header.replies own h)) m e ∧ (true = true → header.Arrives base E s t e) ∧ header.Holds base s own m 528 (cells s) [] h t e) := by
    intro h t a r stop floats snap sp saved mem calls val result
    refine ⟨fun _ => calls, answer r, val.symm, fun _ => ⟨stop, floats⟩, a.g, a.V, rfl, ⟨snap.1, snap.2.1, snap.2.2.1.trans sp, trivial, snap.2.2.2.2⟩, ?_, by simp [AllPoint], ?_, nofun, trivial, trivial, ?_, ⟨.inl rfl, .inl rfl, .inl rfl, .inl rfl, trivial⟩, trivial, trivial, trivial, trivial, trivial⟩
    · intro j hj ge ne
      have : 18 ≤ j := ge
      exact saved j hj (by omega)
    · exact result
    · exact fun q none outside => mem q outside fun h => none _ (stackArea) rfl h

  let p0 := (Place.stored b0.place 0).address s
  obtain ⟨eq0, span0, read0⟩ := readSlot (s := s) (all := cells s) separate (p := b0.place) (o := 0) (size := 8) (x := m.blocks.1.1[0])
    g0.some (g0.read (.inl rfl)).1 g0.aligned (by decide) (by decide) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (by have ap := apartAt (as_ := cells s) apart 0 1 (by show 0 < 5; decide) (by show 1 < 5; decide) (by decide) rfl; simp only [cells,List.getElem_cons_succ,List.getElem_cons_zero] at ap; exact ap)
    ((g0.holds (.inl rfl)).1 0 (by decide))
  let p1 := (Place.stored b1.place 0).address s
  obtain ⟨eq1, span1, read1⟩ := readSlot (s := s) (all := cells s) separate (p := b1.place) (o := 0) (size := 8) (x := m.blocks.2.1.1[0])
    g1.some (g1.read (.inl rfl)).1 g1.aligned (by decide) (by decide) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    (by have ap := apartAt (as_ := cells s) apart 0 2 (by show 0 < 5; decide) (by show 2 < 5; decide) (by decide) rfl; simp only [cells,List.getElem_cons_succ,List.getElem_cons_zero] at ap; exact ap)
    ((g1.holds (.inl rfl)).1 0 (by decide))
  let p2 := (Place.stored b2.place 8).address s
  obtain ⟨eq2, span2, read2⟩ := readSlot (s := s) (all := cells s) separate (p := b2.place) (o := 8) (size := 24) (x := m.blocks.2.2.1.2.1[0])
    g2.some (g2.read (.inl rfl)).1 g2.aligned (by decide) (by decide) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
    (by have ap := apartAt (as_ := cells s) apart 0 3 (by show 0 < 5; decide) (by show 3 < 5; decide) (by decide) rfl; simp only [cells,List.getElem_cons_succ,List.getElem_cons_zero] at ap; exact ap)
    ((g2.holds (.inl rfl)).2.1 0 (by decide))
  let p3 := (Place.stored b3.place 8).address s
  obtain ⟨eq3, span3, read3⟩ := readSlot (s := s) (all := cells s) separate (p := b3.place) (o := 8) (size := 16) (x := m.blocks.2.2.2.1.2.1[0])
    g3.some (g3.read (.inl rfl)).1 g3.aligned (by decide) (by decide) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
    (by have ap := apartAt (as_ := cells s) apart 0 4 (by show 0 < 5; decide) (by show 4 < 5; decide) (by decide) rfl; simp only [cells,List.getElem_cons_succ,List.getElem_cons_zero] at ap; exact ap)
    ((g3.holds (.inl rfl)).2.1 0 (by decide))
  have sp0 := FrameSlots.top s.regs.SP_EL0 16
  have loc : s.regs.SP_EL0 + LoadStore.StpPre.offset ⟨1,126,30,31,29⟩ = below s 16 + BitVec.ofNat 64 0 := FrameSlots.move sp0 (by decide +kernel)
  have height := loc.trans (BitVec.add_zero _)
  have acc := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) loc
  have pair := FrameSlots.storePair (V := memory s) (Versions.storeReg (path0.after1 (image base) (initial s) p0).g 29 (by decide)) (Versions.storeReg (path0.after1 (image base) (initial s) p0).g 30 (by decide)) loc
  let f0 := fun j => (KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 29 (KitL1.onGpr (path0.after1 (image base) (initial s) p0).g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 30 (KitL1.onGpr (path0.after1 (image base) (initial s) p0).g))).extractLsb' (8 * j) 8
  have mem0 : Versions.Effect (memory s) (path0.after2 (image base) (initial s) p0).V (below s 16) 16 :=
    FrameSlots.effect (size := 16) (V := memory s) (U := memory s) (fun _ _ => rfl) (by decide) (by decide) loc f0
  have far0 := Library.outside_frame (s := s) (F := 16) (room := 512) mem0
  have slot29 : Saved.Spill (path0.after2 (image base) (initial s) p0).V (below s 16 + BitVec.ofNat 64 0) 8 s.regs.gpr[29] := by
    have old : (path0.after1 (image base) (initial s) p0).g[BitVec.toNat 29#5] = s.regs.gpr[29] := by
      change ((s.regs.gpr.setIfInBounds 1 _).setIfInBounds 1 _)[29] = _
      simp (disch := decide) only [Vector.getElem_setIfInBounds_ne]
    rw [← old]
    exact pair.1
  have slot30 : Saved.Spill (path0.after2 (image base) (initial s) p0).V (below s 16 + BitVec.ofNat 64 8) 8 s.regs.gpr[30] := by
    have old : (path0.after1 (image base) (initial s) p0).g[BitVec.toNat 30#5] = s.regs.gpr[30] := by
      change ((s.regs.gpr.setIfInBounds 1 _).setIfInBounds 1 _)[30] = _
      simp (disch := decide) only [Vector.getElem_setIfInBounds_ne]
    rw [← old]
    exact pair.2
  have loc0 : baseOf (path0.after0 (image base) (initial s)).g (path0.after0 (image base) (initial s)).sp 1 + BitVec.ofInt 64 4064 = b0.place.address s + BitVec.ofNat 64 0 := by
    have step : site (image base) 0 = base + BitVec.ofNat 64 0x494 := pc_moved (addr := 0x494) (i := 0) rfl
    have eq : (path0.after0 (image base) (initial s)).g[1] =
        KitL1.addrRelU true (AddressRelative.Adrp.operands ⟨3,7,1⟩)
          (snapRegs (site (image base) 0) (initial s).g (initial s).sp 0#4) := by
      exact Vector.getElem_setIfInBounds_self (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    change (path0.after0 (image base) (initial s)).g[1] + _ = (Place.start 0x1fb4c).address s
    rw [eq, step, start_address _ entry]
    exact adrp_off_moved page _ _ 0x494 _ 4064 (dist := 0x1ffe0) (by decide +kernel)
  have loc1 : baseOf (path0.after3 (image base) (initial s) p0).g (path0.after3 (image base) (initial s) p0).sp 1 + BitVec.ofInt 64 0 = b1.place.address s + BitVec.ofNat 64 0 := by
    change (((path0.after0 (image base) (initial s)).g.setIfInBounds 1 _).setIfInBounds 29 _)[1] + BitVec.ofNat 64 0 = p0 + BitVec.ofNat 64 0
    rw [Vector.getElem_setIfInBounds_ne _ (by decide)]
    simp only [Vector.getElem_setIfInBounds_self, Transfer.loadX]
  have loc2 : baseOf (path0.after4 (image base) (initial s) p0 p1).g (path0.after4 (image base) (initial s) p0 p1).sp 1 + BitVec.ofInt 64 8 = b2.place.address s + BitVec.ofNat 64 8 := by
    change ((path0.after3 (image base) (initial s) p0).g.setIfInBounds 1 _)[1] + BitVec.ofNat 64 8 = p1 + BitVec.ofNat 64 8
    rw [Vector.getElem_setIfInBounds_self, Transfer.loadX]
  have loc3 : baseOf (path0.after5 (image base) (initial s) p0 p1 p2).g (path0.after5 (image base) (initial s) p0 p1 p2).sp 1 + BitVec.ofInt 64 8 = b3.place.address s + BitVec.ofNat 64 8 := by
    change ((path0.after4 (image base) (initial s) p0 p1).g.setIfInBounds 1 _)[1] + BitVec.ofNat 64 8 = p2 + BitVec.ofNat 64 8
    rw [Vector.getElem_setIfInBounds_self, Transfer.loadX]
  refine Rest.own (path0.body l good det s _ (initial s) p0 p1 p2 p3
    (by rw [loc0]; exact span0) (by rw [loc0]; exact read0 (fun _ _ _ => rfl)) (wide acc.1) (FrameSlots.aligned grant 1 (by decide) sp0) acc.2
    (by rw [loc1]; exact span1) (by rw [loc1]; exact read1 (fun q _ => far0 q))
    (by rw [loc2]; exact span2) (by rw [loc2]; exact read2 (fun q _ => far0 q))
    (by rw [loc3]; exact span3) (by rw [loc3]; exact read3 (fun q _ => far0 q))) ?_
  let z0 := path0.out (image base) (initial s) p0 p1 p2 p3
  have spZ0 : z0.sp = below s 16 := height
  have target0 : z0.g[1] = p3 := by
    change ((((((s.regs.gpr.setIfInBounds 1 _).setIfInBounds 1 _).setIfInBounds 29 _).setIfInBounds 1 _).setIfInBounds 1 _).setIfInBounds 1 _)[1] = _
    rw [Vector.getElem_setIfInBounds_self, Transfer.loadX]
  have arg0 : z0.g[0] = s.regs.gpr[0] := by
    change ((((((s.regs.gpr.setIfInBounds 1 _).setIfInBounds 1 _).setIfInBounds 29 _).setIfInBounds 1 _).setIfInBounds 1 _).setIfInBounds 1 _)[0] = _
    simp (disch := decide) only [Vector.getElem_setIfInBounds_ne]
  have keep0 : ∀ j (hj : j < 31), 19 ≤ j → j ≠ 29 → z0.g[j] = s.regs.gpr[j] := by
    intro j hj ge ne
    change ((((((s.regs.gpr.setIfInBounds 1 _).setIfInBounds 1 _).setIfInBounds 29 _).setIfInBounds 1 _).setIfInBounds 1 _).setIfInBounds 1 _)[j] = _
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
  have at0 : site (image base) 7 = base + BitVec.ofNat 64 0x4b0 := pc_moved (addr := 0x494) (i := 7) rfl
  have next0 : site (image base) 7 + 4#64 = site (image base) 8 := by
    unfold site Layout.pc
    rw [BitVec.add_assoc]; rfl
  have source0 : one.entry = .behind (.stored b3.place 8) := by decide +kernel
  have pointer0 : one.entry.start base s = p3 := by rw [source0]; rfl
  have nz0 : one.entry.start base s ≠ 0#64 := fun e => ok (eq3.symm.trans (pointer0.symm.trans e))
  obtain ⟨there0, _, assumeCall0⟩ := assume0 nz0
  have row0 : Through.Site E [p3] s (site (image base) 7) (one.entry.start base s) 1 512 z0 := by
    rw [pointer0]
    refine ⟨l.code 7 (by decide), by decide, target0, List.mem_singleton.mpr rfl, ?_, ?_, ?_, ?_⟩
    · rw [next0]; exact ⟨_, l.code 8 (by decide)⟩
    · rw [spZ0]; exact budget
    · rw [spZ0]; exact belowTop
    · rw [spZ0]; exact level
  rw [at0] at row0 ⊢
  refine Rest.blrPointer (k := 0) (f := one.far base own s) (e := one.entry) (own := own)
    (signs := false) (c := one.contract model header.caller base own []) good det row0 there0 rfl rfl rfl rfl (aim one base own s) (List.mem_singleton.mpr rfl)
    (fun v came due pay => (assumeCall0 .call 0x4b0 (List.mem_singleton.mpr rfl) [] v came due pay nofun).1)
    (fun v ent => owes (base := base) (own := own) (h := []) fun q st b =>
      separate _ stackArea q (Library.lent_in (F := 16) (room := 512) spZ0 (by unfold Library.Stack at st; rw [ent.sp] at st; exact st)) (incl [] q b)) ?_
  intro v0 d0 w0 ent0 came0 due0 gives0 same0 _ behind0
  have used0 : Used one model base own E s :=
    ⟨0x4b0, List.mem_singleton.mpr rfl, [], v0, came0, due0, owes (base := base) (own := own) (h := []) fun q st b =>
      separate _ stackArea q (Library.lent_in (F := 16) (room := 512) spZ0 (by unfold Library.Stack at st; rw [ent0.sp] at st; exact st)) (incl [] q b)⟩
  rw [← at0, next0]
  have away0 : ∀ q, ¬ own.whole q → ¬ Library.Stack 528 s q → w0.V q = memory s q := fun q outside noS =>
    (behind0.same q (fun ch => outside (onlyOwn (base := base) (own := own) (v := v0) (h := []) incl q ch))
      fun h => noS (Library.lent_in (F := 16) spZ0 h)).trans (far0 q noS)
  have clearC : ∀ {v h} (q : BitVec 64), (one.contract model header.caller base own h).Changes v q → ¬ IsaWitness.Release.Export.Entry.CallSafety.Claim.Library.Frame 16 s q := fun {v h} q c f =>
    separate _ stackArea q (Library.frame_stack (room := 512) f)
      (onlyOwn (base := base) (own := own) (v := v) (h := h) incl q c)
  have back0_29 := behind0.slot (F := 16) (s := s) spZ0 small (clearC (v := v0) (h := [])) (by decide) slot29
  have back0_30 := behind0.slot (F := 16) (s := s) spZ0 small (clearC (v := v0) (h := [])) (by decide) slot30
  have follows0 : header.Follows base own E (exactly value) s m [⟨0,v0,d0,.none⟩] := by
    refine ⟨trivial,fun _ => ⟨⟨0,by decide⟩, ([s.regs.gpr[0].toNat], (), ⟨(),(),(),(),(),(),()⟩), rfl, rfl, ?_,rfl,⟨(),(),(),(),(),(),()⟩,finds,trivial,trivial,rfl,rfl,rfl⟩⟩
    change [s.regs.gpr[0].toNat] = [(v0.regs.gpr[0].extractLsb' 0 64).toNat]
    rw [ent0.reg 0 (by decide) (by decide),arg0]
    simp
  have spW := (behind0.sp.trans spZ0).trans (BitVec.add_zero _).symm
  have accW := FrameSlots.grantAt grant 0 16 8 (by decide) (by decide) (by decide) spW
  have align := FrameSlots.aligned grant 0 (by decide) spW
  refine Rest.own (path1.body l good det s _ w0 s.regs.gpr[29] s.regs.gpr[30]
    (wide accW.1) align (FrameSlots.readPair grant (by decide) spW back0_29 back0_30)) ?_
  let u := path1.out (image base) w0 s.regs.gpr[29] s.regs.gpr[30]
  have spEnd : u.sp = s.regs.SP_EL0 := (FrameSlots.move spW (by decide +kernel)).trans (FrameSlots.top _ _).symm
  have result0 : u.g[0] = d0.regs.gpr[0] + 1 := by
    change (((w0.g.setIfInBounds 0 _).setIfInBounds 29 _).setIfInBounds 30 _)[0] = _
    rw [Vector.getElem_setIfInBounds_ne _ (by decide), Vector.getElem_setIfInBounds_ne _ (by decide), Vector.getElem_setIfInBounds_self, Transfer.addImm _ _ _ 0 0 1 (by decide), same0] <;> rfl
  have saved : ∀ j (hj : j < 31), 19 ≤ j → u.g[j] = s.regs.gpr[j] := by
    intro j hj ge
    change (((w0.g.setIfInBounds 0 _).setIfInBounds 29 _).setIfInBounds 30 _)[j] = _
    by_cases h30 : j = 30
    · subst j; simp
    by_cases h29 : j = 29
    · subst j; simp
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    refine (behind0.saved j hj ge h30).trans ((keep0 j hj (by omega) h29).trans ?_)
    rfl
  refine Rest.finish good det (Layout.checkedRet l (i := 10) (by decide +kernel)) low link (saved 30 (by decide) (by decide)) fun t stop floats snap =>
    done [⟨0,v0,d0,.none⟩] t used0
      (finish [⟨0,v0,d0,.none⟩] t u _ stop floats snap spEnd saved away0 follows0 rfl result0)

theorem works : ∀ c : Unit, Load.All .anywhere fun base => WorksJoint header models base allowed (fun _ _ => 528) none ((fun _ => exactly value) c) := by
  intro _ base page _
  refine ⟨nofun, ?_⟩
  intro plan E s l good det start own hid m hs prem
  obtain ⟨_, ⟨assume0, _⟩, _, given, ok, lent, apart, lib, sep, _⟩ := prem
  obtain ⟨steady, starts⟩ := lib rfl
  have incl : ∀ k q, own.bytes k q → own.whole q :=
    fun k q b => (starts q).mpr ((steady rfl [] k).1 q |>.mp b)
  refine Rest.ends (far := one.far base own s) (more := []) start (startSnap s) fun low link => ?_
  exact walk page l good det start own m given ok (lent (by show 528 ≠ 0; decide)) apart incl (sep rfl) assume0 low link (fun _ _ _ h => h)

end CertiFFI.Card.Tests.Pointed.OpenIt
end
