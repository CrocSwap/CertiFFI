/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointLentHeap
import OpenDoor.copy_size
import OpenDoor.copy_size.Paths
import CertiFFI.Card.Entry.CallSafety.LibraryByHand
import CertiFFI.Card.Entry.CallSafety.TransferOps
import CertiFFI.Card.Entry.CallSafety.JointBranch
import CertiFFI.Card.Entry.CallSafety.MemoryValues
noncomputable section
namespace OpenDoor.copy_size
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open KitMem (InFootX Untagged)
open IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
open Steps.copy_size

/- The box holds first and count. `find` knows where the item with this key is: key, name, size, used, 24 bytes of it. -/
abbrev box : Block := ⟨.reg 0, 16, 8, [⟨0,8,1,[]⟩, ⟨8,8,1,[]⟩], .read, false, false⟩
abbrev finding : Described := { blocks := [box], inputs := [⟨1, 0, 64, []⟩], answer := .bits 0 0 64, allowed := fun _ _ => True }
abbrev find : Assumption := { entry := .at_ 0x10000120, room := 0, calls := [0x100001f4], says := .described finding, lends := [{ at_ := .result, size := 24, align := 8 }] }

abbrev making : Described := { library := true, inputs := [⟨0,0,64,[]⟩], answer := .bits 0 0 64, allowed := fun x _ => x.x 0 = 16#64 }
abbrev make : Assumption := { entry := .at_ 0x10000144, room := 0, calls := [0x10000204], outside := .system (.told [] 16), says := .dealing making [] }
abbrev header : Header := { code := fun _ => code, blocks := [box], inputs := [⟨1, 0, 64, []⟩], assumed := [find, make], listed := [0], free18 := true, kept := 18, answer := .bits 0 0 64 }

/-- Nothing is promised of the answer. -/
def model : finding.Model := fun _ _ out => out.fresh = []

def makeModel : making.Dealing := fun _ _ out gone =>
  gone = [] ∧ (out = ⟨0#64, (), ⟨(), (), (), (), (), ()⟩, []⟩ ∨
    ∃ p : BitVec 64, p ≠ 0#64 ∧ out = ⟨p, (), ⟨(), (), (), (), (), ()⟩, [⟨p, List.replicate 16 none⟩]⟩)
def models : Models header.assumed := (model, makeModel, ())

def packed (x : BitVec 32) (key : BitVec 64) (j : Nat) :=
  (KitStp.stpLE (x.setWidth 64) key).extractLsb' (8*j) 8
def copied (p : BitVec 64) (x : BitVec 32) (key : BitVec 64) : Fresh :=
  ⟨p, (List.range 16).map (fun i => some (packed x key i))⟩
def answer (x : BitVec 64) (new : List Fresh) : End header :=
  .returns ⟨x, (), ⟨((), ()), (), (), (), (), ()⟩, new⟩ [] []
/-- Only find is listed. A successful copy holds its size and the original key. -/
def value (c : header.Seen) (m : header.Held) (e : End header) : Prop :=
  match c.replies with
  | [] => e = .asks ⟨0, show 0 < 2 by decide⟩ ([(c.x 1).toNat], (), ⟨(m.blocks.1, ()), (), (), (), (), (), ()⟩)
  | r :: _ => e = answer 0 [] ∨ (r.x0 ≠ 0#64 ∧ ∃ p size, p ≠ 0#64 ∧
      r.lent header 0 16 4 = some size ∧ e = answer p [copied p size (c.x 1)])

theorem sound : header.sound 32 = true := by decide +kernel

theorem fair : Says.Fair (.described finding) model := by
  refine ⟨nofun, fun _ _ _ => ⟨⟨⟨0#64, (), ⟨((), ()), (), (), (), (), ()⟩, []⟩, rfl⟩, fun _ _ => ⟨⟨nofun, trivial⟩, ⟨trivial, trivial⟩, trivial⟩⟩, ?_⟩
  intro c c' m m' _ _ _ _ _ _ _
  exact ⟨rfl, rfl⟩

abbrev input (z : Contents box.parts) : Held finding.blocks finding.arrays finding.vars finding.errno finding.coded := ⟨(z, ()), (), (), (), (), (), ()⟩

theorem owes {E : Env} {v : State} {own : Own} {z : Contents box.parts}
    (g : BlockGiven box E v z) (clear : ∀ q, Claim.bytes (box.base v) 16 q → ¬ own.bytes [] q) : (find.contract model header.caller 0 own []).Owes 0 E v := by
  refine ⟨⟨fun w hw => by cases List.mem_singleton.mp hw; exact .inl rfl, nofun, input z, ⟨⟨g, trivial⟩, trivial, trivial, trivial, trivial, trivial⟩, ?_, ?_⟩, trivial⟩
  case refine_2 =>
    intro _ a ma q b
    rcases List.mem_cons.mp ma with rfl | ma
    · obtain ⟨j,hj,_⟩ := b; exact absurd hj (Nat.not_lt_zero _)
    cases List.mem_singleton.mp ma
    exact clear q b
  intro i j _ hj lt
  have : j < 2 := hj
  obtain rfl : i = 0 := by omega
  obtain rfl : j = 1 := by omega
  exact .inr (.inl fun _ _ => Nat.zero_le _)

theorem changes {v : State} {own : Own} {h : History} (q : BitVec 64) :
    ¬ (find.contract model header.caller 0 own h).Changes v q := by
  rintro ((⟨no, _⟩ | ⟨_, _, _, a, ha, w, _⟩) | no)
  · cases no
  · cases List.mem_singleton.mp ha; cases w
  · exact no

/- Passing the box to find after saving x29 and x30. -/
theorem passBox {E : Env} {s v : State} {z : Contents box.parts}
    (src : BlockGiven box E s z) (walk : Walks (seeReset s) (seeReset v))
    (eq : box.base v = box.base s) (same : Versions.SameOn (memory s) (memory v) (box.base s) 16) :
    BlockGiven box E v z := by
  refine ⟨by rw [eq]; exact src.some, by rw [eq]; exact src.low, by rw [eq]; exact src.aligned, ?_, fun no => (no rfl).elim⟩
  intro _
  rw [eq]
  obtain ⟨rd, view, valid⟩ := src.read (.inl rfl)
  refine ⟨⟨⟨rd.low, fun j hj => walk.normal (rd.normal j hj)⟩, ?_⟩, Holds.carry same _ _ (by decide) view, valid⟩
  intro j hj
  exact (congrArg Option.isSome (same j hj)).trans (rd.present j hj)

theorem apartAt {as_ : List Area} (sep : ApartAll [] as_) (i j : Nat)
    (hi : i < as_.length) (hj : j < as_.length) (lt : i < j) (w : as_[i].written = true) :
    Versions.Apart as_[i].start as_[i].size as_[j].start as_[j].size := by
  rcases sep i j hi hj lt with h | h | h | h
  · exact absurd (w.symm.trans h.1) (by decide)
  · exact h
  · cases h.1
  · cases h

variable {E : Env} {s : State} {own : Own} {plan : AccessPlan}
abbrev frameBase (s : State) := s.regs.SP_EL0 - BitVec.ofNat 64 32
abbrev entryOut (s : State) := path0.out image (initial s)
/-! ## The stack -/
theorem loc0 (s : State) : (initial s).sp + LoadStore.StpPre.offset ⟨1, 124, 30, 31, 29⟩ = frameBase s + BitVec.ofNat 64 0 :=
  FrameSlots.move (FrameSlots.top _ 32) (by decide +kernel)
theorem stack_at (s : State) : (entryOut s).sp = frameBase s := (loc0 s).trans (BitVec.add_zero _)
theorem loc3 (s : State) : baseOf (path0.after1 image (initial s)).g (path0.after1 image (initial s)).sp 31 + BitVec.ofInt 64 16 = frameBase s + BitVec.ofNat 64 16 :=
  FrameSlots.move (loc0 s) (by decide +kernel)

structure Slots (s : State) (V : Bytes) : Prop where
  fp : Saved.Spill V (frameBase s + BitVec.ofNat 64 0) 8 s.regs.gpr[29]
  lr : Saved.Spill V (frameBase s + BitVec.ofNat 64 8) 8 s.regs.gpr[30]
  x19 : Saved.Spill V (frameBase s + BitVec.ofNat 64 16) 8 s.regs.gpr[19]
  x20 : Saved.Spill V (frameBase s + BitVec.ofNat 64 24) 8 s.regs.gpr[20]
theorem entry_memory (s : State) : Slots s (entryOut s).V ∧ Versions.Effect (memory s) (entryOut s).V (frameBase s) 32 := by
  have saved := FrameSlots.storePair (V := (initial s).V)
    ((Versions.storeReg (initial s).g 29 (by decide)).trans rfl)
    ((Versions.storeReg (initial s).g 30 (by decide)).trans rfl) (loc0 s)
  have a : (path0.after1 image (initial s)).g[19] = s.regs.gpr[19] := by
    change (s.regs.gpr.setIfInBounds 29 _)[19] = _
    simp
  have b : (path0.after1 image (initial s)).g[20] = s.regs.gpr[20] := by
    change (s.regs.gpr.setIfInBounds 29 _)[20] = _
    simp
  have pair := FrameSlots.storePair (V := (path0.after1 image (initial s)).V)
    ((Versions.storeReg _ 19 (by decide)).trans a)
    ((Versions.storeReg _ 20 (by decide)).trans b) (loc3 s)
  have view : (entryOut s).V = patch (path0.after1 image (initial s)).V
      (baseOf (path0.after1 image (initial s)).g (path0.after1 image (initial s)).sp 31 + BitVec.ofInt 64 16) 16
      (fun j => (KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 19 (KitL1.onGpr (path0.after1 image (initial s)).g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 20 (KitL1.onGpr (path0.after1 image (initial s)).g))).extractLsb' (8 * j) 8) := rfl
  rw [view]
  refine ⟨⟨FrameSlots.carry saved.1 (by decide) (by decide) (loc3 s) _, FrameSlots.carry saved.2 (by decide) (by decide) (loc3 s) _,
    pair.1, pair.2⟩, ?_⟩
  refine FrameSlots.effect ?_ (by decide) (by decide) (loc3 s) _
  have v : (path0.after1 image (initial s)).V = patch (initial s).V ((initial s).sp + LoadStore.StpPre.offset ⟨1,124,30,31,29⟩) 16
      (fun j => (KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 29 (KitL1.onGpr (initial s).g)) (IsaWitness.Forms.Impl.LdstKit.storeData 64 30 (KitL1.onGpr (initial s).g))).extractLsb' (8 * j) 8) := rfl
  rw [v]
  exact FrameSlots.effect (fun _ _ => rfl) (by decide) (by decide) (loc0 s) _
theorem Slots.after {out w : StateSnap} {changes : BitVec 64 → Prop} (h : Slots s out.V) (after : AfterHeap 0 out changes w) (sp : out.sp = frameBase s)
    (grant : ByteBudget E s (frameBase s) 32) (clear : ∀ q, changes q → ¬ InFootX (frameBase s) 32 q) : Slots s w.V :=
  ⟨after.slot sp grant (by decide) clear (by decide) h.fp, after.slot sp grant (by decide) clear (by decide) h.lr, after.slot sp grant (by decide) clear (by decide) h.x19, after.slot sp grant (by decide) clear (by decide) h.x20⟩

abbrev calls (s : State) (own : Own) := [find.far 0 own s, make.far 0 own s]
abbrev areas (s : State) (own : Own) (m : header.Held) := header.allAreas 0 s () 32 m ++ header.errnoArea own
abbrev touch (s : State) (own : Own) (m : header.Held) := header.scopeAll (areas s own m) []
theorem noFar (only : OnlyThese plan [code]) : NoFar plan (calls s own) := by
  intro f mf x row
  obtain ⟨c, mc, i, hi, e⟩ := only _ _ row
  obtain rfl := List.mem_singleton.mp mc
  rcases List.mem_cons.mp mf with rfl | h
  · exact (show ∀ j : Fin code.text.count, (0x10000120#64) ≠ Layout.pc code.pc code.text j by decide +kernel) ⟨i,hi⟩ e
  obtain rfl := List.mem_singleton.mp h
  exact (show ∀ j : Fin code.text.count, (0x10000144#64) ≠ Layout.pc code.pc code.text j by decide +kernel) ⟨i,hi⟩ e

theorem mkChanges {v : State} {h : History} (q : BitVec 64)
    (hit : (make.contract makeModel header.caller 0 own h).Changes v q) : own.bytes h q := by
  rcases hit with (⟨_, lib⟩ | ⟨_, _, _, a, ma, _⟩) | ⟨x,mx,_⟩
  · exact lib
  · cases ma
  · cases mx

def nothing : Held making.blocks making.arrays making.vars making.errno making.coded :=
  ⟨(), (), (), (), (), (), ()⟩
theorem mkFinds {v : State} {h : History} (x : v.regs.gpr[0] = 16#64) : making.Finds 0 own h E v nothing :=
  ⟨trivial, trivial, trivial, trivial, trivial, x⟩
theorem mkOwes {v : State} {h : History} (x : v.regs.gpr[0] = 16#64) :
    (make.contract makeModel header.caller 0 own h).Owes 0 E v := by
  refine ⟨⟨⟨fun w hw => by cases List.mem_singleton.mp hw; exact .inl rfl, nofun, nothing, mkFinds x, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro i j hi hj lt; have : j < 1 := hj; omega
  · intro _ a ma q b; cases List.mem_singleton.mp ma; obtain ⟨j,hj,_⟩ := b; exact absurd hj (Nat.not_lt_zero _)
  · intro _ _ a ma; cases ma
  · exact ⟨nofun, by simp⟩

def restored (g : Vector (BitVec 64) 31) (s : State) :=
  (((g.setIfInBounds 19 s.regs.gpr[19]).setIfInBounds 20 s.regs.gpr[20]).setIfInBounds 29 s.regs.gpr[29]).setIfInBounds 30 s.regs.gpr[30]
theorem restored_regs {g : Vector (BitVec 64) 31} (same : ∀ j (hj : j < 31), 21 ≤ j → j < 29 → g[j] = s.regs.gpr[j]) :
    (restored g s)[0] = g[0] ∧ ∀ j (hj : j < 31), 19 ≤ j → (restored g s)[j] = s.regs.gpr[j] := by
  unfold restored
  refine ⟨by simp, fun j hj lo => ?_⟩
  by_cases a : j = 19
  · subst j; simp
  by_cases h : j = 20
  · subst j; simp
  by_cases b : j = 29
  · subst j; simp
  by_cases c : j = 30
  · subst j; simp
  simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
  exact same j hj (by omega) (by omega)

abbrev outside (s : State) (own : Own) (V : Bytes) :=
  ∀ q, Untagged q → (memory s q).isSome = true → ¬ own.whole q → ¬ Library.Stack (32+0) s q → V q = memory s q
variable {m : header.Held} {h : History} {origin : State}
theorem finish {f : StateSnap} {g : Vector (BitVec 64) 31} {r : BitVec 64} {fresh : List Fresh}
    (l : Loaded image plan E) (good : E.Safe) (det : CodeDet E.code) (low : E.ret.toNat < 2^55) (link : s.regs.gpr[30] = E.ret)
    (fg : f.g = restored g s) (same : ∀ j (hj : j < 31), 21 ≤ j → j < 29 → g[j] = s.regs.gpr[j]) (f0 : g[0] = r)
    (fsp : f.sp = s.regs.SP_EL0) (far : outside s own f.V)
    (ask : header.Follows 0 own E value s m h)
    (val : value (header.seen s (header.replies own h)) m (answer r fresh))
    (news : fresh.map (fun f => (f.at_, f.bytes.length)) = header.news h)
    (inside : ∀ a ∈ fresh, Usable origin a.at_ a.bytes.length ∧ (∀ i < a.bytes.length, (f.V (a.at_ + BitVec.ofNat 64 i)).isSome = true) ∧ ∀ (i : Nat) (x : BitVec 8), a.bytes[i]? = some (some x) → f.V (a.at_ + BitVec.ofNat 64 i) = some x) :
    HeapRest plan E (touch s own m) (calls s own) own (fun h t => (header.vectors.any = true → Simd.Enabled t) ∧ (true = true → header.Follows 0 own E value s m h) ∧ ∃ e, value (header.seen s (header.replies own h)) m e ∧ (true = true → header.Arrives 0 E s t e) ∧
      header.Holds 0 s own m 32 (header.allAreas 0 s () 32 m ++ header.errnoArea own) [] h t e) s origin h (site image 16) f := by
  obtain ⟨g0, regs⟩ := restored_regs same
  refine HeapRest.finish good det (Layout.checkedRet l (i := 16) (by decide +kernel)) low (by rw [fg]; exact (regs 30 (by decide) (by decide)).trans link) ?_
  intro endState stop floats stays snap
  classical
  let V : Bytes := fun q => if KitMem.Untagged q then f.V q else memory s q
  have at_low {q : BitVec 64} (lo : KitMem.Untagged q) : V q = f.V q := ite_eq_left lo
  have view (q : BitVec 64) (lo : KitMem.Untagged q) : memory endState q = f.V q := snap.2.2.2.2 q lo
  refine ⟨nofun, fun _ => ask, _, val, fun _ => ⟨stop, floats⟩, restored g s, V, ⟨?_, ?_, ?_⟩, ?_, ?_, by simp [AllPoint], ?_, nofun, trivial, trivial, ?_, ⟨.inl rfl, trivial⟩, trivial, trivial, trivial, trivial, trivial⟩
  · rw [news]
  · exact .refl _
  · intro f mf
    obtain ⟨use, there, bytes⟩ := inside f mf
    refine ⟨Walks.usable snap.1 use fun i hi => ?_, fun i x hx => ?_⟩
    · rw [view _ (Library.untagged_at use.read.low hi)]
      exact there i hi
    · have hi : i < f.bytes.length := (List.getElem?_eq_some_iff.mp hx).1
      rw [at_low (Library.untagged_at use.read.low hi)]
      exact bytes i x hx
  · exact ⟨stays.trans (.ofWalks snap.1), snap.2.1.trans fg, snap.2.2.1.trans fsp, trivial, fun q lo => (view q lo).trans (at_low lo).symm⟩

  · intro j hj ge ne; exact regs j hj (by have : 18 ≤ j := ge; omega)
  · show reg 64 _ 0 = r
    exact g0.trans f0
  · intro q has away no
    by_cases lo : Untagged q
    · rw [at_low lo]
      exact far q lo has (fun wh => by obtain ⟨_,h,_⟩ := no rfl wh; cases h)
        (fun x => away _ (List.mem_append_left _ List.mem_cons_self) rfl x)
    · exact ite_eq_right lo

theorem regsA (s : State) : ∃ v, (entryOut s).g = (s.regs.gpr.setIfInBounds 29 v).setIfInBounds 20 s.regs.gpr[1] := by
  have one : (path0.after2 image (initial s)).g[1] = s.regs.gpr[1] := by
    change (s.regs.gpr.setIfInBounds 29 _)[1] = _
    simp
  unfold entryOut path0.out path0.after3
  erw [Transfer.copyX _ _ _ (by decide), one]
  exact ⟨_,rfl⟩
theorem mov16 (g : Vector (BitVec 64) 31) : KitL1.moveWideG .MoveWideOp_Z ⟨1, 0, 16, 0⟩ g = 16#64 := by
  change KitL1.moveWideG .MoveWideOp_Z ⟨1, 0, 16, 0⟩ (Vector.replicate 31 0) = 16#64
  decide +kernel
theorem second (w : StateSnap) : (path2.out image w).g = (w.g.setIfInBounds 19 w.g[0]).setIfInBounds 0 16#64 := by
  unfold path2.out path2.after7
  rw [mov16]
  unfold path2.after6 path2.after5
  rw [Transfer.copyX _ _ _ (by decide)]
  rfl

theorem ret1 (s : State) (w : StateSnap) :
    (path1.out image w s.regs.gpr[19] s.regs.gpr[20] s.regs.gpr[29] s.regs.gpr[30]).g =
    restored ((w.g.setIfInBounds 19 w.g[0]).setIfInBounds 0 w.g[0]) s := by
  have first : (path1.after5 image w).g = w.g.setIfInBounds 19 w.g[0] := by
    unfold path1.after5
    rw [Transfer.copyX _ _ _ (by decide)]
    rfl
  have last : (path1.after13 image w).g = (w.g.setIfInBounds 19 w.g[0]).setIfInBounds 0 w.g[0] := by
    unfold path1.after13
    rw [Transfer.copyX _ _ _ (by decide)]
    unfold path1.after6; dsimp only
    erw [first, Vector.getElem_setIfInBounds_self]
    rfl
  exact congrArg (fun g => restored g s) last

theorem ret3 (s : State) (w : StateSnap) :
    (path3.out image w s.regs.gpr[19] s.regs.gpr[20] s.regs.gpr[29] s.regs.gpr[30]).g =
    restored ((w.g.setIfInBounds 19 w.g[0]).setIfInBounds 0 w.g[0]) s := by
  have first : (path3.after12 image w).g = w.g.setIfInBounds 19 w.g[0] := by
    unfold path3.after12
    rw [Transfer.copyX _ _ _ (by decide)]
    rfl
  have last : (path3.after13 image w).g = (w.g.setIfInBounds 19 w.g[0]).setIfInBounds 0 w.g[0] := by
    unfold path3.after13
    rw [Transfer.copyX _ _ _ (by decide)]
    erw [first, Vector.getElem_setIfInBounds_self]
    rfl
  exact congrArg (fun g => restored g s) last

theorem ret4 (s : State) (w : StateSnap) (size : BitVec 32) :
    (path4.out image w size s.regs.gpr[19] s.regs.gpr[20] s.regs.gpr[29] s.regs.gpr[30]).g =
    restored (((path4.after11 image w size).g.setIfInBounds 19 (path4.after11 image w size).g[0]).setIfInBounds 0 (path4.after11 image w size).g[0]) s := by
  have first : (path4.after12 image w size).g = (path4.after11 image w size).g.setIfInBounds 19 (path4.after11 image w size).g[0] := by
    unfold path4.after12
    rw [Transfer.copyX _ _ _ (by decide)]
    rfl
  have last : (path4.after13 image w size).g = ((path4.after11 image w size).g.setIfInBounds 19 (path4.after11 image w size).g[0]).setIfInBounds 0 (path4.after11 image w size).g[0] := by
    unfold path4.after13
    rw [Transfer.copyX _ _ _ (by decide)]
    erw [first, Vector.getElem_setIfInBounds_self]
    rfl
  exact congrArg (fun g => restored g s) last

theorem works : WorksJoint header models 0 (fun _ _ => True) (fun _ _ => 32) none value := by
  refine ⟨nofun, ?_⟩
  intro plan E s l good det start own hid m hs prem
  obtain ⟨_, ⟨assume1, assume2, _⟩, _, ⟨_, _, _, _, _, blocks, _⟩, _, lent, apart, library, away, init, _⟩ := prem
  obtain ⟨heap, only⟩ := init rfl
  have nf := noFar (s := s) (own := own) only
  have within := (library rfl).2.within
  have clear : ∀ q, Library.Stack (32+0) s q → ¬ own.whole q := away rfl _ List.mem_cons_self
  have clearB : ∀ q, Claim.bytes (box.base s) 16 q → ¬ own.whole q :=
    away rfl _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have src : BlockGiven box E s m.blocks.1 := blocks.1
  have sep : ApartAll [] [⟨true, below s 32, 32⟩, ⟨false, box.base s, 16⟩] := apart
  have clearBox : Versions.Apart (below s 32) 32 (box.base s) 16 := apartAt sep 0 1 (by simp) (by simp) (by decide) rfl
  have stack : StackGiven (32 + 0) E s := lent (show (32 : Nat) ≠ 0 by decide)
  have grant := Library.StackGiven.frame stack (by decide) (by decide)
  have stackArea : (⟨true, below s 32, 32⟩ : Area) ∈ header.allAreas 0 s hid 32 m := List.mem_cons_self ..
  have wide : ∀ {h : History} {p : BitVec 64} {n a : Nat}, CertiFFI.Card.Interrupt.SpanAt (InFootX (s.regs.SP_EL0 - BitVec.ofNat 64 32) 32) p n a →
      CertiFFI.Card.Interrupt.SpanAt (header.scopeAll (header.allAreas 0 s hid 32 m ++ header.errnoArea own) hs h) p n a := fun h =>
    ⟨h.low, h.aligned, fun i hi => .inl (.inl ⟨⟨_, List.mem_append_left _ stackArea, Library.frame_stack (F := 32) (room := 0) (h.covers i hi)⟩, fun ⟨_,a,_⟩ => (List.not_mem_nil a).elim⟩)⟩

  intro n ours all _ low link
  refine HeapRest.start (own := own) (scope := touch s own m) (fars := calls s own) start (startSnap s) ?_
  have a0 := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) (loc0 s)
  have a2 := FrameSlots.grantAt grant 16 16 8 (by decide) (by decide) (by decide) (loc3 s)
  refine HeapRest.path nf (path0.body (img := image) l good det s _ (initial s) (wide a0.1)
    (FrameSlots.aligned grant 2 (by decide) (FrameSlots.top _ 32)) a0.2 (wide a2.1)
    (FrameSlots.aligned grant 0 (by decide) (loc0 s)) a2.2) ?_
  let a := entryOut s
  obtain ⟨fp, regA⟩ := regsA s
  have regsA : ∀ j (hj : j < 31), j ≠ 29 → j ≠ 20 → a.g[j] = s.regs.gpr[j] := by
    intro j hj ne ne'
    unfold a; rw [regA]; simp [Ne.symm ne, Ne.symm ne']
  have spA := stack_at s
  obtain ⟨slotsA, mem⟩ := entry_memory s
  have far := Library.outside_frame (room := 0) mem
  have found : ∀ v, PathCall.Entry E (0 + BitVec.ofNat 64 0x10000120) (0 + BitVec.ofNat 64 0x100001f4) s a v →
      BlockGiven box E v m.blocks.1 := fun v ent =>
    passBox src ent.regs.walks ((ent.regs.regs 0 (by decide) (by decide)).trans (regsA 0 (by decide) (by decide) (by decide)))
      fun j hj => (ent.snap.2.2.2.2 _ (Library.untagged_at src.low hj)).trans (mem.keep clearBox j hj)
  -- bl find
  have at3 : site image 4 = 0 + BitVec.ofNat 64 0x100001f4 := by decide +kernel
  have at4 : 0 + BitVec.ofNat 64 0x100001f4 + 4#64 = site image 5 := by decide +kernel
  have start_ : (0 + BitVec.ofNat 64 0x10000120 : BitVec 64) ≠ 0#64 := by decide
  obtain ⟨there, _, holds1⟩ := assume1.holds start_
  have old1 := Library.Site.of (library := [0 + BitVec.ofNat 64 0x10000120]) (target := 0 + BitVec.ofNat 64 0x10000120) (i := 4) l good (by decide +kernel) there (List.mem_cons_self ..) stack spA (by decide) (by decide) (by decide)
  rw [show Layout.pc (header.code 0).pc (header.code 0).text 4 = 0 + BitVec.ofNat 64 0x100001f4 from at3] at old1
  rw [at3]

  refine HeapRest.call_also (k := 0) (c := find.contract model header.caller 0 own []) (distance := 0x10000120)
    (f := find.far 0 own s)
    (Also := fun v d r => r = Dealt.none ∧ ∀ b ∈ find.lent d, LentWell own [⟨0, v, d, r⟩] (header.writes own (areas s own m) [] [⟨0, v, d, r⟩]) d b)
    good det old1 rfl rfl rfl rfl (List.mem_map.mpr ⟨_,List.mem_singleton.mpr rfl,rfl⟩)
    (fun q l => clear q (Library.lent_in spA l)) heap.tidy within ?_ ?_ ?_
  · intro v came due pay _
    have a1 := holds1 .call 0x100001f4 (List.mem_singleton.mpr rfl) [] v came due pay (fun _ q c => (changes q c).elim)
    exact ⟨a1.1, fun d r ret => ⟨(a1.2 d r ret).1, ret.2, fun b mem =>
      assume1.well (how := .call) (d := 0x100001f4) start_ (List.mem_singleton.mpr rfl) came due pay (fun _ q c => (changes q c).elim) ret mem⟩⟩
  · intro v ent
    refine ⟨owes (found v ent) ?_, trivial, fun q c => (changes q c).elim⟩
    have eq : box.base v = box.base s := (ent.regs.regs 0 (by decide) (by decide)).trans (regsA 0 (by decide) (by decide) (by decide))
    rw [eq]; exact fun q hit x => clearB q hit (within q x)
  intro v1 d1 r1 w1 ent1 _ goes1 extra1 same1 plain1 behind1
  obtain ⟨rfl, well1⟩ := extra1
  rw [at4]
  have asked : header.Follows 0 own E value s m [⟨0, v1, d1, .none⟩] := by
    refine ⟨trivial, fun _ => ⟨⟨0, by decide⟩, _, rfl, rfl, ?_, rfl, input m.blocks.1, ⟨⟨found v1 ent1, trivial⟩, trivial, trivial, trivial, trivial, trivial⟩, ⟨rfl, trivial⟩, trivial, rfl, rfl, rfl⟩⟩
    have key : v1.regs.gpr[1] = s.regs.gpr[1] := (ent1.regs.regs 1 (by decide) (by decide)).trans (regsA 1 (by decide) (by decide) (by decide))
    show [(Claim.reg 64 s.regs.gpr 1).toNat] = [((Claim.reg 64 v1.regs.gpr 1).extractLsb' 0 64).toNat]
    have same : Claim.reg 64 v1.regs.gpr 1 = Claim.reg 64 s.regs.gpr 1 := by simp [Claim.reg, key]
    rw [same]; simp

  have back1 := slotsA.after behind1 spA grant (fun q c => (changes q c).elim)
  have far1 : outside s own w1.V := behind1.far spA (fun q c => (changes q c).elim) (fun q _ _ _ => far q)
  have saved1 : ∀ j (hj : j < 31), 21 ≤ j → j < 29 → w1.g[j] = s.regs.gpr[j] :=
    fun j hj lo hi => (behind1.saved j hj (by omega) (by omega)).trans (regsA j hj (by omega) (by omega))
  have sp1 := behind1.sp.trans spA
  have test : (path1.after5 image w1).g[0] = d1.regs.gpr[0] := by
    change (w1.g.setIfInBounds 19 _)[0] = _
    simp [same1]
  by_cases zero : d1.regs.gpr[0] = 0#64
  · refine HeapRest.grant grant (fun q hit => clear q (Library.frame_stack hit)) fun g => ?_
    have sp : w1.sp = frameBase s + BitVec.ofNat 64 0 := sp1.trans (BitVec.add_zero _).symm
    have loc : w1.sp + BitVec.ofInt 64 16 = frameBase s + BitVec.ofNat 64 16 := FrameSlots.move sp (by decide +kernel)
    have aa := FrameSlots.grantAt g 16 16 8 (by decide) (by decide) (by decide) loc
    have cc := FrameSlots.grantAt g 0 16 8 (by decide) (by decide) (by decide) sp
    refine HeapRest.path nf (path1.body (img := image) l good det d1 _ w1 s.regs.gpr[19] s.regs.gpr[20] s.regs.gpr[29] s.regs.gpr[30]
      ((CompareValue.cbzX (path1.after5 image w1).g 0 (by decide) rfl).trans (decide_eq_true (test.trans zero)))
      (wide aa.1) (FrameSlots.aligned g 0 (by decide) sp) (FrameSlots.readPair g (by decide) loc back1.x19 back1.x20)
      (wide cc.1) (FrameSlots.aligned g 0 (by decide) sp) (FrameSlots.readPair g (by decide) sp back1.fp back1.lr)) ?_
    refine finish l good det low link (ret1 s w1) ?_ ?_
      ((FrameSlots.move sp (by decide +kernel)).trans (FrameSlots.top _ _).symm) far1 asked (fresh := []) (r := 0) (.inl rfl) rfl (fun _ h => nomatch h)
    · intro j hj lo hi

      simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
      exact saved1 j hj lo hi
    ·
      simp [same1, zero]

  refine HeapRest.path nf (path2.body (img := image) l good det d1 _ w1
    ((CompareValue.cbzX (path2.after5 image w1).g 0 (by decide) rfl).trans (decide_eq_false (by erw [show (path2.after5 image w1).g[0] = d1.regs.gpr[0] from test]; exact zero)))) ?_
  let b := path2.out image w1
  let h1 : History := [⟨0,v1,d1,.none⟩]
  have tidy := goes1.tidy heap.tidy
  have within1 := goes1.within heap.tidy within trivial
  have at8 : site image 8 = 0 + BitVec.ofNat 64 0x10000204 := by decide +kernel
  have at9 : 0 + BitVec.ofNat 64 0x10000204 + 4#64 = site image 9 := by decide +kernel
  have aim : (0 + BitVec.ofNat 64 0x10000144 : BitVec 64) ≠ 0#64 := by decide
  obtain ⟨there2, _, holds2⟩ := assume2.holds aim
  have spB : b.sp = frameBase s := sp1
  have site2 := Library.Site.of (library := [0 + BitVec.ofNat 64 0x10000144]) (target := 0 + BitVec.ofNat 64 0x10000144) (i := 8) l good (by decide +kernel) there2 List.mem_cons_self stack spB (by decide) (by decide) (by decide)
  rw [show Layout.pc (header.code 0).pc (header.code 0).text 8 = 0 + BitVec.ofNat 64 0x10000204 from at8] at site2
  rw [at8]
  have arg16 : ∀ v, PathCall.Entry E (0 + BitVec.ofNat 64 0x10000144) (0 + BitVec.ofNat 64 0x10000204) d1 b v → v.regs.gpr[0] = 16#64 := by
    intro v ent; refine (ent.regs.regs 0 (by decide) (by decide)).trans ?_
    unfold b; rw [second]; simp
  refine HeapRest.callTells (k := 1) (distance := 0x10000144) (Also := fun v t r => make.says.Fits 0 own h1 v t r makeModel) (c := make.contract makeModel header.caller 0 own h1)
    (f := make.far 0 own s) good det site2 rfl rfl rfl rfl (List.mem_map.mpr ⟨_,List.mem_singleton.mpr rfl,rfl⟩)
    (fun q l => clear q (Library.lent_in spB l)) tidy within1 ?_ ?_ ?_
  · intro v came owed c _
    exact holds2 .call 0x10000204 (List.mem_singleton.mpr rfl) h1 v came owed c (fun _ q x => .inl (mkChanges q x))
  · intro v ent
    exact ⟨mkOwes (arg16 v ent), ⟨nofun, by simp⟩, fun q x => .inl (mkChanges q x)⟩
  intro v2 d2 r2 w2 ent2 _ goes2 fits same2 plain2 behind2 _
  rw [at9]
  let h2 : History := ⟨1,v2,d2,r2⟩ :: h1
  have asked2 : header.Follows 0 own E value s m h2 := ⟨asked, fun h => absurd h (by change ¬ (1:Nat) ∈ [0]; decide)⟩
  have back2 := Slots.after (out := b) (s := s) back1 behind2 spB grant fun q c hit =>
    clear q (Library.frame_stack hit) (within1 q (mkChanges q c))
  have far2 : outside s own w2.V := behind2.far spB (fun q c => within1 q (mkChanges q c)) far1
  have saved2 : ∀ j (hj : j < 31), 21 ≤ j → j < 29 → w2.g[j] = s.regs.gpr[j] := by
    intro j hj lo hi
    refine (behind2.saved j hj (by omega) (by omega)).trans ?_
    rw [second]; simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    exact saved1 j hj lo hi
  have sp2 := behind2.sp.trans spB
  obtain ⟨out, val, new, _, ans, _⟩ := Described.Deals.answer (c := ⟨1,v2,d2,r2⟩) fits goes2 (mkFinds (E := E) (arg16 v2 ent2))
  have news : header.news h2 = r2.new := by
    change r2.new ++ [] = _
    simp
  rcases val with ⟨_, rfl | ⟨p,nz,rfl⟩⟩
  · have ans0 : w2.g[0] = 0#64 := by rw [same2]; exact ans
    have news : [].map (fun f : Fresh => (f.at_, f.bytes.length)) = header.news h2 := new.symm.trans news.symm
    refine HeapRest.grant grant (fun q hit => clear q (Library.frame_stack hit)) fun g => ?_
    have sp : w2.sp = frameBase s + BitVec.ofNat 64 0 := sp2.trans (BitVec.add_zero _).symm
    have loc : w2.sp + BitVec.ofInt 64 16 = frameBase s + BitVec.ofNat 64 16 := FrameSlots.move sp (by decide +kernel)
    have aa := FrameSlots.grantAt g 16 16 8 (by decide) (by decide) (by decide) loc
    have cc := FrameSlots.grantAt g 0 16 8 (by decide) (by decide) (by decide) sp
    refine HeapRest.path nf (path3.body (img := image) l good det d2 _ w2 s.regs.gpr[19] s.regs.gpr[20] s.regs.gpr[29] s.regs.gpr[30]
      ((CompareValue.cbzX w2.g 0 (by decide) rfl).trans (decide_eq_true ans0))
      (wide aa.1) (FrameSlots.aligned g 0 (by decide) sp) (FrameSlots.readPair g (by decide) loc back2.x19 back2.x20)
      (wide cc.1) (FrameSlots.aligned g 0 (by decide) sp) (FrameSlots.readPair g (by decide) sp back2.fp back2.lr)) ?_
    refine finish l good det low link (ret3 s w2) ?_ ?_
      ((FrameSlots.move sp (by decide +kernel)).trans (FrameSlots.top _ _).symm) far2 asked2 (fresh := []) (r := 0) (.inl rfl) news (fun _ h => nomatch h)
    · intro j hj lo hi

      simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
      exact saved2 j hj lo hi
    ·
      simp [ans0]
  · have ans0 : w2.g[0] = p := by rw [same2]; exact ans
    have new' : r2.new = [(p,16)] := new
    have news' : header.news h2 = [(p,16)] := news.trans new'
    obtain ⟨_, k, fresh⟩ := goes2.one_block (p:=p) (n:=16) new'
    have whole : ∀ q, Claim.bytes p 16 q → own.whole q :=
      fun q hit => within1 q (fresh.outOf q (heap_prefix fresh.size.1 hit))
    have span : CertiFFI.Card.Interrupt.SpanAt (touch s own m h2) p 16 8 := by
      refine ⟨fresh.usable.read.low, ?_, fun i hi => .inl (.inr ⟨(p,16), List.mem_append_left _ ?_, i,hi,rfl⟩)⟩
      · have al : p.toNat % 16 = 0 := fresh.aligned
        omega
      · rw [news']; exact List.mem_cons_self
    have write : WriteNormalOK E d2 p 16 := Access.WriteGrant.writeNormalOK
      ⟨⟨fresh.usable.read.low, fresh.usable.read.normal⟩, fresh.usable.write, by
        rintro q ⟨i,hi,tag⟩
        obtain ⟨a,w,eq⟩ := heap.reach _ (whole _ ⟨i,hi,rfl⟩)
        exact ⟨a,w,tag.trans eq⟩⟩
    -- The earlier loan survives the allocator.
    have here_ : find.lent d1 = [(d1.regs.gpr[0] + BitVec.ofNat 64 0 - BitVec.ofNat 64 0, 24, 8)] := by
      rw [Assumption.lent_one (a := find) (plus := 0) (minus := 0) (size := 24) (align := 8) rfl d1]; exact ite_eq_right zero
    have well := well1 (d1.regs.gpr[0] + BitVec.ofNat 64 0 - BitVec.ofNat 64 0, 24, 8) (by rw [here_]; exact List.mem_singleton.mpr rfl)
    have near := Header.lent_now (H := header) (a := find) (c := ⟨0, v1, d1, .none⟩) (h := []) rfl (b := (d1.regs.gpr[0] + BitVec.ofNat 64 0 - BitVec.ofNat 64 0, 24, 8)) (by rw [here_]; exact List.mem_singleton.mpr rfl)
    have near2 := Header.lent_stays (c:=⟨1,v2,d2,r2⟩) near
    have stays : StaysFor (fun q => ¬ own.bytes h1 q ∨ Claim.bytes own.errno 4 q) d1 d2 :=
      (StaysFor.ofWalks ent2.snap.1).trans (goes2.2.2.2.1.weaken fun q hit => hit.imp_left fun no => ⟨no, fun ⟨x, mx, _⟩ => by
        have mx : x ∈ r2.gone := mx
        rw [show r2.gone = [] from goes2.none_gone] at mx; cases mx⟩)
    obtain ⟨size, word, load⟩ := well.loadAfter (out:=b) plain1 behind2 (fun q c => mkChanges q c)
      (fun q hit => .inl ⟨_,List.mem_append_left _ stackArea,rfl,Library.lent_in spB hit⟩) stays 16 4 (show 16 + 4 ≤ 24 by decide)
    have x19 : w2.g[19] = d1.regs.gpr[0] := by
      refine (behind2.saved 19 (by decide) (by decide) (by decide)).trans ?_
      rw [second]; simp [same1]
    have key : w2.g[20] = s.regs.gpr[1] := by
      refine (behind2.saved 20 (by decide) (by decide) (by decide)).trans ?_
      rw [second]; simp
      refine (behind1.saved 20 (by decide) (by decide) (by decide)).trans ?_
      rw [regA]; simp
    have loc10 : baseOf (path4.after9 image w2).g (path4.after9 image w2).sp 19 + BitVec.ofInt 64 16 = d1.regs.gpr[0] + BitVec.ofNat 64 0 - BitVec.ofNat 64 0 + BitVec.ofNat 64 16 := by
      show w2.g[19] + _ = _
      rw [x19]; simp
    have loc11 : baseOf (path4.after10 image w2 size).g (path4.after10 image w2 size).sp 0 + BitVec.ofInt 64 0 = p := by
      change (w2.g.setIfInBounds 1 _)[0] + 0#64 = p
      simp [ans0]
    let o := path4.after11 image w2 size
    have patched : o.V = patch w2.V p 16 (packed size s.regs.gpr[1]) := by
      have x : (path4.after10 image w2 size).g[1] = size.setWidth 64 := by
        change (w2.g.setIfInBounds 1 _)[1] = _
        rw [Vector.getElem_setIfInBounds_self]
        exact Transfer.loadW size (by decide)
      have y : (path4.after10 image w2 size).g[20] = s.regs.gpr[1] := by
        change (w2.g.setIfInBounds 1 _)[20] = _
        simp [key]
      unfold o path4.after11
      erw [loc11, Versions.storeReg _ 1 (by decide), Versions.storeReg _ 20 (by decide), x, y]
      rfl
    have view : Versions.View o.V p 16 (packed size s.regs.gpr[1]) := by
      rw [patched]; exact Versions.View.ofPatch _ _ _ _ (by decide)
    have preserve (q : BitVec 64) (no : ¬ own.whole q) : o.V q = w2.V q := by
      rw [patched]; apply Versions.Effect.ofPatch
      apply Nat.le_of_not_gt; intro lt
      exact no (whole q ⟨(q-p).toNat, lt, by rw [BitVec.ofNat_toNat]; change q = p + (q - p); rw [BitVec.add_comm,BitVec.sub_add_cancel]⟩)
    have save {j : Nat} {x : BitVec 64} (fit : j+8 ≤ 32) (z : Saved.Spill w2.V (frameBase s + BitVec.ofNat 64 j) 8 x) :
        Saved.Spill o.V (frameBase s + BitVec.ofNat 64 j) 8 x :=
      z.carry fun i hi => preserve _ (clear _ (Library.frame_stack (F:=32) (room:=0) ⟨j + i,by omega,by rw [BitVec.ofNat_add, BitVec.add_assoc]⟩))
    have back4 : Slots s o.V := ⟨save (by decide) back2.fp, save (by decide) back2.lr, save (by decide) back2.x19, save (by decide) back2.x20⟩
    have far4 : outside s own o.V := fun q lo has no out => (preserve q no).trans (far2 q lo has no out)
    have inside : ∀ a ∈ [copied p size s.regs.gpr[1]], Usable d2 a.at_ a.bytes.length ∧ (∀ i < a.bytes.length, (o.V (a.at_ + BitVec.ofNat 64 i)).isSome = true) ∧ ∀ (i : Nat) (x : BitVec 8), a.bytes[i]? = some (some x) → o.V (a.at_ + BitVec.ofNat 64 i) = some x := by
      intro a ma
      cases List.mem_singleton.mp ma
      refine ⟨fresh.usable, fun i hi => ?_,fun i x hx => ?_⟩
      · exact (congrArg Option.isSome (view i hi)).trans rfl
      · have hi : i < 16 := (List.getElem?_eq_some_iff.mp hx).1
        simp [copied, hi] at hx
        exact hx ▸ view i hi
    have val : value (header.seen s (header.replies own h2)) m (answer p [copied p size s.regs.gpr[1]]) := by
      refine .inr ⟨zero,p,size,nz,?_,rfl⟩
      refine Reply.word_at (size := 24) (V := memory d1) (p := d1.regs.gpr[0] + BitVec.ofNat 64 0 - BitVec.ofNat 64 0) ?_ (by decide) word
      show (find.lentBytes d1)[0]? = _
      rw [Assumption.lentBytes_one (a := find) (plus := 0) (minus := 0) (size := 24) (align := 8) rfl d1 zero]; rfl
    have news : [copied p size s.regs.gpr[1]].map (fun f => (f.at_, f.bytes.length)) = header.news h2 := news'.symm
    refine HeapRest.grant grant (fun q hit => clear q (Library.frame_stack hit)) fun g => ?_
    have sp : w2.sp = frameBase s + BitVec.ofNat 64 0 := sp2.trans (BitVec.add_zero _).symm
    have loc : w2.sp + BitVec.ofInt 64 16 = frameBase s + BitVec.ofNat 64 16 := FrameSlots.move sp (by decide +kernel)
    have aa := FrameSlots.grantAt g 16 16 8 (by decide) (by decide) (by decide) loc
    have cc := FrameSlots.grantAt g 0 16 8 (by decide) (by decide) (by decide) sp
    refine HeapRest.path nf (path4.body (img := image) l good det d2 _ w2 size s.regs.gpr[19] s.regs.gpr[20] s.regs.gpr[29] s.regs.gpr[30]
      ((CompareValue.cbzX w2.g 0 (by decide) rfl).trans (decide_eq_false (by erw [ans0]; exact nz)))
      (by rw [loc10]; exact well.span near2 (show 16 + 4 ≤ 24 by decide) (show 4 ∣ 8 by decide) (by decide))
      (by rw [loc10]; exact load) (by rw [loc11]; exact span) (by rw [loc11]; exact write)
      (wide aa.1) (FrameSlots.aligned g 0 (by decide) sp) (FrameSlots.readPair g (by decide) loc back4.x19 back4.x20)
      (wide cc.1) (FrameSlots.aligned g 0 (by decide) sp) (FrameSlots.readPair g (by decide) sp back4.fp back4.lr)) ?_
    refine finish l good det low link (ret4 s w2 size) ?_ ?_
      ((FrameSlots.move sp (by decide +kernel)).trans (FrameSlots.top _ _).symm) far4 asked2 (fresh := [copied p size s.regs.gpr[1]]) (r := p) val news inside
    · intro j hj lo hi
      change (((w2.g.setIfInBounds 1 _).setIfInBounds 19 _).setIfInBounds 0 _)[j] = _
      simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
      exact saved2 j hj lo hi
    · change (((w2.g.setIfInBounds 1 _).setIfInBounds 19 _).setIfInBounds 0 ((w2.g.setIfInBounds 1 _)[0]))[0] = p
      simp [ans0]


end OpenDoor.copy_size
end

