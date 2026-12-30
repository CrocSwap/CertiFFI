/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Tests.JointClaim.Adds.Code
import CertiFFI.Card.Tests.JointClaim.Adds.Paths
import CertiFFI.Card.Entry.CallSafety.JointClaim
import CertiFFI.Card.Entry.CallSafety.JointClaimRules
import CertiFFI.Card.Entry.CallSafety.JointLocal
import CertiFFI.Card.Entry.CallSafety.JointBranch
import CertiFFI.Card.Entry.CallSafety.LibraryByHand
import CertiFFI.Card.Entry.CallSafety.TransferOps
import CertiFFI.Card.Entry.CallSafety.LoopScalar
/-! `adds` calls `add_to`, a function that is only DESCRIBED and that reads and CHANGES an array. Nobody has proved what `add_to` does.
What this example doesn't show: elements of more than 1 byte; an array in memory of the CALLER (here it lies in the function's own frame); two arrays at once; a length that comes from anything but a register.
Program: gcc -O2 -mgeneral-regs-only -fno-stack-protector -mbranch-protection=none -shared -fPIC -Wl,-z,now -o adds.so adds.c
Code.lean: python3 -m tools.open_door.listing --elf adds.so --function adds --out DIR
Paths.lean: python3 -m tools.open_door.paths --elf adds.so --function adds --assumed add_to --out DIR
In both only the names were changed. -/
noncomputable section

/-! ## Ends -/
section
/-! Our own example: `adds(n, first)` clears a buffer of 8 bytes in its own stack frame, lets `add_to` ADD `first`, `first` + 1, ... to the first `n` of them, and returns the first of them plus the last.
`add_to` is not proved: it is DESCRIBED, as a function that reads and changes an ARRAY whose length is an argument. -/
namespace CertiFFI.Card.Tests.Adds
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option autoImplicit false

abbrev Bytes8 : Type := List (BitVec (1 * 8))
/-- `n` bytes: `first`, `first` + 1, ..., each modulo 256. -/
def filled (n : Nat) (first : BitVec 64) : Bytes8 := (List.range n).map fun i => (first + BitVec.ofNat 64 i).setWidth (1 * 8)
theorem filled_length (n : Nat) (first : BitVec 64) : (filled n first).length = n := by simp [filled]

/-- Each byte of `xs`, plus the one of `filled` at the same place, modulo 256. -/
def added (xs : Bytes8) (first : BitVec 64) : Bytes8 := List.zipWith (· + ·) xs (filled xs.length first)
theorem added_length (xs : Bytes8) (first : BitVec 64) : (added xs first).length = xs.length := by
  unfold added
  rw [List.length_zipWith]
  exact (congrArg (min xs.length) (filled_length xs.length first)).trans (Nat.min_self _)
theorem added_zero (n : Nat) (first : BitVec 64) : added (List.replicate n 0) first = filled n first := by
  refine List.ext_getElem ((added_length _ _).trans (List.length_replicate.trans (filled_length _ _).symm)) fun i h1 h2 => ?_
  simp [added]

/-- `void add_to(unsigned char *p, unsigned long n, unsigned int first)`: to the x1 bytes from x0 on, `first`, `first` + 1, ... are added. The new contents hang on the old ones, and the length is the one of the array itself. -/
def addSays : Described := { arrays := [⟨1, .reg 0, .reg 1, .update⟩], inputs := [⟨2, 0, 32, []⟩], answer := .void, allowed := fun _ _ => True }
def addModel (c : Seen []) (m : Held [] addSays.arrays [] false []) : Gives .void none [] addSays.arrays [] := ⟨(), (), ⟨(), (added m.arrays.1 (c.x 2), ()), (), (), (), ()⟩, []⟩
/-- `add_to` in the same file; 64 bytes of stack are kept free for it (it uses none). -/
def helper : Assumption := { entry := .at_ 0x560, room := 64, calls := [0x5d0], says := .described addSays }
/-- x0: how many bytes; x1, the low 32 bits: the first byte. No memory of the caller is read or written. -/
abbrev header : Header := { code := fun base => CertiFFI.Card.Tests.Adds.code base, reaches := fun _ => [], assumed := [helper], inputs := [⟨0, 0, 64, []⟩, ⟨1, 0, 32, []⟩], free18 := true, kept := 18, answer := .bits 0 0 64 }
def models : Models header.assumed := (exactly addModel, ())
/-- The first byte plus the last one; 0 if `n` is 0 or above 8. -/
def sum (n : Nat) (first : Nat) : Nat := if n = 0 ∨ 8 < n then 0 else first % 256 + (first + (n - 1)) % 256
def value (c : header.Seen) (_ : header.Held) : End header := .returns ⟨BitVec.ofNat 64 (sum (c.x 0).toNat (c.x 1).toNat), (), ⟨(), (), (), (), (), ()⟩, []⟩
example : sum 0 7 = 0 ∧ sum 1 7 = 14 ∧ sum 8 254 = 254 + 5 ∧ sum 9 7 = 0 := by decide
theorem sound : header.sound 112 = true := rfl
/-- THE STATEMENT, for every load address and all arguments. 48 bytes of stack of its own and 64 for `add_to`. -/
def Statement : Prop := CertifiedJoint header (Choice := Unit) .anywhere .back (fun _ => models) [] [] (fun _ _ => True) (fun _ _ => 112) 112 none (fun _ => exactly value)
end CertiFFI.Card.Tests.Adds
end

/-! ## FairTry -/
section
/-! The description of `add_to` is `Fair`. -/
namespace CertiFFI.Card.Tests.Adds
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
set_option autoImplicit false
/-- Only the low 32 bits of the first number count. -/
theorem filled_same (n : Nat) (a b : BitVec 64) (h : a.extractLsb' 0 32 = b.extractLsb' 0 32) : filled n a = filled n b := by
  have low : a.setWidth 8 = b.setWidth 8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have g := congrArg (fun v => v.getLsbD i) h
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth] at g ⊢
    have : i < 32 := by omega
    simpa [this, hi] using g
  unfold filled
  apply List.map_congr_left
  intro i _
  show (a + BitVec.ofNat 64 i).setWidth 8 = (b + BitVec.ofNat 64 i).setWidth 8
  rw [BitVec.setWidth_add _ _ (by omega), BitVec.setWidth_add _ _ (by omega), low]
theorem fair : helper.says.Fair (exactly addModel) := by
  refine ⟨fun c h => absurd h (by simp [addSays]), fun c m _ => ⟨⟨addModel c m, rfl⟩, ?_⟩, ?_⟩
  · intro out e
    have e : out = addModel c m := e
    subst e
    exact ⟨trivial, trivial, added_length _ _, trivial⟩
  · intro c c' m m' args v blocks arrays vars errno coded
    have h2 : (c.x 2).extractLsb' 0 32 = (c'.x 2).extractLsb' 0 32 := args.1 ⟨2, 0, 32, []⟩ (by simp [addSays])
    have row : m.arrays.1 = m'.arrays.1 := arrays.1
    have same : addModel c m = addModel c' m' := by
      show (⟨(), (), ⟨(), (added m.arrays.1 (c.x 2), ()), (), (), (), ()⟩, []⟩ : Gives .void none [] addSays.arrays []) = ⟨(), (), ⟨(), (added m'.arrays.1 (c'.x 2), ()), (), (), (), ()⟩, []⟩
      rw [row, added, added, filled_same _ _ _ h2]
    exact ⟨by funext out; simp only [exactly, same], rfl⟩
end CertiFFI.Card.Tests.Adds
end

/-! ## EndsFrame -/
section
namespace CertiFFI.Card.Tests.Adds
open CertiFFI.Card.Tests.Adds CertiFFI.Card.Tests.Adds.Steps.adds
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open KitMem (InFootX)
open CertiFFI.Card.Interrupt
set_option autoImplicit false
set_option maxRecDepth 16000
variable {E : Env} {s : State} {m : header.Held} {own : Own} {plan : AccessPlan}
  {b : BitVec 64} {img : Image} {w : StateSnap} {h : History}
abbrev frameBase (s : State) := s.regs.SP_EL0 - BitVec.ofNat 64 48
abbrev entryOut (img : Image) (s : State) := path0.after13 img (initial s)

theorem entry_regs (img : Image) (s : State) (j : Nat) (hj : j < 31) (ne : j ≠ 29) :
    (path0.after1 img (initial s)).g[j] = s.regs.gpr[j] := by
  change (s.regs.gpr.setIfInBounds 29 _)[j] = _
  simp [Ne.symm ne]

theorem loc0 (s : State) :
    (initial s).sp + LoadStore.StpPre.offset ⟨1, 122, 30, 31, 29⟩ =
      frameBase s + BitVec.ofNat 64 0 :=
  FrameSlots.move (FrameSlots.top _ 48) (by decide +kernel)

theorem stack_at (s : State) (img : Image) : (entryOut img s).sp = frameBase s :=
  (loc0 s).trans (BitVec.add_zero _)

theorem loc2 (s : State) (img : Image) :
    baseOf (path0.after1 img (initial s)).g (path0.after1 img (initial s)).sp 31 +
      BitVec.ofInt 64 16 = frameBase s + BitVec.ofNat 64 16 :=
  FrameSlots.move (loc0 s) (by decide +kernel)

structure Slots (s : State) (V : Bytes) : Prop where
  fp : Saved.Spill V (frameBase s + BitVec.ofNat 64 0) 8 s.regs.gpr[29]
  lr : Saved.Spill V (frameBase s + BitVec.ofNat 64 8) 8 s.regs.gpr[30]
  x19 : Saved.Spill V (frameBase s + BitVec.ofNat 64 16) 8 s.regs.gpr[19]
  x20 : Saved.Spill V (frameBase s + BitVec.ofNat 64 24) 8 s.regs.gpr[20]

set_option maxHeartbeats 500000 in
theorem entry_memory (s : State) (img : Image) :
    Slots s (entryOut img s).V ∧ Versions.Effect (memory s) (entryOut img s).V (frameBase s) 48 := by
  have saved := FrameSlots.storePair (V := (initial s).V)
    ((Versions.storeReg (initial s).g 29 (by decide)).trans rfl)
    ((Versions.storeReg (initial s).g 30 (by decide)).trans rfl) (loc0 s)
  let a := path0.after1 img (initial s)
  have more := FrameSlots.storePair (V := a.V)
    ((Versions.storeReg a.g 19 (by decide)).trans (entry_regs img s 19 (by decide) (by decide)))
    ((Versions.storeReg a.g 20 (by decide)).trans (entry_regs img s 20 (by decide) (by decide))) (loc2 s img)
  have view : (entryOut img s).V = patch a.V (a.sp + BitVec.ofInt 64 16) 16
      (fun j => (KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 19 (KitL1.onGpr a.g))
        (IsaWitness.Forms.Impl.LdstKit.storeData 64 20 (KitL1.onGpr a.g))).extractLsb' (8 * j) 8) := rfl
  rw [view]
  refine ⟨⟨FrameSlots.carry saved.1 (by decide) (by decide) (loc2 s img) _,
    FrameSlots.carry saved.2 (by decide) (by decide) (loc2 s img) _, more.1, more.2⟩, ?_⟩
  refine FrameSlots.effect ?_ (by decide) (by decide) (loc2 s img) _
  have v : a.V =
      patch (initial s).V ((initial s).sp + LoadStore.StpPre.offset ⟨1, 122, 30,31,29⟩) 16
        (fun j => (KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 29 (KitL1.onGpr (initial s).g))
          (IsaWitness.Forms.Impl.LdstKit.storeData 64 30 (KitL1.onGpr (initial s).g))).extractLsb' (8 * j) 8) := rfl
  rw [v]
  exact FrameSlots.effect (fun _ _ => rfl) (by decide) (by decide) (loc0 s) _
abbrev areasOf (s : State) : List Area := [⟨true, below s 112, 112⟩]
abbrev scopeOf (s : State) := InAreas (areasOf s)
abbrev targets (b : BitVec 64) (s : State) (own : Own) := [helper.far b own s]
def done (b : BitVec 64) (E : Env) (s : State) (own : Own) (m : header.Held) (h : History) (t : State) : Prop :=
    (true = true → header.Follows b own E (exactly value) s m h) ∧
    ∃ e, exactly value (header.seen s (header.replies own h)) m e ∧
      (true = true → header.Arrives b E s t e) ∧ header.Holds b s own m 112 (areasOf s) [] h t e
abbrev rest (b : BitVec 64) (plan : AccessPlan) (E : Env) (s : State) (own : Own) (m : header.Held) :=
  Rest plan E (scopeOf s) (targets b s own) (done b E s own m) s

structure Facts (b : BitVec 64) (plan : AccessPlan) (E : Env) (s : State) : Prop where
  layout : Steps.adds.Loaded (image b) plan E
  good : E.Safe
  det : CodeDet E.code
  stack : StackGiven (48 + 64) E s
  low : E.ret.toNat < 2^55
  link : s.regs.gpr[30] = E.ret

theorem stack_scope {p : BitVec 64} {n a : Nat}
    (span : SpanAt (InFootX (frameBase s) 48) p n a) :
    SpanAt (scopeOf s) p n a :=
  ⟨span.low, span.aligned, fun i hi =>
    ⟨_, List.mem_cons_self, Library.frame_stack (F := 48) (room := 64) (span.covers i hi)⟩⟩

theorem finish (f : Facts b plan E s) (i : Nat)
    (row : Return.RetRow plan E (site (image b) i))
    (sp : w.sp = s.regs.SP_EL0)
    (regs : ∀ j (hj : j < 31), 19 ≤ j → w.g[j] = s.regs.gpr[j])
    (far : ∀ q, ¬ Library.Stack 112 s q → w.V q = memory s q)
    (ans : w.g[0] = BitVec.ofNat 64 (sum s.regs.gpr[0].toNat s.regs.gpr[1].toNat)) :
    rest b plan E s own m h (site (image b) i) w := by
  refine Rest.finish f.good f.det row f.low f.link (regs 30 (by decide) (by decide)) ?_
  intro t stop floats snap
  refine ⟨fun _ => follows_none rfl .., _, rfl, fun _ => ⟨stop, floats⟩, w.g, w.V, rfl,
    ⟨snap.1, snap.2.1, snap.2.2.1.trans sp, trivial, snap.2.2.2.2⟩, ?_,
    by simp [AllPoint], ?_, nofun, trivial, trivial, ?_, trivial, trivial, trivial, trivial, trivial, trivial⟩
  · intro j hj ge ne
    have : 18 ≤ j := ge
    exact regs j hj (by omega)
  · exact ans
  · exact fun q none => far q fun hit => none _ List.mem_cons_self rfl hit
end CertiFFI.Card.Tests.Adds
end

/-! ## EndsSkip -/
section
namespace CertiFFI.Card.Tests.Adds
open CertiFFI.Card.Tests.Adds CertiFFI.Card.Tests.Adds.Steps.adds
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open KitMem (InFootX)
open CertiFFI.Card.Interrupt
set_option autoImplicit false
set_option maxRecDepth 16000
variable {E : Env} {s : State} {m : header.Held} {own : Own} {plan : AccessPlan}
  {b : BitVec 64} {img : Image} {w : StateSnap} {h : History}
abbrev count (s : State) := s.regs.gpr[0].toNat
abbrev skip (s : State) := count s = 0 ∨ 8 < count s
abbrev middle (img : Image) (s : State) := path0.after4 img (initial s)
theorem index (img : Image) (s : State) :
    (path0.after3 img (initial s)).g[19] = s.regs.gpr[0] - 1#64 := by
  rw [path0.after3, Vector.getElem_setIfInBounds_self, KitL1.addSubImmU_val64 _ _ _ rfl]
  exact congrArg (· - 1#64) (entry_regs img s 0 (by decide) (by decide))

theorem guard (img : Image) (s : State) :
    ∃ fl, (middle img s).fl = some fl ∧ condHolds 9 fl = decide (¬ skip s) := by
  refine ⟨_, rfl, ?_⟩
  change condHolds 9#4 (FlagValue.arithmetic true (path0.after3 img (initial s)).g[19] (7#64)) = _
  rw [FlagValue.ls, FlagValue.hi64, index]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, BitVec.lt_def,
    BitVec.toNat_sub, BitVec.toNat_ofNat, skip, count]
  omega

theorem mid_keep (img : Image) (s : State) (j : Nat) (hj : j < 31)
    (a : j ≠ 19) (b : j ≠ 29) : (middle img s).g[j] = s.regs.gpr[j] := by
  simp (disch := omega) only [middle, path0.after4, path0.after3, Vector.getElem_setIfInBounds_ne]
  exact entry_regs img s j hj b

abbrev last (g : Vector (BitVec 64) 31) (s : State) (x : BitVec 64) :=
  ((((g.setIfInBounds 19 s.regs.gpr[19]).setIfInBounds 20 s.regs.gpr[20]).setIfInBounds 0 x).setIfInBounds 29 s.regs.gpr[29]).setIfInBounds 30 s.regs.gpr[30]
theorem restore (g : Vector (BitVec 64) 31) (s : State) (x : BitVec 64)
    (retains : ∀ j (hj : j < 31), 21 ≤ j → j < 29 → g[j] = s.regs.gpr[j]) :
    ∀ j (hj : j < 31), 19 ≤ j → (last g s x)[j] = s.regs.gpr[j] := by
  intro j hj lo
  rcases (show j = 30 ∨ j = 29 ∨ j = 20 ∨ j = 19 ∨ 21 ≤ j ∧ j < 29 by omega) with rfl | rfl | rfl | rfl | h
  all_goals simp (disch := omega) only [last, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self]
  exact retains j hj h.1 h.2

theorem shared (img : Image) (a : StateSnap) : path1.after4 img a = path0.after4 img a := by
  simp only [path1.after4,path1.after3,path1.after2,path1.after1,path1.after0,
    path0.after4,path0.after3,path0.after2,path0.after1,path0.after0]
theorem memory4 (img : Image) (s : State) : (entryOut img s).V = (path1.after5 img (initial s)).V := by
  rw [path1.after5, shared]
  simp only [entryOut, path0.after13, path0.after12, path0.after11, path0.after10, path0.after5]
theorem sp5 (img : Image) (s : State) : (path1.after5 img (initial s)).sp = (initial s).sp + LoadStore.StpPre.offset ⟨1, 122, 30,31,29⟩ := by
  simp only [path1.after5, path1.after4, path1.after3, path1.after2, path1.after1, path1.after0, ByteAccess.savePair]

theorem noCall (f : Facts b plan E s) (bad : skip s) :
    rest b plan E s own m [] (site (image b) 0) (initial s) := by
  let img := image b
  have grant := Library.StackGiven.frame f.stack (by decide) (by decide)
  have a0 := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) (loc0 s)
  have a2 := FrameSlots.grantAt grant 16 16 8 (by decide) (by decide) (by decide) (loc2 s img)
  have a8 := FrameSlots.grantAt grant 0 16 8 (by decide) (by decide) (by decide) (loc0 s)
  have al := FrameSlots.aligned grant 0 (by decide) (loc0 s)
  obtain ⟨slots, effect⟩ := entry_memory s img
  rw [memory4] at slots effect
  obtain ⟨fl, eq, test⟩ := guard img s
  rw [decide_eq_false (show ¬ ¬ skip s from fun hn => hn bad)] at test
  have eq1 : (path1.after4 img (initial s)).fl = some fl := by rw [shared]; exact eq
  have l6 := FrameSlots.move ((sp5 img s).trans (loc0 s)) (by decide +kernel : BitVec.ofNat 64 0 + BitVec.ofInt 64 16 = BitVec.ofNat 64 16)
  have a6 := FrameSlots.grantAt grant 16 16 8 (by decide) (by decide) (by decide) l6
  have al6 := FrameSlots.aligned grant 0 (by decide) ((sp5 img s).trans (loc0 s))
  refine Rest.own (path1.body (img := img) f.layout f.good f.det s (scopeOf s) (initial s)
    s.regs.gpr[19] s.regs.gpr[20] s.regs.gpr[29] s.regs.gpr[30] (stack_scope a0.1)
    (FrameSlots.aligned grant 3 (by decide) (FrameSlots.top _ 48)) a0.2 (stack_scope a2.1) al a2.2
    ⟨fl, eq1, test⟩ (stack_scope a6.1) al6 (FrameSlots.readPair grant (by decide) l6 slots.x19 slots.x20)
    ?_ ?_ ?_) ?_
  · simp only [path1.after7, path1.after6, sp5]
    exact stack_scope a8.1
  · simp only [path1.after7, path1.after6]
    exact al6
  · simp only [path1.after7, path1.after6]
    exact FrameSlots.readPair grant (by decide) ((sp5 img s).trans (loc0 s)) slots.fp slots.lr
  refine finish (w := path1.out img (initial s) s.regs.gpr[19] s.regs.gpr[20] s.regs.gpr[29] s.regs.gpr[30]) f 9 (Layout.checkedRet f.layout (i := 9) (by decide +kernel)) ?_ ?_
    ?_ ?_
  · simp only [path1.out,path1.after8,path1.after7,path1.after6]
    exact (FrameSlots.move ((sp5 img s).trans (loc0 s)) (by decide +kernel : BitVec.ofNat 64 0 + BitVec.ofInt 64 48 = BitVec.ofNat 64 48)).trans (FrameSlots.top _ 48).symm
  · simp only [path1.out,path1.after8,path1.after7]
    exact restore (path1.after5 img (initial s)).g s (KitL1.moveWideG .MoveWideOp_Z ⟨1, 0, 0, 0⟩ (path1.after6 img (initial s) s.regs.gpr[19] s.regs.gpr[20]).g) fun j hj lo hi => by rw [path1.after5, shared]; exact mid_keep img s j hj (by omega) (by omega)
  · simp only [path1.out,path1.after8,path1.after7,path1.after6]
    exact Library.outside_frame (room := 64) effect
  · rw [sum, ite_eq_left bad]
    simp (disch := decide) only [path1.out, path1.after8, path1.after7, Vector.getElem_setIfInBounds_ne,
      Vector.getElem_setIfInBounds_self, Transfer.zeroX]
end CertiFFI.Card.Tests.Adds
end

/-! ## EndsRead -/
section
namespace CertiFFI.Card.Tests.Adds
open CertiFFI.Card.Tests.Adds CertiFFI.Card.Tests.Adds.Steps.adds
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open KitMem (InFootX)
open CertiFFI.Card.Interrupt
set_option autoImplicit false
set_option maxRecDepth 16000
variable {E : Env} {s : State} {m : header.Held} {own : Own} {plan : AccessPlan}
  {b : BitVec 64} {img : Image} {w : StateSnap} {h : History}
abbrev buf (s : State) := below s 8
theorem buf_eq (s : State) : frameBase s + BitVec.ofNat 64 40 = buf s := by
  unfold frameBase buf below
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]
  exact congrArg (s.regs.SP_EL0 + ·) (by decide)

theorem readByte {V : Bytes} {p : BitVec 64} {xs : Bytes8} {P : BitVec 64 → Prop}
    (data : StoreLoop.Words V p 1 xs) (i : Nat) (hi : i < xs.length)
    (span : SpanAt P (p + BitVec.ofNat 64 i) 1 1)
    (perm : WriteNormalOK E s (p + BitVec.ofNat 64 i) 1) :
    ReadOK s V (p + BitVec.ofNat 64 i) 1 xs[i] := by
  have view := data i hi
  rw [Nat.one_mul, List.getElem?_eq_getElem hi, Option.getD_some] at view
  exact ⟨view, perm.normal, span.low⟩

abbrev octet (first : BitVec 64) (i : Nat) := (first + BitVec.ofNat 64 i).setWidth 8
abbrev firstW (s : State) := (s.regs.gpr[1].setWidth 32).setWidth 64
theorem byteAt (f : Facts b plan E s) (valid : ¬ skip s)
    (data : StoreLoop.Words w.V (buf s) 1 (filled (count s) (firstW s)))
    (i : Nat) (hi : i < count s) :
    SpanAt (scopeOf s) (buf s + BitVec.ofNat 64 i) 1 1 ∧
    ReadOK s w.V (buf s + BitVec.ofNat 64 i) 1 (octet (firstW s) i) := by
  have le : count s ≤ 8 := Nat.le_of_not_gt fun e => valid (.inr e)
  have grant := Library.StackGiven.frame f.stack (by decide) (by decide)
  have addr : buf s + BitVec.ofNat 64 i = frameBase s + BitVec.ofNat 64 (40 + i) := by
    rw [← buf_eq, BitVec.add_assoc, BitVec.ofNat_add]
  have a := FrameSlots.grantAt grant (40 + i) 1 1 (by omega) (Nat.mod_one _) (by decide) addr
  have h := readByte data i (by rw [filled_length]; exact hi) a.1 a.2
  refine ⟨stack_scope a.1, ?_⟩
  simp only [filled, List.getElem_map, List.getElem_range] at h
  exact h

abbrev ld (x : BitVec 8) := IsaWitness.Forms.Impl.LdstKit.loadVal 8 32 false (Sail.BitVec.castWidth x)
theorem addX (g : Vector (BitVec 64) 31) :
    (AddSubShift.result false false ⟨1,0,1,0,0,0⟩ (KitL1.onGpr g)).1 = g[0] + g[1] :=
  IsaWitness.Release.Export.Walk.sumX g 1 0 0 (by decide) (by decide)

theorem ldNat (x : BitVec 64) (i : Nat) :
    (ld (octet ((x.setWidth 32).setWidth 64) i)).toNat = (x.toNat + i) % 256 := by
  change (((octet ((x.setWidth 32).setWidth 64) i).setWidth 32).setWidth 64).toNat = _
  simp only [octet, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem computeSum (s : State) (valid : ¬ skip s) :
    ld (octet (firstW s) 0) + ld (octet (firstW s) (count s - 1)) =
      BitVec.ofNat 64 (sum (count s) s.regs.gpr[1].toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [sum, ite_eq_right valid, BitVec.toNat_add, firstW, ldNat, ldNat, BitVec.toNat_ofNat, Nat.add_zero]

abbrev popped (img : Image) (w : StateSnap) (x y : BitVec 8) (s : State) :=
  path2.out img w x y s.regs.gpr[19] s.regs.gpr[20] s.regs.gpr[29] s.regs.gpr[30]
theorem resultX (img : Image) (w : StateSnap) (x y : BitVec 8) (s : State) :
    (popped img w x y s).g[0] = ld y + ld x := by
  simp (disch := decide) only [popped,path2.out,path2.after20,path2.after19,path2.after18,path2.after17,path2.after16,
    Vector.getElem_setIfInBounds_self, Vector.getElem_setIfInBounds_ne, addX]
  <;> rfl

theorem tailPath (f : Facts b plan E s) (valid : ¬ skip s)
    (sp : w.sp = frameBase s) (slots : Slots s w.V)
    (saved : ∀ j (hj : j < 31), 21 ≤ j → j < 29 → w.g[j] = s.regs.gpr[j])
    (far : ∀ q, ¬ Library.Stack 112 s q → w.V q = memory s q)
    (x19 : w.g[19] = BitVec.ofNat 64 (count s - 1)) (x20 : w.g[20] = buf s)
    (data : StoreLoop.Words w.V (buf s) 1 (filled (count s) (firstW s))) :
    rest b plan E s own m h (site (image b) 16) w := by
  let img := image b
  let x := octet (firstW s) (count s - 1)
  let y := octet (firstW s) 0
  have pos := Nat.pos_of_ne_zero (show count s ≠ 0 from fun h => valid (.inl h))
  have a15 := byteAt (w := w) f valid data (count s - 1) (by omega)
  have a16 := byteAt (w := w) f valid data 0 pos
  have p15 : baseOf w.g w.sp 20 + KitL1.rd64G 19 w.g = buf s + BitVec.ofNat 64 (count s - 1) :=
    by change w.g[20] + w.g[19] = _; rw [x20,x19]
  have p16 : baseOf (path2.after16 img w x).g (path2.after16 img w x).sp 31 + BitVec.ofInt 64 40 =
      buf s + BitVec.ofNat 64 0 := by
    change w.sp + BitVec.ofNat 64 40 = buf s + 0#64
    rw [sp, buf_eq, BitVec.add_zero]
  rw [← p15] at a15
  rw [← p16] at a16
  have grant := Library.StackGiven.frame f.stack (by decide) (by decide)
  have l0 : w.sp = frameBase s + BitVec.ofNat 64 0 := sp.trans (BitVec.add_zero _).symm
  have l16 : w.sp + BitVec.ofInt 64 16 = frameBase s + BitVec.ofNat 64 16 :=
    FrameSlots.move l0 (by decide +kernel)
  have a17 := FrameSlots.grantAt grant 16 16 8 (by decide) (by decide) (by decide) l16
  have a19 := FrameSlots.grantAt grant 0 16 8 (by decide) (by decide) (by decide) l0
  have al := FrameSlots.aligned grant 0 (by decide) l0
  refine Rest.own (path2.body (img := img) f.layout f.good f.det s (scopeOf s) w x y
    s.regs.gpr[19] s.regs.gpr[20] s.regs.gpr[29] s.regs.gpr[30]
    a15.1 a15.2 a16.1 a16.2 al ?_ ?_ ?_ ?_ ?_ ?_) ?_
  · exact stack_scope a17.1
  · exact al
  · simp only [path2.after17, path2.after16]
    exact FrameSlots.readPair grant (by decide) l16 slots.x19 slots.x20
  · simp only [path2.after19,path2.after18,path2.after17,path2.after16]
    exact stack_scope a19.1
  · simp only [path2.after19,path2.after18,path2.after17,path2.after16]
    exact al
  · simp only [path2.after19,path2.after18,path2.after17,path2.after16]
    exact FrameSlots.readPair grant (by decide) l0 slots.fp slots.lr
  refine finish (w := popped img w x y s) f 21 (Layout.checkedRet f.layout (i := 21) (by decide +kernel))
    ?_ ?_ ?_ ((resultX img w x y s).trans (computeSum s valid))
  · simp only [popped,path2.out,path2.after20,path2.after19,path2.after18,path2.after17,path2.after16]
    change w.sp + BitVec.ofNat 64 48 = _
    rw [sp, frameBase, BitVec.sub_add_cancel]
  · let g := (path2.after17 img w x y).g
    let a := (path2.after18 img w x y s.regs.gpr[19] s.regs.gpr[20]).g
    simp only [popped,path2.out,path2.after20,path2.after19]
    refine restore g s (AddSubShift.result false false ⟨1,0,1,0,0,0⟩ (KitL1.onGpr a)).1 ?_
    intro j hj lo hi
    simp (disch := omega) only [g, path2.after17, path2.after16, Vector.getElem_setIfInBounds_ne]
    exact saved j hj lo hi
  · simp only [popped,path2.out,path2.after20,path2.after19,path2.after18,path2.after17,path2.after16]
    exact far
end CertiFFI.Card.Tests.Adds
end

/-! ## EndsBefore -/
section
namespace CertiFFI.Card.Tests.Adds
open CertiFFI.Card.Tests.Adds CertiFFI.Card.Tests.Adds.Steps.adds
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open KitMem (InFootX)
open CertiFFI.Card.Interrupt
set_option autoImplicit false
set_option maxRecDepth 16000
variable {E : Env} {s : State} {m : header.Held} {own : Own} {plan : AccessPlan}
  {b : BitVec 64} {img : Image} {w : StateSnap} {h : History}
theorem loc14 (s : State) (img : Image) :
    baseOf (path0.after13 img (initial s)).g (path0.after13 img (initial s)).sp 31 + BitVec.ofInt 64 40 = frameBase s + BitVec.ofNat 64 40 :=
  FrameSlots.move (loc0 s) (by decide +kernel)
theorem xzr (g : Vector (BitVec 64) 31) : IsaWitness.Forms.Impl.LdstKit.storeData 64 31 (KitL1.onGpr g) = 0#64 := rfl
theorem outRegs (img : Image) (s : State) : (path0.out img (initial s)).g = (entryOut img s).g := rfl
/-- The store of xzr: the four saved registers stay, and the 8 bytes of the buffer are 0. -/
theorem cleared (s : State) (img : Image) :
    Slots s (path0.out img (initial s)).V ∧ Versions.Effect (memory s) (path0.out img (initial s)).V (frameBase s) 48 ∧
      Saved.Spill (path0.out img (initial s)).V (buf s) 8 (0#64) := by
  obtain ⟨old, eff⟩ := entry_memory s img
  have view : (path0.out img (initial s)).V = patch (entryOut img s).V (baseOf (entryOut img s).g (entryOut img s).sp 31 + BitVec.ofInt 64 40) 8
      (fun j => (Sail.BitVec.castWidth (m := 8 * 8) (IsaWitness.Forms.Impl.LdstKit.storeData 64 31 (KitL1.onGpr (entryOut img s).g))).extractLsb' (8 * j) 8) := rfl
  rw [view]
  refine ⟨⟨FrameSlots.carry old.fp (by decide) (by decide) (loc14 s img) _, FrameSlots.carry old.lr (by decide) (by decide) (loc14 s img) _,
    FrameSlots.carry old.x19 (by decide) (by decide) (loc14 s img) _, FrameSlots.carry old.x20 (by decide) (by decide) (loc14 s img) _⟩,
    FrameSlots.effect eff (by decide) (by decide) (loc14 s img) _, ?_⟩
  rw [← buf_eq]
  exact FrameSlots.storeWord (xzr _) (loc14 s img)
structure Ready (s : State) (z : StateSnap) : Prop where
  sp : z.sp = frameBase s
  zeros : Saved.Spill z.V (buf s) 8 (0#64)
  slots : Slots s z.V
  far : ∀ q, ¬ Library.Stack 112 s q → z.V q = memory s q
  saved : ∀ j (hj : j < 31), 21 ≤ j → j < 29 → z.g[j] = s.regs.gpr[j]
  x0 : z.g[0] = buf s
  x1 : z.g[1] = s.regs.gpr[0]
  x2 : z.g[2] = firstW s
  x19 : z.g[19] = BitVec.ofNat 64 (count s - 1)
  x20 : z.g[20] = buf s

theorem regs10 (img : Image) (s : State) :
    (path0.after10 img (initial s)).g = (middle img s).g.setIfInBounds 20 (buf s) := by
  rw [path0.after10, Transfer.addSP]
  refine congrArg ((middle img s).g.setIfInBounds 20) ?_
  have sp : (path0.after5 img (initial s)).sp = frameBase s := (loc0 s).trans (BitVec.add_zero _)
  rw [sp]
  exact buf_eq s

theorem regs11 (img : Image) (s : State) :
    (path0.after11 img (initial s)).g = (path0.after10 img (initial s)).g.setIfInBounds 2 (firstW s) := by
  rw [path0.after11, CertiFFI.Card.Entry.CallSafety.Joint.copyW _ _ _ (by decide)]
  refine congrArg ((path0.after10 img (initial s)).g.setIfInBounds 2) ?_
  change (((path0.after10 img (initial s)).g[1]).setWidth 32).setWidth 64 = _
  rw [regs10, Vector.getElem_setIfInBounds_ne _ (by decide), mid_keep _ _ _ _ (by decide) (by decide)]

theorem regs12 (img : Image) (s : State) :
    (path0.after12 img (initial s)).g = (path0.after11 img (initial s)).g.setIfInBounds 1 s.regs.gpr[0] := by
  rw [path0.after12, Transfer.copyX _ _ _ (by decide)]
  refine congrArg ((path0.after11 img (initial s)).g.setIfInBounds 1) ?_
  change (path0.after11 img (initial s)).g[0] = _
  simp (disch := decide) only [regs11, regs10, Vector.getElem_setIfInBounds_ne]
  exact mid_keep img s 0 (by decide) (by decide) (by decide)

theorem regs13 (img : Image) (s : State) :
    (entryOut img s).g = (path0.after12 img (initial s)).g.setIfInBounds 0 (buf s) := by
  rw [entryOut, path0.after13, Transfer.copyX _ _ _ (by decide)]
  refine congrArg ((path0.after12 img (initial s)).g.setIfInBounds 0) ?_
  change (path0.after12 img (initial s)).g[20] = _
  simp (disch := decide) only [regs12, regs11, regs10, Vector.getElem_setIfInBounds_ne, Vector.getElem_setIfInBounds_self]

theorem ready (img : Image) (s : State) (valid : ¬ skip s) : Ready s (path0.out img (initial s)) := by
  obtain ⟨slots, eff, zeros⟩ := cleared s img
  refine ⟨stack_at s img, zeros, slots, Library.outside_frame (room := 64) eff, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj lo hi
    simp (disch := omega) only [outRegs,regs13,regs12,regs11,regs10,Vector.getElem_setIfInBounds_ne]
    exact mid_keep img s j hj (by omega) (by omega)
  all_goals simp (disch := decide) only [outRegs,regs13,regs12,regs11,regs10,Vector.getElem_setIfInBounds_ne,Vector.getElem_setIfInBounds_self]
  simp only [middle,path0.after4,Vector.getElem_setIfInBounds_ne _ (show 31 ≠ 19 by decide), index]
  have nz : s.regs.gpr[0].toNat ≠ 0 := fun e => valid (.inl e)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, count]
  omega

theorem before (f : Facts b plan E s) (valid : ¬ skip s)
    (next : ∀ z, Ready s z → rest b plan E s own m [] (site (image b) 15) z) :
    rest b plan E s own m [] (site (image b) 0) (initial s) := by
  let img := image b
  have grant := Library.StackGiven.frame f.stack (by decide) (by decide)
  have a0 := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) (loc0 s)
  have a2 := FrameSlots.grantAt grant 16 16 8 (by decide) (by decide) (by decide) (loc2 s img)
  have a14 := FrameSlots.grantAt grant 40 8 8 (by decide) (by decide) (by decide) (loc14 s img)
  obtain ⟨fl, eq, test⟩ := guard img s
  rw [decide_eq_true valid] at test
  exact Rest.own (path0.body (img := img) f.layout f.good f.det s (scopeOf s) (initial s)
    (stack_scope a0.1) (FrameSlots.aligned grant 3 (by decide) (FrameSlots.top _ 48)) a0.2
    (stack_scope a2.1) (FrameSlots.aligned grant 0 (by decide) (loc0 s)) a2.2 ⟨fl, eq, test⟩ (stack_scope a14.1) a14.2 (FrameSlots.aligned grant 0 (by decide) (loc0 s)))
    (next _ (ready img s valid))
end CertiFFI.Card.Tests.Adds
end

/-! ## EndsSupply -/
section
namespace CertiFFI.Card.Tests.Adds
open CertiFFI.Card.Tests.Adds CertiFFI.Card.Tests.Adds.Steps.adds
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open KitMem (InFootX)
open CertiFFI.Card.Interrupt
set_option autoImplicit false
set_option maxRecDepth 16000
variable {E : Env} {s : State} {m : header.Held} {own : Own} {plan : AccessPlan}
  {b : BitVec 64} {img : Image} {w : StateSnap} {h : History}
open CertiFFI.Card.Entry.CallSafety.Joint (local_write local_apart local_own localAfter)
variable {z : StateSnap} {v d : State} {target pc : BitVec 64}
abbrev contract (b : BitVec 64) (own : Own) := helper.contract (exactly addModel) header.caller b own []
def row (n : Nat) : Held [] addSays.arrays [] false [] :=
  ⟨(), (List.replicate n 0, ()), (), (), (), (), ()⟩
theorem row_length (n : Nat) : (row n).arrays.1.length = n := List.length_replicate
theorem writeAt {p : BitVec 64} {n : Nat} (ent : PathCall.Entry E target pc s z v)
    (g : Access.WriteGrant E s p n) : Access.WriteGrant E v p n :=
  ⟨⟨g.low, fun j hj => ent.regs.walks.normal (g.normal j hj)⟩,
    fun j hj => (g.byte j hj).carry ent.regs.walks, g.inW⟩

theorem zeroRow {z : StateSnap} (r : Ready s z) (n : Nat) (le : n ≤ 8) : StoreLoop.Words z.V (buf s) 1 (List.replicate n (0 : BitVec (1 * 8))) := by
  intro i hi j hj
  have hi : i < n := by simpa using hi
  obtain rfl : j = 0 := by omega
  have h := r.zeros i (by omega)
  rw [Nat.one_mul, BitVec.add_zero, h]
  simp [hi]

theorem supply (f : Facts b plan E s) (valid : ¬ skip s) (r : Ready s z)
    (ent : PathCall.Entry E target pc s z v) :
    addSays.Finds b own [] E v (row (count s)) ∧ (contract b own).Owes 64 E v := by
  have pos : arg 64 v 0 = buf s := (ent.argAt (by decide : 0 ≠ 30) 64).trans r.x0
  have len : arg 64 v 1 = s.regs.gpr[0] := (ent.argAt (by decide : 1 ≠ 30) 64).trans r.x1
  have fit : count s ≤ 8 := Nat.le_of_not_gt fun h => valid (.inr h)
  have g0 := local_write f.stack (by decide : 8 ≤ 48 + 64) fit
  have g := writeAt ent (local_write f.stack (by decide : 8 ≤ 48 + 64) fit)
  have cnt : (row (count s)).arrays.1.length = (arg 64 v 1).toNat := by rw [len, row_length]
  have zeros := zeroRow r (count s) fit
  have finds : addSays.Finds b own [] E v (row (count s)) := by
    refine ⟨trivial, ⟨⟨cnt.symm, ?_, Nat.mod_one _, ?_, ?_⟩, trivial⟩, trivial, trivial, trivial, trivial⟩
    · change (arg 64 v 0).toNat + 1 * (row (count s)).arrays.1.length ≤ 2^55
      rw [pos, row_length, Nat.one_mul]
      exact g.low
    · intro use
      change Access.ReadGrant v (arg 64 v 0) (1 * (List.replicate (count s) (0 : BitVec (1 * 8))).length) ∧ StoreLoop.Words (memory v) (arg 64 v 0) 1 (List.replicate (count s) 0)
      rw [pos]
      have g1 : Access.WriteGrant E s (buf s) (1 * (List.replicate (count s) (0 : BitVec (1 * 8))).length) := by rw [List.length_replicate, Nat.one_mul]; exact g0
      refine ⟨CertiFFI.Card.Entry.CallSafety.PathCall.grantAt ent g1.toNormal (CertiFFI.Card.Entry.CallSafety.Joint.words_present zeros), CertiFFI.Card.Entry.CallSafety.Joint.words_same zeros fun j hj => ent.memoryAt (KitMem.Untagged.of_lt ?_)⟩
      have low := g1.low
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · intro _
      change Access.WriteGrant E v (arg 64 v 0) (1 * (row (count s)).arrays.1.length)
      rw [pos, row_length, Nat.one_mul]
      exact g
  refine ⟨finds, ⟨?_, nofun, row (count s), finds, ?_, nofun⟩, trivial⟩
  · intro x hx
    cases List.mem_singleton.mp hx
    simp [RegBits.ok, Ranges.has]
  · intro i j hi hj lt
    have hj2 : j < 2 := hj
    obtain ⟨rfl,rfl⟩ : i = 0 ∧ j = 1 := by omega
    refine .inr (.inl ?_)
    show Versions.Apart (below v 64) 64 (arg 64 v 0) (1 * (row (count s)).arrays.1.length)
    have eq : below v 64 = below s 112 := by
      unfold below
      rw [ent.regs.sp, r.sp, frameBase, BitVec.sub_sub]
      rfl
    rw [eq,pos,row_length,Nat.one_mul]
    exact local_apart f.stack (by decide) (by decide) (by decide) fit (by left; decide)

theorem changed (r : Ready s z) (ent : PathCall.Entry E target pc s z v)
    (q : BitVec 64) (ch : (contract b own).Changes v q) :
    Claim.bytes (buf s) (count s) q := by
  rcases ch with (⟨h,_⟩ | ⟨_, a, found, area, mem, _, hit⟩) | h
  · cases h
  · cases List.mem_singleton.mp mem
    have n : a.arrays.1.length = (arg 64 v 1).toNat := found.2.1.1.count.symm
    have pos : arg 64 v 0 = buf s := (ent.argAt (by decide : 0 ≠ 30) 64).trans r.x0
    have len : arg 64 v 1 = s.regs.gpr[0] := (ent.argAt (by decide : 1 ≠ 30) 64).trans r.x1
    change Claim.bytes (arg 64 v 0) (1 * a.arrays.1.length) q at hit
    rw [Nat.one_mul, n, len, pos] at hit
    exact hit
  · cases h

theorem filledBack (f : Facts b plan E s) (valid : ¬ skip s) (r : Ready s z)
    (ent : PathCall.Entry E target pc s z v) (gives : (contract b own).Gives v d)
    (eq : ∀ q, KitMem.Untagged q → w.V q = memory d q) :
    StoreLoop.Words w.V (buf s) 1 (filled (count s) (firstW s)) := by
  obtain ⟨out, model, _, _, left⟩ := gives.1.2 E _ (supply (own := own) f valid r ent).1
  change out = addModel _ _ at model
  subst out
  have data : StoreLoop.Words (memory d) ((Place.reg 0).address v) 1
      (added (List.replicate (count s) 0) (arg 64 v 2)) := left.2.1.1.2
  have first : arg 64 v 2 = firstW s := (ent.argAt (by decide : 2 ≠ 30) 64).trans r.x2
  rw [first, added_zero] at data
  have fit : 1 * count s ≤ 8 := by rw [Nat.one_mul]; exact Nat.le_of_not_gt fun h => valid (.inr h)
  exact (localAfter (w := w) (m := 8) (r := 0) ent f.stack (by decide) fit (by decide) r.x0 eq
    (filled_length _ _) data).2
end CertiFFI.Card.Tests.Adds
end

/-! ## EndsWorks -/
section
namespace CertiFFI.Card.Tests.Adds
open CertiFFI.Card.Tests.Adds CertiFFI.Card.Tests.Adds.Steps.adds
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open KitMem (InFootX)
open CertiFFI.Card.Interrupt
set_option autoImplicit false
set_option maxRecDepth 16000
variable {E : Env} {s : State} {m : header.Held} {own : Own} {plan : AccessPlan}
  {b : BitVec 64} {img : Image} {w : StateSnap} {h : History}
variable {z : StateSnap}
theorem slotBefore {C : BitVec 64 → Prop} {n k F room : Nat} {x : BitVec 64}
    (behind : Library.Behind room z C w) (sp : z.sp = s.regs.SP_EL0 - BitVec.ofNat 64 F)
    (small : F + room ≤ 2^55) (fit : k + 8 ≤ n) (within : n ≤ F)
    (apart : ∀ q, C q → ¬ Claim.bytes (below s F) n q)
    (slot : Saved.Spill z.V (below s F + BitVec.ofNat 64 k) 8 x) :
    Saved.Spill w.V (below s F + BitVec.ofNat 64 k) 8 x := by
  intro i hi
  have pos : below s F + BitVec.ofNat 64 k + BitVec.ofNat 64 i =
      below s F + BitVec.ofNat 64 (k + i) := by rw [BitVec.add_assoc, BitVec.ofNat_add]
  exact (behind.same _ (fun c => apart _ c ⟨k + i, by omega, pos⟩)
    (Library.frame_apart sp small ⟨k + i, by omega, pos⟩)).trans (slot i hi)

theorem afterCall {v d : State} {pc target : BitVec 64}
    (f : Facts b plan E s) (valid : ¬ skip s) (r : Ready s z)
    (ent : PathCall.Entry E target pc s z v) (gives : (contract b own).Gives v d)
    (eq : ∀ q, KitMem.Untagged q → w.V q = memory d q)
    (behind : Library.Behind 64 z ((contract b own).Changes v) w) :
    rest b plan E s own m h (site (image b) 16) w := by
  have fit : count s ≤ 8 := Nat.le_of_not_gt fun bad => valid (.inr bad)
  have clear : ∀ q, (contract b own).Changes v q → ¬ Claim.bytes (below s 48) 32 q := by
    intro q c hit
    obtain ⟨i, hi, e⟩ := changed r ent q c
    obtain ⟨j, hj, p⟩ := hit
    have apart := CertiFFI.Card.Entry.CallSafety.Joint.local_apart f.stack
      (by decide : 48 ≤ 48 + 64) (by decide : 8 ≤ 48 + 64) (by decide : 32 ≤ 48) fit (by left; decide) i hi
    change 32 ≤ (buf s + BitVec.ofNat 64 i - below s 48).toNat at apart
    rw [← e, p, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at apart
    omega
  have saved : Slots s w.V := by
    have tr := slotBefore (n := 32) (k := 0) behind r.sp (by decide) (by decide) (by decide) clear r.slots.fp
    exact ⟨tr, slotBefore behind r.sp (by decide) (by decide) (by decide) clear r.slots.lr,
      slotBefore behind r.sp (by decide) (by decide) (by decide) clear r.slots.x19,
      slotBefore behind r.sp (by decide) (by decide) (by decide) clear r.slots.x20⟩
  refine tailPath f valid (behind.sp.trans r.sp) saved ?_ ?_
    ((behind.saved 19 (by decide) (by decide) (by decide)).trans r.x19)
    ((behind.saved 20 (by decide) (by decide) (by decide)).trans r.x20)
    (filledBack f valid r ent gives eq)
  · intro j hj lo hi
    exact (behind.saved j hj (by omega) (by omega)).trans (r.saved j hj lo hi)
  · intro q away
    refine (behind.same q ?_ (fun hit => away (Library.lent_in r.sp hit))).trans (r.far q away)
    intro ch
    exact away (CertiFFI.Card.Entry.CallSafety.Joint.local_own f.stack (by decide) fit q (changed r ent q ch))

theorem atCall (base : BitVec 64) : site (image base) 15 = base + BitVec.ofNat 64 0x5d0 := by
  simp [Layout.pc, Steps.adds.listing, image, BitVec.add_assoc]
theorem resume (base : BitVec 64) : base + BitVec.ofNat 64 0x5d0 + 4#64 = site (image base) 16 := by
  simp [Layout.pc, Steps.adds.listing, image, BitVec.add_assoc]
theorem callOK (base : BitVec 64) :
    Layout.callOK (image base).addsPC Steps.adds.listing 15 (base + BitVec.ofNat 64 0x560) = true := by
  have eq : Table.destination (site (image base) 15) 67108836#26 = base + BitVec.ofNat 64 0x560 := by
    rw [atCall]
    simp only [Table.destination, BitVec.add_assoc]
    exact congrArg (base + ·) (by decide +kernel)
  change (true && decide (Table.destination (site (image base) 15) 67108836#26 = _)) = true
  simp [eq]

theorem works (base : BitVec 64) (_page : base.toNat % 4096 = 0) (_low : base.toNat < 2^54) :
    WorksJoint header models base (fun _ _ => True) (fun _ _ => 112) none (exactly value) := by
  refine ⟨nofun, ?_⟩
  intro plan E s l good det start own hid m hs prem
  obtain ⟨_, ⟨assume, _⟩, _, _, _, lent, _⟩ := prem
  have stack : StackGiven (48 + 64) E s := lent (show (112 : Nat) ≠ 0 by decide)
  intro n ours all
  refine Rest.ends (all := areasOf s) (far := helper.far base own s) (more := []) start (startSnap s) ?_
  intro ret link
  have f : Facts base plan E s := ⟨l, good, det, stack, ret, link⟩
  by_cases bad : skip s
  · exact noCall f bad
  refine before f bad ?_
  intro z r
  have nz : base + BitVec.ofNat 64 0x560 ≠ 0#64 := by
    intro e
    have h := congrArg BitVec.toNat e
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h
    omega
  obtain ⟨there, _, assumed⟩ := assume nz
  have old := Library.Site.of (library := [base + BitVec.ofNat 64 0x560]) (i := 15) (out := z)
    f.layout good (callOK base) there (List.mem_cons_self ..) stack r.sp (by decide) (by decide) (by decide)
  have pos : Layout.pc (image base).addsPC Steps.adds.listing 15 = base + BitVec.ofNat 64 0x5d0 := atCall base
  rw [pos] at old
  rw [atCall]
  refine Rest.call (k := 0) (distance := 0x560) (target := base + BitVec.ofNat 64 0x560)
    (c := contract base own) (signs := false) (own := own) (room := 64) good det
    (fun v came due pay => (assumed .call 0x5d0 (List.mem_singleton.mpr rfl) [] v came due pay nofun).1)
    ⟨⟨_, rfl, rfl, rfl, rfl, List.mem_singleton.mpr rfl⟩, old.row, old.resume, old.stack, old.below, old.level⟩
    (fun v ent => (supply f bad r ent).2) ?_
  intro v d w ent gives _ eq behind
  rw [resume]
  exact afterCall f bad r ent gives eq behind
end CertiFFI.Card.Tests.Adds
end
end
