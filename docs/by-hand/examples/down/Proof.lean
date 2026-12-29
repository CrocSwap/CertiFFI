/- SPDX-License-Identifier: Apache-2.0 -/
import CertiFFI.Card.Entry.CallSafety.JointClaim
import CertiFFI.Card.Entry.CallSafety.LibraryByHand
import CertiFFI.Card.Entry.CallSafety.KnownReturn
import CertiFFI.Card.Entry.CallSafety.LoopScalar
import CertiFFI.Card.Entry.CallSafety.AnywhereCalls
import OpenDoor.down
import OpenDoor.down.Paths
/-! A function that calls itself: `down(n)` = n + (n - 1) + ... + 1, for n up to 100. The claim speaks only of the start and the return, so all levels are a matter of the proof: `descend`, by induction on n. -/
noncomputable section
namespace OpenDoor.down
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Entry.CallSafety.Claim CertiFFI.Card.Entry.CallSafety.Claim.Memory CertiFFI.Card.Entry.CallSafety.Claim.Joint
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Release.Export
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open Steps.down
open KitMem (InFootX)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

/-! ## The statement -/
/-- x0 is n, at most 100. The limit is needed: `maxStack` is one fixed number, and each level takes 16 bytes. -/
abbrev header : Header :=
  { code := code, inputs := [⟨0, 0, 64, [(0, 100)]⟩],
    free18 := true, kept := 18, answer := .bits 0 0 64 }

def sum : Nat → Nat
  | 0 => 0
  | n + 1 => sum n + (n + 1)

/-- All levels together. The last one, n = 0, takes none. -/
def stack (x : header.Seen) (_ : header.Held) := 16 * (x.x 0).toNat

def value (x : header.Seen) (_ : header.Held) : End header :=
  .returns ⟨BitVec.ofNat 64 (sum (x.x 0).toNat), (), ⟨(), (), (), (), (), ()⟩, []⟩

theorem sound : header.sound 1600 = true := by decide +kernel

/-! ## One level -/
/-- The call of itself stays one, wherever Linux loads the file. -/
theorem callsItself (base : BitVec 64) :
    Layout.callOK (image base).downPC Steps.down.listing 4 ((image base).downPC + Steps.down.listing.entry) = true := by
  show Layout.callOK (base + 0x818#64) Steps.down.listing 4 (base + 0x818#64 + 0#64) = true
  rw [BitVec.add_assoc, SignedCall.callOK_shift]
  decide +kernel

theorem behindCall (base : BitVec 64) : Layout.pc (image base).downPC Steps.down.listing 4 + 4#64 = site (image base) 5 := by
  simp [Layout.pc, BitVec.add_assoc]

variable {base : BitVec 64}

/-- After the call: the sum in x0, and x19 to x30 as before. -/
def Post (n : Nat) (s : State) (g : Vector (BitVec 64) 31) : Prop :=
  g[0] = BitVec.ofNat 64 (sum n) ∧ ∀ j (hj : j < 31), 19 ≤ j → g[j] = s.regs.gpr[j]

theorem beforeCall (base : BitVec 64) (s : State) (n : Nat) (h : s.regs.gpr[0].toNat = n+1) :
    let g := (path1.out (image base) (initial s)).g
    g[0].toNat = n ∧ g[19] = BitVec.ofNat 64 (n+1) ∧
      ∀ j (hj : j < 31), 20 ≤ j → g[j] = s.regs.gpr[j] := by
  have mov : (LogicalShift.result .LogicalOp_ORR false
      (LogicalShift.Orr.operands ⟨1,0,0,0,31,19⟩) (KitL1.onGpr s.regs.gpr)).1 = s.regs.gpr[0] := by
    change (0#64 ||| (KitL1.rd64G 0 s.regs.gpr <<< (0 : Nat))) = _
    rw [BitVec.shiftLeft_zero, BitVec.zero_or, WordResult.read64 _ _ (by decide)]
    rfl
  let a := path1.after2 (image base) (initial s)
  have ga : a.g = s.regs.gpr.setIfInBounds 19 s.regs.gpr[0] :=
    congrArg (fun x => s.regs.gpr.setIfInBounds 19 x) mov
  have sub : (path1.out (image base) (initial s)).g = a.g.setIfInBounds 0 (a.g[0] - 1#64) :=
    congrArg (a.g.setIfInBounds 0) (Scalar.subX a.g (site (image base) 3) a.sp 0 0 1 (by decide))
  dsimp only
  rw [sub, ga]
  refine ⟨?_, ?_, ?_⟩
  · simp (disch := decide) only [Vector.getElem_setIfInBounds_self, Vector.getElem_setIfInBounds_ne]
    rw [BitVec.toNat_sub]
    have := s.regs.gpr[0].isLt
    simp only [BitVec.toNat_ofNat]
    omega
  · simp [← h]
  · intro j hj ge
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]

theorem afterCall (base : BitVec 64) (s v : State) (w : StateSnap) (n : Nat)
    (post : Post n v w.g) (arg19 : v.regs.gpr[19] = BitVec.ofNat 64 (n+1))
    (same : ∀ j (hj : j < 31), 20 ≤ j → j ≠ 30 → v.regs.gpr[j] = s.regs.gpr[j]) :
    Post (n+1) s (path2.out (image base) w s.regs.gpr[19] s.regs.gpr[30]).g := by
  have add : (path2.after5 (image base) w).g =
      w.g.setIfInBounds 0 (BitVec.ofNat 64 (sum (n+1))) := by
    apply congrArg (w.g.setIfInBounds 0)
    refine (Scalar.addLslX w.g 19 0 0 0 (by decide) (by decide)).trans ?_
    change w.g[0] + (w.g[19] <<< (0 : Nat)) = _
    rw [BitVec.shiftLeft_zero, post.1, post.2 19 (by decide) (by decide), arg19,
      ← BitVec.ofNat_add, sum]
  unfold Post path2.out path2.after6
  dsimp only
  rw [add]
  constructor
  · simp
  intro j hj ge
  by_cases a : j = 30
  · subst j; simp
  by_cases b : j = 19
  · subst j; simp
  simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
  exact (post.2 j hj ge).trans (same j hj (by omega) a)

/-- The number of instructions, for the run only. The claim does not tell it. -/
def count : Nat → Nat
  | 0 => 2
  | k+1 => 4 + (count k + 1) + 2 + 1

/-- The heart: from instruction 0 to the `ret` at 7, by induction on n. The inner call gets the lower 16 * n of the 16 * (n + 1) bytes.
The two saved words lie above them, so it can't change them (`KnownReturn.slot`). -/
theorem descend {plan : AccessPlan} {E : Env} (l : Steps.down.Loaded (image base) plan E)
    (good : E.Safe) (det : CodeDet E.code) (n : Nat) (s : State)
    (here : At E (site (image base) 0) s) (arg0 : s.regs.gpr[0].toNat = n)
    (lent : 16*n ≠ 0 → StackGiven (16*n) E s) :
    KnownReturn.Stops plan E (InFootX (below s (16*n)) (16*n)) (count n) s
      (below s (16*n)) (16*n) (Post n s) := by
  have ret := Layout.checkedRet l (i := 7) (by decide +kernel)
  induction n generalizing s with
  | zero =>
    obtain ⟨u,rz,cur,snap,log⟩ := path0.body (img := image base) l good det s
      (InFootX (below s (16*0)) (16*0)) (initial s)
      (Loop.zero64 _ 0 (by decide) (n := 0) arg0) s here (startSnap s)
    refine ⟨_,1,u,s.regs.gpr,(initial s).V,ret,rfl,rz,log,cur,snap,
      fun _ _ => rfl,?_,fun _ _ _ => rfl⟩
    exact BitVec.eq_of_toNat_eq arg0
  | succ n ih =>
    let b := below s (16*(n+1))
    let P := InFootX b (16*(n+1))
    have grant := (lent (by omega)).bytes
    have low := grant.low
    have top : (initial s).sp = b + BitVec.ofNat 64 (16*(n+1)) := FrameSlots.top _ _
    have addr : (initial s).sp + LoadStore.StpPre.offset ⟨1,126,30,31,19⟩ =
        b + BitVec.ofNat 64 (16*n) := by
      apply FrameSlots.move top
      rw [Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc,
        show BitVec.ofNat 64 16 + LoadStore.StpPre.offset ⟨1,126,30,31,19⟩ = 0#64 by decide +kernel,
        BitVec.add_zero]
    have acc := FrameSlots.grantAt grant (16*n) 16 16 (by omega) (by omega) (by decide) addr
    obtain ⟨u,r1,cur1,snap1,h1⟩ := path1.body (img := image base) l good det s P (initial s)
      ((Loop.zero64 _ 0 (by decide) (n := n+1) arg0).trans (by simp))
      acc.1 (FrameSlots.aligned grant (n+1) (by omega) top) acc.2 s here (startSnap s)
    let a := path1.out (image base) (initial s)
    have spA : a.sp = b + BitVec.ofNat 64 (16*n) := addr
    obtain ⟨dec,save,preserved⟩ := beforeCall base s n arg0
    -- The inner stack has the same bottom. Its top is the first saved byte.
    have child : ∀ v, KnownReturn.Entry E (site (image base) 0) (site (image base) 4 + 4#64) s a v →
        KnownReturn.Stops plan E P (count n) v (b + BitVec.ofNat 64 (16*0)) (16*n) (Post n v) := by
      intro v ent
      have pos := ent.sp.trans spA
      have eq : 16*0 + 16*n = 16*n := by omega
      have bot := KnownReturn.calleeBottom pos eq
      have hv : v.regs.gpr[0].toNat = n := by rw [ent.regs 0 (by decide) (by decide)]; exact dec
      have inner := ih v ent.cursor hv (by
        intro _
        obtain ⟨room,limit,lane⟩ := KnownReturn.calleeEntry grant pos (by omega) (by omega) (Nat.le_refl (16*n))
        exact ⟨KnownReturn.calleeGrant grant ent.walks pos eq (by omega),room,limit,lane⟩)
      exact (inner.at bot).widen (KnownReturn.calleeScope bot (by omega))
    obtain ⟨v,d,w,ent,post,rc,hc,curc,snapc,spW,eff⟩ :=
      KnownReturn.call (i := 4) (R := Post n) l l (by decide) good det (callsItself base)
        r1 cur1 snap1 child (fun _ _ h => h.2 30 (by decide) (by decide))
    have pair := FrameSlots.storePair (V := (initial s).V)
      (g := (initial s).g) (r := 19) (t := 30) (x := s.regs.gpr[19]) (y := s.regs.gpr[30]) rfl rfl addr
    -- The two slots start at offsets 16*n and 16*n + 8.
    have lo := KnownReturn.slot pair.1 eff (by omega) (by omega)
    have hi := KnownReturn.slot pair.2 eff (by omega) (by omega)
    have pos := spW.trans spA
    have read := FrameSlots.readPair grant (by omega) pos lo hi
    have span := (FrameSlots.grantAt grant (16*n) 16 8 (by omega) (by omega) (by decide) pos).1
    obtain ⟨t,r2,cur2,snap2,h2⟩ := path2.body (img := image base) l good det s P w
      s.regs.gpr[19] s.regs.gpr[30] span (FrameSlots.aligned grant n (by omega) pos)
      read d (behindCall base ▸ curc) snapc
    let z := path2.out (image base) w s.regs.gpr[19] s.regs.gpr[30]
    have restored : z.sp = s.regs.SP_EL0 := by
      change w.sp + BitVec.ofNat 64 16 = (initial s).sp
      rw [pos, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_succ]
      exact top.symm
    have store : Versions.Effect (initial s).V a.V b (16*(n+1)) := by
      exact FrameSlots.effect (V := (initial s).V) (U := (initial s).V) (b := b) (n := 16*(n+1)) (j := 16*n) (size := 16)
        (fun _ _ => rfl) (by omega) (by omega) addr
        (fun j => (KitStp.stpLE (IsaWitness.Forms.Impl.LdstKit.storeData 64 19 (KitL1.onGpr (initial s).g))
          (IsaWitness.Forms.Impl.LdstKit.storeData 64 30 (KitL1.onGpr (initial s).g))).extractLsb' (8*j) 8)
    refine ⟨_,_,t,z.g,z.V,ret,?_,(r1.append rc).append r2,(h1.append hc).append h2,cur2,
      ⟨snap2.1,snap2.2.1,snap2.2.2.1.trans restored,trivial,snap2.2.2.2.2⟩,
      KnownReturn.outside store eff (by omega),?_⟩
    · rfl
    exact afterCall base s v w n post ((ent.regs 19 (by decide) (by decide)).trans save)
      (fun j hj ge ne => (ent.regs j hj ne).trans (preserved j hj ge))

/-- The whole call: the last `ret` goes to the caller. -/
theorem returns {plan : AccessPlan} {E : Env} (l : Steps.down.Loaded (image base) plan E)
    (good : E.Safe) (det : CodeDet E.code) (n : Nat) (s : State)
    (here : At E (site (image base) 0) s) (arg0 : s.regs.gpr[0].toNat = n)
    (lent : 16*n ≠ 0 → StackGiven (16*n) E s) (link : s.regs.gpr[30] = E.ret) (low : E.ret.toNat < 2^55) :
    ∃ t g V, Run E (count n) s t ∧
      Recorded plan E (InFootX (below s (16*n)) (16*n)) (count n) s t ∧
      t.regs._PC = E.ret ∧ atState s g s.regs.SP_EL0 none V t ∧
      Versions.Effect (KnownReturn.bytes s) V (below s (16*n)) (16*n) ∧ Post n s g :=
  (descend l good det n s here arg0 lent).finish good det low (fun _ p => (p.2 30 (by decide) (by decide)).trans link)

/-! ## The claim -/
theorem argZero (s : State) : (header.seen s).x 0 = s.regs.gpr[0] := by
  change arg 64 s 0 = _
  simp [arg,reg]

theorem limit (base : BitVec 64) (E : Env) (s : State) (own : Own)
    (h : Hidden header.guard) (m : header.Held) (given : header.given base E s own h m) :
    stack (header.seen s) m ≤ 1600 ∧ stack (header.seen s) m % 16 = 0 := by
  have ok := given.2.2.2.2.1 ⟨0,0,64,[(0,100)]⟩ (List.mem_cons_self ..)
  simp [RegBits.ok, Ranges.has, reg] at ok
  unfold stack
  rw [argZero]
  omega

theorem works (base : BitVec 64) : WorksJoint header () base (fun _ _ => True) stack none (exactly value) := by
  refine ⟨nofun, ?_⟩
  intro plan E s l good det here own hid m hs prem depth ours areasHere low link
  let n := s.regs.gpr[0].toNat
  have size : stack (header.seen s) m = 16*n := by unfold stack; rw [argZero]
  have lent := prem.2.2.2.2.2.1
  rw [size] at lent
  let all := header.allAreas base s hid (stack (header.seen s) m) m ++ header.errnoArea own
  have area : (⟨true, below s (16*n), 16*n⟩ : Claim.Memory.Area) ∈ all := by
    unfold all
    rw [size]
    exact List.mem_append_left _ (List.mem_cons_self ..)
  obtain ⟨t,g,V,r,log,pc,snap,eff,post⟩ :=
    returns (plan := plan) (E := E) l good det n s here rfl lent link low
  have wide := log.widen (Q := InAreas all) (fun _ h => ⟨_,area,h⟩)
  refine ⟨_,t,r,wide,pc,nofun,_,rfl,nofun,g,V,rfl,snap,?_,?_,?_,nofun,trivial,trivial,?_,
    trivial,trivial,trivial,trivial,trivial,trivial⟩
  · intro j hj ge ne
    change 18 ≤ j at ge
    exact post.2 j hj (by omega)
  · simp [AllPoint]
  · change reg 64 g 0 = BitVec.ofNat 64 (sum (header.seen s |>.x 0).toNat)
    rw [argZero]
    simpa [reg] using post.1
  · intro q outside
    exact Library.outside_frame (s := s) (F := 16*n) (room := 0) eff q (outside _ area rfl)

end OpenDoor.down
end
