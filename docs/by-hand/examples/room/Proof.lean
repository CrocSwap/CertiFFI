module
public import OpenDoor.room
public import OpenDoor.room.Paths
public import CertiFFI.Card.Entry.CallSafety.FrameSlots
public import CertiFFI.Card.Entry.CallSafety.LoopScalar

/-! A function that signs its return address: `paciasp` at the start, `autiasp` before the return. -/
@[expose] public noncomputable section
namespace OpenDoor.room
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety CertiFFI.Card.Entry.CallSafety.Saved
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open IsaWitness.Release.Export.Walk (stp_pair)
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
open Steps.room

/-! ## 1. The claim -/

/-- One eighth more, and 13. The sum is modulo 2^64. -/
def model (n : BitVec 64) : BitVec 64 := n + n >>> 3 + 13#64

/-- The library's text `Claim.Frame` for a function with a stack frame of 16 bytes, with two more conditions, because the function
signs its return address: the chip and the system are as `Signing` says, and the return address has no bits above the address space.
That the function's own instructions leave the key alone is no condition: Lean proves it for each of them. -/
def Signed (code : Claim.Code) (steps : Nat) (value : BitVec 64 → BitVec 64) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State), Claim.Called code [] plan E s <|
    Pac.Signing (seeReset s).regs → (∀ i, Pac.topBit s ≤ i → (s.regs.gpr[30]).getLsbD i = false) →
    let bottom := s.regs.SP_EL0 - BitVec.ofNat 64 16
    ByteBudget E s bottom 16 →
    (16 ≤ s.regs.SP_EL0.toNat ∧ s.regs.SP_EL0.toNat ≤ 2^55 ∧ s.regs.SP_EL0.toNat % 16 = 0) →
    Claim.Returns plan E s (KitMem.InFootX bottom 16) steps fun t =>
      ∃ g V, atState s g s.regs.SP_EL0 none V t ∧ Claim.Kept 2 s g ∧
        Versions.Effect (Claim.memory s) V bottom 16 ∧ Claim.reg 64 g 0 = value (Claim.arg 64 s 0)

/-! ## 2. From instructions to registers -/

/-- The Arm model shifts right by an integer; for a number that is the usual shift. -/
theorem shiftRight (x : BitVec 64) (n : Nat) : AddSubShift.shiftV (AddSubShift.decShift 1#2) x n = x >>> n := by
  change x <<< (-(n : Int)) = x >>> n
  cases n with
  | zero =>
    rw [show -((0 : Nat) : Int) = Int.ofNat 0 from rfl]
    change x <<< 0 = x >>> 0
    simp
  | succ n =>
    rw [show -((n + 1 : Nat) : Int) = Int.negSucc n from rfl]
    rfl

theorem addLsrX (g : Vector (BitVec 64) 31) (rm rn rd : BitVec 5) (k : BitVec 6) (hm : rm.toNat < 31) (hn : rn.toNat < 31) :
    (AddSubShift.result false false ⟨1,1,rm,k,rn,rd⟩ (KitL1.onGpr g)).1 = g[rn.toNat] + (g[rm.toNat] >>> k.toNat) := by
  change (ArmFull.Functions.AddWithCarry (KitL1.rd64G rn g)
    (AddSubImm.opnd2 false (AddSubShift.shiftV (AddSubShift.decShift 1#2) (KitL1.rd64G rm g) k.toNat)) (AddSubImm.cin false)).1 = _
  rw [shiftRight, KitL1.awc_add64, WordResult.read64 g rn hn, WordResult.read64 g rm hm]

theorem down : LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩ = -16#64 := by decide +kernel
theorem up : BitVec.ofInt 64 16 = 16#64 := by decide

theorem registers (t : StateSnap) (lr x y back : BitVec 64) :
    (path0.out image t lr x y back).g[0] = model t.g[0] ∧
    ∀ j (hj : j < 31), 2 ≤ j → j ≠ 29 → j ≠ 30 → (path0.out image t lr x y back).g[j] = t.g[j] := by
  have a1 : (path0.after1 image t lr).g = t.g.setIfInBounds 30 lr := rfl
  have a2 : (path0.after2 image t lr).g = (path0.after1 image t lr).g.setIfInBounds 1 (t.g[0] + 13#64) := by
    refine congrArg (fun z => (path0.after1 image t lr).g.setIfInBounds 1 z) ((Transfer.addImm _ _ _ 1 0 13 (by decide)).trans ?_)
    show (path0.after1 image t lr).g[0] + _ = _
    rw [a1]; simp
  have a3 : (path0.after3 image t lr).g = (path0.after2 image t lr).g.setIfInBounds 29 ((path0.after2 image t lr).sp + 0#64) :=
    congrArg (fun z => (path0.after2 image t lr).g.setIfInBounds 29 z) (Transfer.addSP _ _ _ 29 0)
  have a4 : (path0.after4 image t lr).g = (path0.after3 image t lr).g.setIfInBounds 0 (t.g[0] + 13#64 + t.g[0] >>> 3) := by
    refine congrArg (fun z => (path0.after3 image t lr).g.setIfInBounds 0 z) ((addLsrX _ 0 1 0 3 (by decide) (by decide)).trans ?_)
    show (path0.after3 image t lr).g[1] + (path0.after3 image t lr).g[0] >>> 3 = _
    rw [a3, a2, a1]; simp
  have out : (path0.out image t lr x y back).g =
      (((path0.after4 image t lr).g.setIfInBounds 29 x).setIfInBounds 30 y).setIfInBounds 30 back := rfl
  constructor
  · rw [out, a4]
    simp only [model]
    simp
    ac_rfl
  · intro j hj low n29 n30
    rw [out, a4, a3, a2, a1]
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]

/-! ## 3. The proof -/

theorem result : Signed code 8 model := by
  intro plan E s l good det start sign user bottom grant fits low lr
  let t := initial s
  let mark := Pac.linkAt s t.g[30] t.sp
  have base : t.sp + -16#64 = bottom + BitVec.ofNat 64 0 := by
    show s.regs.SP_EL0 + -16#64 = s.regs.SP_EL0 - 16#64 + 0#64
    rw [BitVec.add_zero, BitVec.sub_eq_add_neg]
  have again : t.sp + -16#64 + 16#64 = t.sp := by rw [BitVec.add_assoc]; simp
  have spStart : (path0.after0 image t mark).sp + LoadStore.StpPre.offset ⟨1, 126, 30, 31, 29⟩ = t.sp + -16#64 := by rw [down]; rfl
  have spEnd : (path0.after4 image t mark).sp = t.sp + -16#64 := spStart
  have store := FrameSlots.grantAt grant 0 16 16 (by decide) (by decide) (by decide) base
  have load := FrameSlots.grantAt grant 0 16 8 (by decide) (by decide) (by decide) base
  have stack : stackOK (path0.after0 image t mark).sp 31 :=
    FrameSlots.aligned grant 1 (by decide) (FrameSlots.top s.regs.SP_EL0 16)
  have stack' : stackOK (path0.after4 image t mark).sp 31 := by
    rw [spEnd]; exact FrameSlots.aligned grant 0 (by decide) base
  have mem : (path0.after4 image t mark).V = CertiFFI.Card.Walk.patch t.V (t.sp + -16#64) 16
      (fun i => (SvebM1b.pair16 t.g[29] mark).extractLsb' (8 * i) 8) := by
    simp only [path0.after4, path0.after3, path0.after2, path0.after1, ByteAccess.savePair, stp_pair]
    rw [spStart]
    have low : IsaWitness.Forms.Impl.LdstKit.storeData 64 29#5 (KitL1.onGpr (path0.after0 image t mark).g) = t.g[29] := by
      simp [IsaWitness.Forms.Impl.LdstKit.storeData, KitL1.onGpr, Sail.BitVec.castWidth, path0.after0]
    have high : IsaWitness.Forms.Impl.LdstKit.storeData 64 30#5 (KitL1.onGpr (path0.after0 image t mark).g) = mark := by
      simp [IsaWitness.Forms.Impl.LdstKit.storeData, KitL1.onGpr, Sail.BitVec.castWidth, path0.after0]
    exact congrArg (CertiFFI.Card.Walk.patch t.V (t.sp + -16#64) 16)
      (funext fun j => congrArg (fun x : BitVec (16 * 8) => x.extractLsb' (8 * j) 8) (congr (congrArg SvebM1b.pair16 low) high))
  obtain ⟨u, path, here, ⟨snap, -⟩, log⟩ := path0.body (img := image) l good det s (KitMem.InFootX bottom 16) sign t mark t.g[29] mark t.g[30] rfl user
    (by rw [spStart]; exact store.1) stack (by rw [spStart]; exact store.2) (by rw [spEnd]; exact load.1) stack'
    (by rw [spEnd, mem]; exact (Spill.store _ _ 16 _ (by decide)).read store.2.normal store.2.access.low)
    (by
      show ((_ : Vector (BitVec 64) 31).setIfInBounds 30 mark)[30] = Pac.linkAt s t.g[30] ((path0.after4 image t mark).sp + BitVec.ofInt 64 16)
      rw [spEnd, up, again]; simp [mark])
    user s start ⟨startSnap s, Pac.SameKey.refl s⟩
  obtain ⟨value, others⟩ := registers t mark t.g[29] mark t.g[30]
  have kept : Claim.Kept 2 s (path0.out image t mark t.g[29] mark t.g[30]).g := by
    intro j hj from2
    by_cases h30 : j = 30
    · subst h30; simp [path0.out, path0.after6, t, initial]
    by_cases h29 : j = 29
    · subst h29; simp [path0.out, path0.after6, path0.after5, t, initial]
    exact others j hj from2 h29 h30
  refine Finish.atRet (i := 7) (out := path0.out image t mark t.g[29] mark t.g[30]) l good det (by decide +kernel)
    path here snap log low lr (kept 30 (by decide) (by decide)) (fun d h => ?_) rfl
  have sp : (path0.out image t mark t.g[29] mark t.g[30]).sp = s.regs.SP_EL0 := by
    show (path0.after4 image t mark).sp + BitVec.ofInt 64 16 = t.sp
    rw [spEnd, up, again]
  refine ⟨_, (path0.out image t mark t.g[29] mark t.g[30]).V, ⟨h.1, h.2.1, h.2.2.1.trans sp, trivial, h.2.2.2.2⟩, kept, ?_, ?_⟩
  · show Versions.Effect _ (path0.after4 image t mark).V bottom 16
    rw [mem, show bottom = t.sp + -16#64 from (base.trans (BitVec.add_zero _)).symm]
    exact Versions.Effect.ofPatch _ _ _ _
  · simp only [Claim.reg, Claim.arg, dite_true, show (0 : Nat) < 31 by decide]
    exact value

end OpenDoor.room
end

#print axioms OpenDoor.room.result
