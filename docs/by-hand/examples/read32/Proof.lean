module
public import OpenDoor.read32
public import OpenDoor.read32.Paths
public import CertiFFI.Card.Entry.CallSafety.Claim
public import CertiFFI.Card.Entry.CallSafety.StructRead
public import CertiFFI.Card.Entry.CallSafety.VersionSnapshots

@[expose] public noncomputable section
namespace OpenDoor.read32
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
open Steps.read32

/-- The function reads the four bytes `b 0` to `b 3` at `p`, which may be any address, and returns the number whose
lowest byte is `b 0`. It touches only these bytes, and changes no memory. -/
def Reads (f : Claim.Code) (steps : Nat) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State), Claim.Called f [] plan E s <|
    ∀ (p : BitVec 64) (b : Nat → BitVec 8), s.regs.gpr[0] = p → p.toNat + 4 ≤ 2^55 →
      (∀ j < 4, ReadOK s (Claim.memory s) (p + BitVec.ofNat 64 j) 1 (b j)) →
      Claim.Returns plan E s (Claim.bytes p 4) steps fun t =>
        ∃ g, atState s g s.regs.SP_EL0 none (Claim.memory s) t ∧ Claim.Kept 1 s g ∧
          Claim.reg 64 g 0 = (b 3 ++ b 2 ++ b 1 ++ b 0).setWidth 64

/-- Single readable bytes are one readable number. -/
theorem joined {s : State} {V : Bytes} {p : BitVec 64} {n : Nat} {b : Nat → BitVec 8} (low : p.toNat + n ≤ 2^55)
    (h : ∀ j < n, ReadOK s V (p + BitVec.ofNat 64 j) 1 (b j)) : ReadOK s V p n (Versions.pack b n) where
  bytes := Versions.View.packWord fun j hj => by simpa using (h j hj).bytes 0 (by decide)
  normal j hj := by simpa using (h j hj).normal 0 (by decide)
  low := low

theorem packed (b : Nat → BitVec 8) :
    (Versions.pack b 4).setWidth 64 = (b 3 ++ b 2 ++ b 1 ++ b 0).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Versions.pack, BitVec.append_eq, BitVec.getLsbD_append, BitVec.getLsbD_cast, BitVec.getLsbD_setWidth]
  repeat' split
  all_goals first | rfl | omega | (congr 2; omega) | simp_all

theorem registers (t : StateSnap) (d : BitVec 32) : (path0.out image t d).g = t.g.setIfInBounds 0 (d.setWidth 64) :=
  congrArg (fun z => t.g.setIfInBounds 0 z) (Transfer.loadW _ (by decide))

theorem result : Reads code 2 := by
  intro plan E s l good det start p b hp lo read low lr
  have addr : baseOf (initial s).g (initial s).sp 0 + BitVec.ofInt 64 0 = p := by rw [← hp]; exact BitVec.add_zero _
  obtain ⟨u, path, here, snap, log⟩ := path0.body l good det s (Claim.bytes p 4) (initial s) (Versions.pack b 4)
    (by rw [addr]; exact ⟨lo, Nat.mod_one _, fun i hi => ⟨i, hi, rfl⟩⟩) (by rw [addr]; exact joined lo read)
    s start (startSnap s)
  have kept : Claim.Kept 1 s (path0.out image (initial s) (Versions.pack b 4)).g := by
    intro j hj hi
    rw [registers]
    simp (disch := omega) only [Vector.getElem_setIfInBounds_ne]
    rfl
  refine Finish.atRet (i := 1) (out := path0.out image (initial s) (Versions.pack b 4)) l good det (by decide +kernel)
    path here snap log low lr (kept 30 (by decide) (by decide)) (fun t h => ?_) rfl
  refine ⟨_, ⟨h.1, h.2.1, h.2.2.1, trivial, h.2.2.2.2⟩, kept, ?_⟩
  simp only [Claim.reg, registers, dite_true, show (0 : Nat) < 31 by decide]
  simpa using packed b

end OpenDoor.read32
end

#print axioms OpenDoor.read32.result
