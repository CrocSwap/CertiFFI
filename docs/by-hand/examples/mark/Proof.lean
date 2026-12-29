module
public import OpenDoor.mark
public import OpenDoor.mark.Paths
public import CertiFFI.Card.Entry.CallSafety.Claim
public import CertiFFI.Card.Entry.CallSafety.StoreListWords
public import CertiFFI.Card.Entry.CallSafety.VersionSnapshots

@[expose] public noncomputable section
namespace OpenDoor.mark
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
open Steps.mark

/-- The function writes `v` to the 8 bytes at `p` and `w` to those at `p + 16`, reads nothing, and leaves every other
byte that the program can read, x0 to x30 and SP as they were. -/
def WritesTwo (f : Claim.Code) (steps : Nat) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State), Claim.Called f [] plan E s <|
    ∀ p v w : BitVec 64, s.regs.gpr[0] = p → s.regs.gpr[1] = v → s.regs.gpr[2] = w →
      p.toNat % 8 = 0 → p.toNat + 24 ≤ 2^55 → WriteNormalOK E s p 8 → WriteNormalOK E s (p + 16) 8 →
      Claim.Returns plan E s (fun x => Claim.bytes p 8 x ∨ Claim.bytes (p + 16) 8 x) steps fun t =>
        ∃ V, atState s s.regs.gpr s.regs.SP_EL0 none V t ∧ Versions.wordView V p 8 v ∧
          Versions.wordView V (p + 16) 8 w ∧
          ∀ q, ¬ Claim.bytes p 8 q → ¬ Claim.bytes (p + 16) 8 q → V q = Claim.memory s q

/-- A byte that lies outside the `n` bytes at `p` is as before a store to them. -/
theorem outside {V U : Bytes} {p q : BitVec 64} {n : Nat} (h : Versions.Effect V U p n) (out : ¬ Claim.bytes p n q) :
    U q = V q :=
  h q (Nat.le_of_not_lt fun inside => out ⟨(q - p).toNat, inside, by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩)

/-- The memory after both stores: one `patch` around the other. -/
theorem stored (t : StateSnap) : (path0.out image t).V =
    patch (patch t.V (baseOf t.g t.sp 0 + BitVec.ofInt 64 0) 8 (fun j => (t.g[1]).extractLsb' (8 * j) 8))
      (baseOf t.g t.sp 0 + BitVec.ofInt 64 16) 8 (fun j => (t.g[2]).extractLsb' (8 * j) 8) := by
  change patch (patch t.V _ 8 (fun j => (Sail.BitVec.castWidth (m := 8 * 8)
      (IsaWitness.Forms.Impl.LdstKit.storeData 64 1 (KitL1.onGpr t.g))).extractLsb' (8 * j) 8)) _ 8
    (fun j => (Sail.BitVec.castWidth (m := 8 * 8)
      (IsaWitness.Forms.Impl.LdstKit.storeData 64 2 (KitL1.onGpr t.g))).extractLsb' (8 * j) 8) = _
  rw [Versions.storeReg _ 1 (by decide), Versions.storeReg _ 2 (by decide), KitLoad.castWidth_same, KitLoad.castWidth_same]
  rfl

theorem result : WritesTwo code 3 := by
  intro plan E s l good det start p v w hp hv hw al lo first second low lr
  have addr0 : baseOf (initial s).g (initial s).sp 0 + BitVec.ofInt 64 0 = p := by rw [← hp]; exact BitVec.add_zero _
  have addr1 : baseOf (initial s).g (initial s).sp 0 + BitVec.ofInt 64 16 = p + 16 := by rw [← hp]; rfl
  have sum : (p + 16).toNat = p.toNat + 16 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by change p.toNat + 16 < 2^64; omega)
  have span1 : SpanAt (fun x => Claim.bytes p 8 x ∨ Claim.bytes (p + 16) 8 x) (baseOf (path0.after0 image (initial s)).g
      (path0.after0 image (initial s)).sp 0 + BitVec.ofInt 64 16) 8 8 := by
    change SpanAt _ (baseOf (initial s).g (initial s).sp 0 + BitVec.ofInt 64 16) 8 8
    rw [addr1]; exact ⟨by omega, by omega, fun i hi => .inr ⟨i, hi, rfl⟩⟩
  have right1 : WriteNormalOK E s (baseOf (path0.after0 image (initial s)).g
      (path0.after0 image (initial s)).sp 0 + BitVec.ofInt 64 16) 8 := by
    change WriteNormalOK E s (baseOf (initial s).g (initial s).sp 0 + BitVec.ofInt 64 16) 8
    rw [addr1]; exact second
  obtain ⟨u, path, here, snap, log⟩ := path0.body l good det s _ (initial s)
    (by rw [addr0]; exact ⟨by omega, by omega, fun i hi => .inl ⟨i, hi, rfl⟩⟩) (by rw [addr0]; exact first)
    span1 right1 s start (startSnap s)
  refine Finish.atRet (i := 2) (out := path0.out image (initial s)) l good det (by decide +kernel)
    path here snap log low lr rfl (fun t h => ?_) rfl
  refine ⟨_, h, ?_⟩
  have one : (initial s).g[1] = v := hv
  have two : (initial s).g[2] = w := hw
  rw [stored, addr0, addr1, one, two]
  have effect0 := Versions.Effect.ofWord (Claim.memory s) p 8 v
  have effect1 := Versions.Effect.ofWord (patch (Claim.memory s) p 8 fun j => v.extractLsb' (8 * j) 8) (p + 16) 8 w
  -- The second store does not reach the bytes of the first.
  have apart : Versions.Apart (p + 16) 8 p 8 := by
    have a := Versions.Apart.offset (base := p) 16 8 0 8 (by decide)
    rwa [show p + BitVec.ofInt 64 0 = p from BitVec.add_zero _] at a
  exact ⟨(Versions.wordView.ofPatch _ p 8 v (by decide)).carry (effect1.keep apart),
    Versions.wordView.ofPatch _ (p + 16) 8 w (by decide),
    fun q a b => (outside effect1 b).trans (outside effect0 a)⟩

end OpenDoor.mark
end

#print axioms OpenDoor.mark.result
