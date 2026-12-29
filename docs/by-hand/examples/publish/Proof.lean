import OpenDoor.publish
import OpenDoor.publish.Paths
import CertiFFI.Card.Entry.CallSafety.Claim
import CertiFFI.Card.Entry.CallSafety.StoreListWords
import CertiFFI.Card.Entry.CallSafety.VersionSnapshots

/-! `publish` stores a number, and then 1 with release order: str x1, [x0], #8; mov w1, #1; stlr w1, [x0]; ret. The step of STLR is `single2.step`: it
stands in no `path`. This theorem speaks of the one thread that runs the function. It does NOT say that another thread that sees the 1 also sees the
number. That is why the function uses STLR, and nothing here shows it. -/
noncomputable section
namespace OpenDoor.publish
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
open Steps.publish

/-- The function writes `v` to the 8 bytes at `p` and 1 to the 4 bytes at `p + 8`, reads nothing, and leaves every other byte that the program can
read, x2 to x30 and SP as they were. -/
def Publishes (f : Claim.Code) (steps : Nat) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State), Claim.Called f [] plan E s <|
    ∀ p v : BitVec 64, s.regs.gpr[0] = p → s.regs.gpr[1] = v → p.toNat % 8 = 0 → p.toNat + 16 ≤ 2^55 →
      WriteNormalOK E s p 8 → WriteNormalOK E s (p + 8) 4 →
      Claim.Returns plan E s (fun x => Claim.bytes p 8 x ∨ Claim.bytes (p + 8) 4 x) steps fun t =>
        ∃ g V, atState s g s.regs.SP_EL0 none V t ∧ Claim.Kept 2 s g ∧ Versions.wordView V p 8 v ∧ Versions.wordView V (p + 8) 4 1 ∧
          ∀ q, ¬ Claim.bytes p 8 q → ¬ Claim.bytes (p + 8) 4 q → V q = Claim.memory s q

/-- A byte that lies outside the `n` bytes at `p` is as before a store to them. -/
theorem outside {V U : Bytes} {p q : BitVec 64} {n : Nat} (h : Versions.Effect V U p n) (out : ¬ Claim.bytes p n q) :
    U q = V q :=
  h q (Nat.le_of_not_lt fun inside => out ⟨(q - p).toNat, inside, by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩)

/-- The memory after the first store. -/
theorem stored (t : StateSnap) : (path0.out image t).V = patch t.V (baseOf t.g t.sp 0) 8 (fun j => (t.g[1]).extractLsb' (8 * j) 8) := by
  change patch t.V _ 8 (fun j => (Sail.BitVec.castWidth (m := 8 * 8)
    (IsaWitness.Forms.Impl.LdstKit.storeData 64 1 (KitL1.onGpr t.g))).extractLsb' (8 * j) 8) = _
  rw [Versions.storeReg _ 1 (by decide), KitLoad.castWidth_same]
  rfl

/-- What STLR stores: the lower half of x1, which holds 1. -/
theorem one (t : StateSnap) : SingleSteps.low (path0.out image t).g 1 4 = 1 := by
  have h : (path0.out image t).g[1]? = some (KitL1.moveWideG .MoveWideOp_Z (⟨0, 0, 1, 1⟩ : MoveWide.Fields) (path0.after0 image t).g) :=
    Vector.getElem?_setIfInBounds_self_of_lt (by decide)
  unfold SingleSteps.low
  rw [show (1 : BitVec 5).toNat = 1 from rfl, h]
  -- MOVZ does not read its register, so the value can be computed with any registers.
  change BitVec.extractLsb' 0 (4 * 8) (KitL1.moveWideG .MoveWideOp_Z (⟨0, 0, 1, 1⟩ : MoveWide.Fields) (Vector.replicate 31 0)) = 1
  decide +kernel

theorem result : Publishes code 4 := by
  intro plan E s l good det start p v hp hv al lo first second low lr
  have addr0 : baseOf (initial s).g (initial s).sp 0 = p := hp
  have sum : (p + 8).toNat = p.toNat + 8 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by change p.toNat + 8 < 2^64; omega)
  have addr1 : baseOf (path0.out image (initial s)).g (path0.out image (initial s)).sp 0 = p + 8 := by
    have h : (path0.out image (initial s)).g[0]? = some (baseOf (initial s).g (initial s).sp 0 + BitVec.ofInt 64 8) :=
      (Vector.getElem?_setIfInBounds_ne (by decide)).trans (Vector.getElem?_setIfInBounds_self_of_lt (by decide))
    change (path0.out image (initial s)).g[0]?.getD 0 = p + 8
    rw [h, addr0]; rfl
  -- the two instructions before STLR
  obtain ⟨u, path, here, snap, log⟩ := path0.body l good det s (fun x => Claim.bytes p 8 x ∨ Claim.bytes (p + 8) 4 x) (initial s)
    (by rw [addr0]; exact ⟨by omega, by omega, fun i hi => .inl ⟨i, hi, rfl⟩⟩) (by rw [addr0]; exact first) s start (startSnap s)
  -- STLR
  obtain ⟨w, path', here', snap', log'⟩ := single2.step l good det s (fun x => Claim.bytes p 8 x ∨ Claim.bytes (p + 8) 4 x) (path0.out image (initial s))
    (by rw [addr1]; exact ⟨by omega, by omega, fun i hi => .inr ⟨i, hi, rfl⟩⟩) (by rw [addr1]; exact second) u here snap
  refine Finish.atRet (i := 3) l good det (by decide +kernel) (path.append path') here' snap' (log.append log') low lr ?_ (fun t h => ?_) rfl
  · simp [path0.out, path0.after1, path0.after0, initial]
  refine ⟨_, _, h, ?_, ?_⟩
  · intro r hr lt
    simp [path0.out, path0.after1, path0.after0, initial, show ¬ 0 = r by omega, show ¬ 1 = r by omega]
  have number : (initial s).g[1] = v := hv
  rw [addr1, one, stored, addr0, number]
  have effect0 := Versions.Effect.ofWord (Claim.memory s) p 8 v
  have effect1 := Versions.Effect.ofWord (patch (Claim.memory s) p 8 fun j => v.extractLsb' (8 * j) 8) (p + 8) 4 1
  -- The second store does not reach the bytes of the first.
  have apart : Versions.Apart (p + 8) 4 p 8 := by
    have a := Versions.Apart.offset (base := p) 8 4 0 8 (by decide)
    rwa [show p + BitVec.ofInt 64 0 = p from BitVec.add_zero _] at a
  exact ⟨(Versions.wordView.ofPatch _ p 8 v (by decide)).carry (effect1.keep apart), Versions.wordView.ofPatch _ (p + 8) 4 1 (by decide),
    fun q a b => (outside effect1 b).trans (outside effect0 a)⟩

end OpenDoor.publish
end

#print axioms OpenDoor.publish.result
