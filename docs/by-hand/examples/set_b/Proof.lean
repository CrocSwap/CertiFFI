module
public import OpenDoor.set_b
public import OpenDoor.set_b.Paths
public import CertiFFI.Card.Entry.CallSafety.Claim
public import CertiFFI.Card.Entry.CallSafety.StoreListWords
public import CertiFFI.Card.Entry.CallSafety.VersionSnapshots

@[expose] public noncomputable section
namespace OpenDoor.set_b
open CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety IsaWitness.Release.Export.Entry.CallSafety
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.CalleeFrame CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export
open CertiFFI.Card.Interrupt
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
open Steps.set_b

/-! ## 1. The claim. This statement is our own, built only from words of the library. `listing` also names the claim text
`Works` for this function. It is not used here. -/


/-- The function writes `v` to the 8 bytes at `p + 8`, reads nothing, and leaves every other byte below 2^55 that the
program can read, x0 to x30 and SP as they were. -/
def Writes (f : Claim.Code) (steps : Nat) : Prop :=
  ∀ (plan : AccessPlan) (E : Env) (s : State), Claim.Called f [] plan E s <|
    ∀ p v : BitVec 64, s.regs.gpr[0] = p → s.regs.gpr[1] = v →
      p.toNat % 8 = 0 → p.toNat + 16 ≤ 2^55 → WriteNormalOK E s (p + 8) 8 →
      Claim.Returns plan E s (Claim.bytes (p + 8) 8) steps fun t =>
        ∃ V, atState s s.regs.gpr s.regs.SP_EL0 none V t ∧
          Versions.wordView V (p + 8) 8 v ∧ Versions.Effect (Claim.memory s) V (p + 8) 8

/-! ## 2. From instructions to memory. The registers don't change: `out` has the registers of the start. -/

theorem stored (t : StateSnap) : (path0.out image t).V =
    patch t.V (baseOf t.g t.sp 0 + BitVec.ofInt 64 8) 8 (fun j => (t.g[1]).extractLsb' (8 * j) 8) := by
  change patch t.V _ 8 (fun j => (Sail.BitVec.castWidth (m := 8 * 8)
    (IsaWitness.Forms.Impl.LdstKit.storeData 64 1 (KitL1.onGpr t.g))).extractLsb' (8 * j) 8) = _
  rw [Versions.storeReg _ 1 (by decide), KitLoad.castWidth_same]
  rfl

/-! ## 3. The proof -/

theorem result : Writes code 2 := by
  intro plan E s l good det start p v hp hv al lo grant low lr
  have addr : baseOf (initial s).g (initial s).sp 0 + BitVec.ofInt 64 8 = p + 8 := by rw [← hp]; rfl
  have sum : (p + 8).toNat = p.toNat + 8 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by change p.toNat + 8 < 2^64; omega)
  have span : SpanAt (Claim.bytes (p + 8) 8)
      (baseOf (initial s).g (initial s).sp 0 + BitVec.ofInt 64 8) 8 8 := by
    rw [addr]; exact ⟨by omega, by omega, fun i hi => ⟨i, hi, rfl⟩⟩
  have right : WriteNormalOK E s (baseOf (initial s).g (initial s).sp 0 + BitVec.ofInt 64 8) 8 := by
    rw [addr]; exact grant
  obtain ⟨u, path, here, snap, log⟩ :=
    path0.body l good det s _ (initial s) span right s start (startSnap s)
  refine Finish.atRet (i := 1) (out := path0.out image (initial s)) l good det (by decide +kernel)
    path here snap log low lr rfl (fun t h => ?_) rfl
  refine ⟨_, h, ?_⟩
  have value : (initial s).g[1] = v := hv
  rw [stored, addr, value]
  exact ⟨Versions.wordView.ofPatch _ _ 8 _ (by decide), Versions.Effect.ofWord _ _ 8 _⟩

end OpenDoor.set_b
end

#print axioms OpenDoor.set_b.result
