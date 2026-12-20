module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.Libc.Memmove
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk
open SvebM1b KitL1 S3RebuildCfg CycleKeepsUserSplitPL KitMem
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.LoadStore
open IsaWitness.Forms.Impl.LdstKit (dbytes loadVal storeData)
set_option autoImplicit false

theorem roundtrip (g : Vector (BitVec 64) 31) (b : BitVec 8) :
    ((Sail.BitVec.castWidth (storeData (StrbImmU.dsz ⟨0,3,4⟩) 4#5
        (onGpr (g.setIfInBounds 4 (loadVal (LdrbImmU.dsz ⟨0,1,4⟩) (LdrbImmU.regsz ⟨0,1,4⟩) false
          (Sail.BitVec.castWidth b))))) :
      BitVec (dbytes (StrbImmU.dsz ⟨0,3,4⟩) * 8)).extractLsb' (8 * 0) 8) = b := by
  show ((Sail.BitVec.castWidth (storeData 8 4#5
        (onGpr (g.setIfInBounds 4 (loadVal 8 32 false (Sail.BitVec.castWidth b))))) :
      BitVec 8).extractLsb' 0 8) = b
  simp [storeData, loadVal, onGpr, Sail.BitVec.castWidth, Sail.BitVec.zeroExtend]
  exact BitVec.eq_of_toNat_eq (by simp [BitVec.extractLsb, BitVec.extractLsb'])

variable {e : Ent} {s₀ : State}

theorem copied_step {j : Nat} {p : Ent.Row} (inv : Inv e j p)
    (cp : ∀ i < j, p.2 (e.dst + BitVec.ofNat 64 i) = e.V (e.src + BitVec.ofNat 64 i))
    (rd : ∃ b, e.V (e.src + BitVec.ofNat 64 j) = some b)
    (below : e.dst.toNat < e.src.toNat) (low : e.src.toNat + j < 2^55) :
    ∀ i < j + 1, (iter p).2 (e.dst + BitVec.ofNat 64 i) = e.V (e.src + BitVec.ofNat 64 i) := by
  obtain ⟨g,V⟩ := p
  obtain ⟨h0,h1,h2,h3,h30,out⟩ := inv
  simp only at h0 h1 h2 h3 h30 out cp
  obtain ⟨b,hb⟩ := rd
  intro i hi
  simp only [iter, Ent.body, patch]
  have g3 : ∀ v : BitVec 64, (g.setIfInBounds 4 v)[3] = e.dst + BitVec.ofNat 64 j := by
    intro v
    simp [h3]
  simp only [g3]
  have d1 : dbytes (StrbImmU.dsz ⟨0,3,4⟩) = 1 := by decide
  by_cases hij : i = j
  · subst hij
    have z : (e.dst + BitVec.ofNat 64 i - (e.dst + BitVec.ofNat 64 i)).toNat = 0 := by simp
    have d : 0 < dbytes (StrbImmU.dsz ⟨0,3,4⟩) := by decide
    simp only [z, d, ↓reduceIte]
    rw [roundtrip, h1, out _ (by bv_omega), hb]
    rfl
  · have ne : ¬ (e.dst + BitVec.ofNat 64 i - (e.dst + BitVec.ofNat 64 j)).toNat <
        dbytes (StrbImmU.dsz ⟨0,3,4⟩) := by
      rw [d1]
      bv_omega
    simp only [ne, ↓reduceIte]
    exact cp i (by omega)

/-- At the head of iteration `j` the first `j` destination bytes hold the original source bytes. -/
theorem copied (ok : Ok e s₀) {j : Nat} (hj : j ≤ e.n) :
    ∀ i < j, (e.rowAt (5 + 6 * j)).2 (e.dst + BitVec.ofNat 64 i) =
      e.V (e.src + BitVec.ofNat 64 i) := by
  have lo := ok.low
  induction j with
  | zero => intro i hi; omega
  | succ j ih =>
    rw [head_succ (by omega)]
    exact copied_step (inv_head (by omega) (by omega)) (ih (by omega))
      (ok.readable j (by omega)) ok.below (by omega)

/-- The forward copy, with what it leaves in memory: every destination byte holds the original
source byte, and every low byte outside the destination range is as at entry. -/
theorem forwardCopy (ok : Ok e s₀) : ∃ t, (table e).Returned s₀ t ∧
    (∀ i < e.n, el0ReadByte? (seeReset t) (e.dst + BitVec.ofNat 64 i) =
      e.V (e.src + BitVec.ofNat 64 i)) ∧
    (∀ q, Untagged q → ¬ (q - e.dst).toNat < e.n → el0ReadByte? (seeReset t) q = e.V q) ∧
    t.regs.gpr[0] = e.dst := by
  obtain ⟨t,ret,row⟩ := forward ok
  have lo := ok.low
  have bl := ok.below
  have last : e.rowAt (table e).len = e.rowAt (5 + 6 * e.n) := by
    show e.rowAt (6 * e.n + 5 + 1) = _
    rw [row_last, show 6 * e.n + 5 = 5 + 6 * e.n by omega]
  have inv := inv_head (e := e) (Nat.le_refl e.n) (by omega)
  refine ⟨t,ret,?_,?_,?_⟩
  · intro i hi
    rw [row.view _ (by show _ < _; bv_omega)]
    show (e.rowAt (table e).len).2 _ = _
    rw [last]
    exact copied ok (Nat.le_refl _) i hi
  · intro q hq out
    rw [row.view q hq]
    show (e.rowAt (table e).len).2 _ = _
    rw [last]
    exact inv.out q out
  · rw [row.gpr]
    show (e.rowAt (table e).len).1[0] = _
    rw [last]
    exact inv.x0
end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees.Libc.Memmove
end
