/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Execution.Assumptions.Premises
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.ReadableLeaf
public import IsaWitness.ModelIface.Arch.Interface.S3Fetch
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchControl

open IsaWitness.Release.Export.Assumptions (RunPremises)
@[expose] public noncomputable section

/-! # User Lane L1: `WordPremises.of_flat` (D1040, v10 `FetchAlternative` + `WordFromFlat`) -/

open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Translate IsaWitness.Std.Release

open CertiFFI.Card.Execution.Assumptions
open IsaWitness.Cycle.Proof.User
namespace CertiFFI.Card.Execution.Proof
set_option autoImplicit false

theorem altWord_of_fetch [hF : IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [hFC : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
    {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (h : RunPremises s c acc) {P : BitVec 32 → Prop}
    (hal : s.regs._PC.toNat % 4 = 0)
    (hw : ∀ w, fetchWord? s s.regs._PC = some w → P w) :
    ∀ alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        P (readWordLE (applyUpdate c.ee s.mem alt.update) pa) := by
  intro alt hm pa a g p hok
  cases h.tr with
  | fault k lvl _ _ hf =>
    rw [hf alt hm] at hok
    cases hok
  | mapped scope _ allOk =>
    obtain ⟨q, _, _, _, he, hMM, -, hb⟩ := allOk alt hm
    cases he.symm.trans hok
    obtain ⟨a', _, -, ha', -, hfa, -, -⟩ := hFC.ifetchAcc_run h.hacc
    subst a'
    have hl := hF.singleAlt c (memOf s) (accessOf acc true) s.regs._PC h.noResidual
    have hs : (translate c (memOf s) (accessOf acc true) s.regs._PC).alts = [alt] := by
      generalize (translate c (memOf s) (accessOf acc true) s.regs._PC).alts = l at hl hm ⊢
      cases l with
      | nil => cases hm
      | cons x xs =>
        cases xs with
        | nil => simp only [List.mem_singleton] at hm; rw [hm]
        | cons => simp at hl
    apply hw
    refine hF.fetchWord_readWordLE s _ c _ _ scope.cfg hal ?_ hMM hb
    rw [← hfa]
    unfold okResult
    rw [hs]
    rcases alt with ⟨o, u⟩
    simp only at he
    subst he
    rfl

theorem flatWordAt_eq_fetch {s : State} {v : BitVec 64} {w : BitVec 32}
    (f : BitVec 64 → BitVec 8)
    (hr : ∀ i : Fin 4, ReadableLeaf s (v + BitVec.ofNat 64 i.val))
    (hm : ∀ i : Fin 4, ∀ b, el0ReadByte? s (v + BitVec.ofNat 64 i.val) = some b →
      f (v + BitVec.ofNat 64 i.val) = b)
    (hw : fetchWord? s v = some w) : flatWordAt f v = w := by
  have byte (i : Fin 4) (b : BitVec 8)
      (h : el0FetchByte? s (v + BitVec.ofNat 64 i.val) = some b) :
      f (v + BitVec.ofNat 64 i.val) = b := hm i b (readableLeaf_fetch_read (hr i) h)
  unfold fetchWord? at hw
  rcases h0 : el0FetchByte? s v with _ | b0 <;>
    simp only [h0, Option.bind_eq_bind, Option.bind_some, Option.bind_none] at hw
  · cases hw
  rcases h1 : el0FetchByte? s (v + 1) with _ | b1 <;>
    simp only [h1, Option.bind_some, Option.bind_none] at hw
  · cases hw
  rcases h2 : el0FetchByte? s (v + 2) with _ | b2 <;>
    simp only [h2, Option.bind_some, Option.bind_none] at hw
  · cases hw
  rcases h3 : el0FetchByte? s (v + 3) with _ | b3 <;>
    simp only [h3, Option.bind_some, Option.bind_none] at hw
  · cases hw
  have e0 : f v = b0 := by simpa using byte 0 b0 (by simpa using h0)
  have e1 : f (v + 1) = b1 := byte 1 b1 h1
  have e2 : f (v + 2) = b2 := byte 2 b2 h2
  have e3 : f (v + 3) = b3 := byte 3 b3 h3
  cases hw
  unfold flatWordAt
  rw [e0, e1, e2, e3]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_cast, BitVec.append_eq, BitVec.toNat_append, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  have hor (x y : Nat) (hy : y < 2 ^ 8) : x * 2 ^ 8 ||| y = x * 2 ^ 8 + y := by
    rw [Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt hy]
  rw [hor _ _ b0.isLt, hor _ _ b1.isLt, hor _ _ b2.isLt]
  have hlt : b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat < 2 ^ 32 := by
    have := b0.isLt; have := b1.isLt; have := b2.isLt; have := b3.isLt; omega
  rw [Nat.mod_eq_of_lt hlt]
  omega

theorem wordPremises_of_flat [hF : IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [hFC : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
    {canon inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (hrun : RunPremises s c acc) (f : BitVec 64 → BitVec 8)
    (hal : s.regs._PC.toNat % 4 = 0)
    (hr : ∀ i : Fin 4, ReadableLeaf s (s.regs._PC + BitVec.ofNat 64 i.val))
    (hm : ∀ i : Fin 4, ∀ b, el0ReadByte? s (s.regs._PC + BitVec.ofNat 64 i.val) = some b →
      f (s.regs._PC + BitVec.ofNat 64 i.val) = b)
    (hc : ∃ k, classifyForm (flatWordAt f s.regs._PC) = some k ∧ (inv k).isSome)
    (hd : LdxpOverlap128Word (flatWordAt f s.regs._PC) = false)
    (hi : ImpDefSysWord (flatWordAt f s.regs._PC) = false)
    (hesb : EsbWord (flatWordAt f s.regs._PC) = true →
      s.regs.PSTATE.A = 0#1 ∧ VEsbActive s.regs = false ∧
      _get_EDSCR_Type_INTdis (Register._EDSCR.get s.regs) = 0b00#2)
    (hls : featureAt s.regs .FEAT_LS64 = true → ∀ k ∈ ls64Forms, inv k = none)
    (hcanon : ∀ k w, inv k = some w → canon k = some w)
    {P : BitVec 32 → Prop} (hp : P (flatWordAt f s.regs._PC)) :
    WordPremises canon inv s c acc ∧
    ∀ alt ∈ (translate c (memOf s) (accessOf acc true) s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        P (readWordLE (applyUpdate c.ee s.mem alt.update) pa) := by
  obtain ⟨k, hk, hw⟩ := hc
  have he := altWord_of_fetch hrun hal (fun w hw' => (flatWordAt_eq_fetch f hr hm hw').symm)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, hls, hcanon⟩, ?_⟩
  all_goals
    intro alt ha pa a g p hok
    rw [he alt ha pa a g p hok]
  · intro j hj
    cases hk.symm.trans hj
    exact hw
  · rw [hk]; exact nofun
  · exact hd
  · exact hi
  · exact hesb
  · exact hp

end CertiFFI.Card.Execution.Proof
