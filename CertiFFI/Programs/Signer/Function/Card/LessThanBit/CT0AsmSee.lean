/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0AsmWords
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0O3CO13b
public import CertiFFI.Card.Rules.Release.Export.TwoRunLdpScope

/-! # `LessThanBit.CT0AsmSee`: `ct0V_of_words`'s `hsee` at the card's labels

From `ltbM k` at both runs to the decode label `ltbD k` at their `seeReset`s: `o3c` gives the
start label `ltbS0 k` (with `FetchReady`); the card invariant (`CardInv`, through `Ready`'s
`S3HypFullG` and `XView`) gives `ReadyCfg` (with `NonSecureCycle`), `ReadDescDisjoint`, the RET
word's `FEAT_BRBE = false` and the `LDP` words' read facts. -/

@[expose] public section
open Sail ArmFull IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open IsaWitness.Std.UserView IsaWitness.Std.TwoRun IsaWitness.Release.TwoRun IsaWitness.Forms
open CertiFFI.Programs.Signer.Function.Card.LessThanBit CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WAluX
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0WLdpT
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0AsmWords
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0AsmSee
set_option autoImplicit false

set_option linter.unusedSectionVars false
variable
    {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
    [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
    [IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI)]
    [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
    [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real]

/-! ## Facts at `seeReset u` from the card invariant -/

/-- `ltbM k`'s card invariant and `LdpEnv`. -/
theorem ltbM_inv {base pa pb : BitVec 64} {sec : Nat → Prop} {r0 : Regs} {k : Nat} {u : State}
    (hM : (ltbM I hI (real := real) base pa pb sec r0 k).sinv u) :
    CardInv I hI (real := real) base pa pb k u ∧ LdpEnv u := by
  unfold ltbM at hM
  dsimp only at hM
  split at hM
  · subst_vars; exact ⟨hM.2.1, hM.2.2.2.1⟩
  · exact ⟨hM.2.1, hM.2.2.2.2.2.2.2.2.2.2⟩

/-- The configuration facts the decode label adds, at `seeReset u`. -/
theorem inv_cfg {base pa pb : BitVec 64} {k : Nat} {u : State}
    (hC : CardInv I hI (real := real) base pa pb k u) :
    ReadyCfg (seeReset u) ∧ IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset u) ∧
      featureAt (seeReset u).regs .FEAT_BRBE = false := by
  obtain ⟨a0, a1, a2, a3, b0, b1, b2, b3, g0, -, -, -, -, hI', hX⟩ := hC
  obtain ⟨c0, acc, H, -⟩ := hI'.2
  exact ⟨⟨H.ready.implementationParameters, H.ready.census, H.nonSecure⟩, hX.2.1,
    H.intCfg.1.2.2.2.2.2.2.1⟩

/-- An `LDP` word's read facts at `seeReset u`, its address `y + off` a limb array's
(`y ∈ {pa, pb}`, `off ∈ {8, 24}`). -/
theorem inv_ldp {base pa pb : BitVec 64} {sec : Nat → Prop} {k : Nat} {u : State}
    (hC : CardInv I hI (real := real) base pa pb k u)
    (hFR : FetchReady (fun p => ¬ sec p) (seeReset u))
    (hT16 : (seeReset u).regs.«__ThisInstrEnc» ≠ .__T16)
    (x : Impl.Forms.LoadStore.LdpOffset.Fields) (y : BitVec 64) (off : Nat)
    (hy : y = pa ∨ y = pb) (hoff : off = 8 ∨ off = 24) (hal : y.toNat % 8 = 0)
    (hva : CertiFFI.Card.Rules.Release.TwoRun.LdpReadOk.ldpVA x (seeReset u).regs = y + BitVec.ofNat 64 off) :
    LdpX sec x (seeReset u) := by
  obtain ⟨a0, a1, a2, a3, b0, b1, b2, b3, g0, -, -, -, -, hI', hX⟩ := hC
  obtain ⟨c0, acc, H, -⟩ := hI'.2
  obtain ⟨-, hRD, hA, hB, hpa40, hpb40, -⟩ := hX
  have hb : y.toNat + 40 ≤ 2 ^ 55 := by rcases hy with rfl | rfl <;> assumption
  have e : (y + BitVec.ofNat 64 off).toNat = y.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    rcases hoff with rfl | rfl <;> omega
  have hr : ∀ i, i < 16 →
      (Translate.el0ReadByte? (seeReset u) (y + BitVec.ofNat 64 off + BitVec.ofNat 64 i)).isSome ∧
      IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset u)
        (y + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
    intro i hi
    have eq : y + BitVec.ofNat 64 off + BitVec.ofNat 64 i =
        y + 8 + BitVec.ofNat 64 (off - 8 + i) := by
      rw [BitVec.add_assoc, BitVec.add_assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      have h8 : (8 : BitVec 64).toNat = 8 := rfl
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h8]
      rcases hoff with rfl | rfl <;> omega
    rw [eq]
    rcases hy with rfl | rfl
    · obtain ⟨e1, hn⟩ := hA (off - 8 + i) (by rcases hoff with rfl | rfl <;> omega)
      exact ⟨by rw [e1]; rfl, hn⟩
    · obtain ⟨e1, hn⟩ := hB (off - 8 + i) (by rcases hoff with rfl | rfl <;> omega)
      exact ⟨by rw [e1]; rfl, hn⟩
  unfold LdpX CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CT0LdpCard.LdpReadFacts
    CertiFFI.Card.Rules.Release.TwoRun.LdpReadFacts.LdpReadFacts
  refine ⟨?_, H.hdataBacked, hRD, H.memCfg.lse2, ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [hva]
    exact CertiFFI.Card.Rules.Release.Export.TwoRunLdpScope.ldpScope_of_ready hFR H hT16 _
      (by rw [e]; rcases hoff with rfl | rfl <;> omega)
      (by rw [e]; rcases hoff with rfl | rfl <;> omega)
  · rw [hva, e]; rcases hoff with rfl | rfl <;> omega
  · rw [hva]; exact (hr i hi).1
  · rw [hva]; exact (hr i hi).2

theorem va_0 {pb : BitVec 64} (r : Regs) (h : r.gpr[1] = pb) : CertiFFI.Card.Rules.Release.TwoRun.LdpReadOk.ldpVA x0w r = pb + BitVec.ofNat 64 8 := by
  simp [CertiFFI.Card.Rules.Release.TwoRun.LdpReadOk.ldpVA, x0w, IsaWitness.Forms.Impl.Forms.AddSubShift.rd64,
    IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset, h]
  decide

theorem va_1 {pa : BitVec 64} (r : Regs) (h : r.gpr[0] = pa) :
    CertiFFI.Card.Rules.Release.TwoRun.LdpReadOk.ldpVA x1w r = pa + BitVec.ofNat 64 8 := by
  simp [CertiFFI.Card.Rules.Release.TwoRun.LdpReadOk.ldpVA, x1w, IsaWitness.Forms.Impl.Forms.AddSubShift.rd64,
    IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset, h]
  decide

theorem va_12 {pa : BitVec 64} (r : Regs) (h : r.gpr[0] = pa) :
    CertiFFI.Card.Rules.Release.TwoRun.LdpReadOk.ldpVA x12w r = pa + BitVec.ofNat 64 24 := by
  simp [CertiFFI.Card.Rules.Release.TwoRun.LdpReadOk.ldpVA, x12w, IsaWitness.Forms.Impl.Forms.AddSubShift.rd64,
    IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset, h]
  decide

theorem va_15 {pb : BitVec 64} (r : Regs) (h : r.gpr[1] = pb) :
    CertiFFI.Card.Rules.Release.TwoRun.LdpReadOk.ldpVA x15w r = pb + BitVec.ofNat 64 24 := by
  simp [CertiFFI.Card.Rules.Release.TwoRun.LdpReadOk.ldpVA, x15w, IsaWitness.Forms.Impl.Forms.AddSubShift.rd64,
    IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset, h]
  decide

/-- `kindI k` from `ltbIX k` and the kind's extra facts. -/
theorem kindI_intro {base pa pb : BitVec 64} {sec : Nat → Prop} {r0 : Regs} {k : Nat} {u : State}
    (hX : ltbIX base pa pb sec r0 k u)
    (h0 : k = 0 → LdpX sec x0w u) (h1 : k = 1 → LdpX sec x1w u)
    (h12 : k = 12 → LdpX sec x12w u) (h15 : k = 15 → LdpX sec x15w u)
    (h34 : k = 34 → featureAt u.regs .FEAT_BRBE = false) :
    kindI base pa pb sec r0 k u := by
  by_cases e0 : k = 0
  · subst e0; exact ⟨hX, h0 rfl⟩
  by_cases e1 : k = 1
  · subst e1; exact ⟨hX, h1 rfl⟩
  by_cases e12 : k = 12
  · subst e12; exact ⟨hX, h12 rfl⟩
  by_cases e15 : k = 15
  · subst e15; exact ⟨hX, h15 rfl⟩
  by_cases e34 : k = 34
  · subst e34; exact ⟨hX, h34 rfl⟩
  rw [kindI, if_neg e0, if_neg e1, if_neg e12, if_neg e15, if_neg e34]
  exact hX

/-- The decode label at `seeReset u` from `ltbM k` at `u` and the start label at `seeReset u`. -/
theorem ltbD_of {base pa pb : BitVec 64} {sec : Nat → Prop} {r0 : Regs} {k : Nat} {u : State}
    (hpa : pa.toNat % 8 = 0) (hpb : pb.toNat % 8 = 0)
    (hM : (ltbM I hI (real := real) base pa pb sec r0 k).sinv u)
    (h0 : (ltbS0 base pa pb sec r0 k).sinv (seeReset u)) :
    (ltbD base pa pb sec r0 k).sinv (seeReset u) := by
  obtain ⟨hC, hEnv⟩ := ltbM_inv I hI hM
  obtain ⟨hRC, hRD, hBR⟩ := inv_cfg I hI hC
  have hX : ltbIX base pa pb sec r0 k (seeReset u) := ⟨h0.1.1, hRC⟩
  have hL := fun x y off hy hoff hal hva =>
    inv_ldp I hI (sec := sec) hC h0.2 hEnv.2.2 x y off hy hoff hal hva
  have x01 := h0.1.1.2
  refine ⟨⟨kindI_intro hX ?_ ?_ ?_ ?_ (fun _ => hBR), h0.1.2⟩, hRD, hEnv.2.2⟩
  · intro e; subst e
    exact hL x0w pb 8 (.inr rfl) (.inl rfl) hpb (va_0 _ (x01 (by decide)).2)
  · intro e; subst e
    exact hL x1w pa 8 (.inl rfl) (.inl rfl) hpa (va_1 _ (x01 (by decide)).1)
  · intro e; subst e
    exact hL x12w pa 24 (.inl rfl) (.inr rfl) hpa (va_12 _ (x01 (by decide)).1)
  · intro e; subst e
    exact hL x15w pb 24 (.inr rfl) (.inr rfl) hpb (va_15 _ (x01 (by decide)).2)

/-- **`hsee`** at the card's labels (`L := ltbM`, `D := ltbD`), given the limb arrays'
8-alignment (`CardEntryC`'s). -/
theorem ltbD_see (base pa pb : BitVec 64) (sec : Nat → Prop) (r0 : Regs)
    (hpa : pa.toNat % 8 = 0) (hpb : pb.toNat % 8 = 0) :
    ∀ k, k < 35 → ∀ s s', SLow (ltbM I hI (real := real) base pa pb sec r0 k) s s' →
      SLow (ltbD base pa pb sec r0 k) (seeReset s) (seeReset s') ∧
        FetchReady (ltbD base pa pb sec r0 k).lab.pubMem (seeReset s) ∧
        FetchReady (ltbD base pa pb sec r0 k).lab.pubMem (seeReset s') := by
  intro k hk s s' hs
  have h := o3c I hI (real := real) base pa pb sec r0 k hk s s' hs
  exact ⟨⟨h.1, ltbD_of I hI hpa hpb hs.2.1 h.2.1, ltbD_of I hI hpa hpb hs.2.2 h.2.2⟩,
    h.2.1.2, h.2.2.2⟩

end CertiFFI.Programs.Signer.Function.Card.LessThanBit.CT0AsmSee
