/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.LdpHcallReady
public import CertiFFI.Card.Rules.Release.Export.S3RebuildMem

/-!
# `Release.TwoRun.DataBackedFrame`: `DataMemoryBacked` kept by each write kind (D2122 E1)

For a card invariant carrying `DataMemoryBacked` (the `LDP` words' `ldp_hcall_of_ready`):
* `littleEndian_of_eqs`: every access type's endianness answer moves between EL0 AArch64 states
  agreeing on `FeatureImpl`, `HCR_EL2`, `SCR_EL3`, `SCTLR_EL1` and `SCTLR_EL2` (as
  `S3RebuildMem.littleEndian_of_agree`, from the five equalities directly);
* `dataMemoryBacked_of_cfg_mem`: `cfgAt`, memory and endianness kept;
* `dataMemoryBacked_sameRegs` (draw occurrences), `dataMemoryBacked_writeX64` (an `X[d]` write),
  `dataMemoryBacked_leafUpdate` (a leaf access-flag update, by `S3RebuildMem.dataBacked_of_taken`);
  the `SEE` write is `LdpHcallReady.dataMemoryBacked_seeSet`.
Not a CT0 claim.
-/

@[expose] public noncomputable section
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle
open IsaWitness.Std.LdstKit.BigEnd
namespace CertiFFI.Card.Rules.Release.TwoRun.DataBackedFrame
open IsaWitness.Release.TwoRun
open CertiFFI.Card.Rules.Std.Cycle
set_option autoImplicit false

/-- Endianness moves along the five registers `BigEndian` reads at EL0 AArch64. -/
theorem littleEndian_of_eqs [hSS : IsaWitness.ModelIface.Step.S3Straddle.Facts] {a b : State}
    (hpa : bigEndPre a.regs) (hpb : bigEndPre b.regs)
    (eFI : a.regs.FeatureImpl = b.regs.FeatureImpl)
    (eH : Register.HCR_EL2.get a.regs = Register.HCR_EL2.get b.regs)
    (eS : Register.SCR_EL3.get a.regs = Register.SCR_EL3.get b.regs)
    (e1 : Register.SCTLR_EL1.get a.regs = Register.SCTLR_EL1.get b.regs)
    (e2 : Register.SCTLR_EL2.get a.regs = Register.SCTLR_EL2.get b.regs)
    (hle : ∀ k : AccessType, runVal (BigEndian k) a = some false) :
    ∀ k : AccessType, runVal (BigEndian k) b = some false := by
  have nonNV2 : ∀ k : AccessType, (k == .AccessType_NV2) = false →
      runVal (BigEndian k) b = runVal (BigEndian k) a := fun k hk =>
    hSS.bigEndian_eq_of_regs k hk hpb.1 hpb.2.1 hpb.2.2.1 hpb.2.2.2 hpa.1 hpa.2.1 eFI eH eS e1 e2
  intro k
  by_cases hk : k = .AccessType_NV2
  · subst hk
    have e0 : bigEnd0 b.regs = bigEnd0 a.regs := by
      have := nonNV2 .AccessType_GPR rfl
      have rb : runVal (BigEndian .AccessType_GPR) b = some (bigEnd0 b.regs) := by
        unfold runVal
        rw [_root_.IsaWitness.Std.LdstKit.BigEnd.bigEndian_run' .AccessType_GPR rfl b hpb]
      have ra : runVal (BigEndian .AccessType_GPR) a = some (bigEnd0 a.regs) := by
        unfold runVal
        rw [_root_.IsaWitness.Std.LdstKit.BigEnd.bigEndian_run' .AccessType_GPR rfl a hpa]
      exact Option.some.inj (rb.symm.trans (this.trans ra))
    have eNV : featureAt b.regs .FEAT_NV2 = featureAt a.regs .FEAT_NV2 := by
      simp only [featureAt, eFI]
    rw [CertiFFI.Card.Rules.Release.Export.S3RebuildMem.runVal_bigEndian_nv2 b hpb, eNV, ← e2, e0,
      ← CertiFFI.Card.Rules.Release.Export.S3RebuildMem.runVal_bigEndian_nv2 a hpa]
    exact hle _
  · exact (nonNV2 k (by cases k <;> first | rfl | exact absurd rfl hk)).trans (hle k)

/-- `cfgAt`, memory and endianness kept. -/
theorem dataMemoryBacked_of_cfg_mem {s t : State} (hc : ∀ va, cfgAt t va = cfgAt s va)
    (hm : t.mem = s.mem) (hle : ∀ k : AccessType, runVal (BigEndian k) t = some false)
    (h : DataMemoryBacked s) : DataMemoryBacked t := by
  have hmo : memOf t = memOf s := by unfold memOf; rw [hm]
  have hbr : ∀ p, BackedRam s p → BackedRam t p := fun p hp => by
    unfold BackedRam at hp ⊢; rw [hm]; exact hp
  refine ⟨fun va => by rw [hc]; exact h.cfg va, fun va c hcv a hf d hd i hi => ?_,
    fun va c hcv a hf alt halt pa at' nG gp ho => ?_,
    fun va c hcv a hf hw alt halt pa at' nG gp ho va' c' hc' a' d hd => ?_, hle⟩
  · rw [hc] at hcv; rw [hmo] at hd
    exact hbr _ (h.walkBacked va c hcv a hf d hd i hi)
  · rw [hc] at hcv; rw [hmo] at halt
    obtain ⟨h1, h2⟩ := h.pageBacked va c hcv a hf alt halt pa at' nG gp ho
    exact ⟨h1, fun i hi => hbr _ (h2 i hi)⟩
  · rw [hc] at hcv hc'; rw [hmo] at halt hd
    exact h.tablesProtected va c hcv a hf hw alt halt pa at' nG gp ho va' c' hc' a' d hd

variable [IsaWitness.ModelIface.Step.S3Straddle.Facts]

/-- Unchanged registers and memory (draw occurrences). -/
theorem dataMemoryBacked_sameRegs {s t : State} (hr : t.regs = s.regs) (hm : t.mem = s.mem)
    (hp : bigEndPre s.regs) (h : DataMemoryBacked s) : DataMemoryBacked t :=
  dataMemoryBacked_of_cfg_mem (cfgAt_sameRegs hr) hm
    (littleEndian_of_eqs hp (by rw [hr]; exact hp) (by rw [hr]) (by rw [hr]) (by rw [hr])
      (by rw [hr]) (by rw [hr]) h.littleEndian) h

/-- An `X[d]` write. -/
theorem dataMemoryBacked_writeX64 (s : State) (d : BitVec 5) (x : BitVec 64)
    (hp : bigEndPre s.regs) (h : DataMemoryBacked s) :
    DataMemoryBacked
      { s with regs := IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d x s.regs } := by
  have e : ∀ {τ : Type} (f : Regs → τ), (∀ r : Regs, ∀ g, f { r with gpr := g } = f r) →
      f (IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d x s.regs) = f s.regs := by
    intro τ f hf
    unfold IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64
    split
    · rfl
    · exact hf _ _
  refine dataMemoryBacked_of_cfg_mem (cfgAt_writeX64' s d x) rfl
    (littleEndian_of_eqs (b := { s with regs :=
      IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 d x s.regs }) hp
      (e bigEndPre (fun _ _ => rfl) ▸ hp) (e _ (fun _ _ => rfl)).symm (e _ (fun _ _ => rfl)).symm
      (e _ (fun _ _ => rfl)).symm (e _ (fun _ _ => rfl)).symm (e _ (fun _ _ => rfl)).symm
      h.littleEndian) h

/-- A leaf access-flag update (registers unchanged). -/
theorem dataMemoryBacked_leafUpdate [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    {s : State} {va : BitVec 64} {c : Cfg} {acc : Access} {alt : Alt}
    (hc : cfgAt s va = some c) (halt : alt ∈ (translate c (memOf s) acc va).alts)
    (hp : bigEndPre s.regs) (h : DataMemoryBacked s) :
    DataMemoryBacked (LeafUpdateView.upd s c alt) :=
  CertiFFI.Card.Rules.Release.Export.S3RebuildMem.dataBacked_of_taken h
    (LeafUpdateView.cfgAt_leafUpdate s c alt) (LeafUpdateView.takenInv_leafUpdate hc halt)
    (littleEndian_of_eqs (b := LeafUpdateView.upd s c alt) hp hp rfl rfl rfl rfl rfl
      h.littleEndian)

end CertiFFI.Card.Rules.Release.TwoRun.DataBackedFrame
