/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.LdpReadFactsWitnessFields
public import CertiFFI.Card.Rules.Release.TwoRun.LdpReadFacts
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0LdpScope
public import CertiFFI.Card.Rules.Release.TwoRun.ViewKeepRead

/-!
# `Release.TwoRun.LdpReadFactsWitness`: `LdpReadFacts` at the CT0 witness state (D2049)

At `LtbCt0Witness.stK k` (`x1 = 0x40`), the card's word 0, `LDP x8, x11, [x1, #8]`, reads the
pair at VA `0x48`: `ldpReadFacts_stK` gives `LdpReadFacts (¬ secK) w0 (stK k)` from the witness
rows (`ldpScope_stK_ct0`, `dataBacked`, `readDescDisjoint_stK`, `lse2K`, `readByte_stK`,
`normalLeaf_stK`). `ldpReadFacts_nonvacuous` applies the frames' and `hcall`'s premises jointly
there: the same-state change, a `SEE` write, an `X[8]` write and `ldpReadFacts_hcall`.
`readPAs_keep_nonvacuous`: `readPAs_keep`'s premises at `stK k` (the PAs of VA `0x48`).
-/

open IsaWitness.Release.TwoRun.LdpReadFacts (LdpReadFacts bigEndPre_of_userCtx)
open IsaWitness.Release.TwoRun.LdpReadOk (ldpAcc ldpVA seeI)
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.LdpReadFactsWitness
open CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Release.TwoRun.LdpReadOk CertiFFI.Card.Rules.Release.TwoRun.LdpReadFacts
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness
set_option autoImplicit false

theorem w0_rn : (8#5 : BitVec 5) ≠ w0.Rn := by
  show (8#5 : BitVec 5) ≠ 1#5
  decide

theorem ldpVA_stK (k : Bool) : ldpVA w0 (stK k).regs = 0x48#64 := by
  show IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 1#5 regsK +
    IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset w0 = 0x48#64
  have h1 : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 1#5 regsK = 0x40#64 := by
    unfold IsaWitness.Forms.Impl.Forms.AddSubShift.rd64
    simp only [show (1#5).toNat = 1 from rfl, show (1 : Nat) ≠ 31 from by decide, ite_false]
    rw [Vector.getElem?_eq_getElem (by decide), x1]; rfl
  rw [h1]; decide

theorem ldpReadFacts_stK (k : Bool) : LdpReadFacts (fun p => ¬ secK p) w0 (stK k) := by
  unfold LdpReadFacts
  rw [ldpVA_stK]
  refine ⟨ldpScope_stK_ct0 k _ (.inr (.inr (.inl rfl))), dataBacked k, readDescDisjoint_stK k,
    lse2K, by decide, fun i hi => ?_, fun i hi => ?_⟩
  · have e : (0x48#64 : BitVec 64) + BitVec.ofNat 64 i = BitVec.ofNat 64 (0x48 + i) := by
      apply BitVec.eq_of_toNat_eq; simp <;> omega
    rw [e, readByte_stK k _ (by omega)]; rfl
  · have e : (0x48#64 : BitVec 64) + BitVec.ofNat 64 i = BitVec.ofNat 64 (0x48 + i) := by
      apply BitVec.eq_of_toNat_eq; simp <;> omega
    rw [e]; exact normalLeaf_stK k _ (by omega)

/-- **D2049**: the frames' and `hcall`'s premises hold jointly at `stK k`. -/
theorem ldpReadFacts_nonvacuous [IsaWitness.ModelIface.Step.S3Straddle.Facts]
    [IsaWitness.ModelIface.ModelFacts.ForArch]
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
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.BigEndian.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    (k : Bool) (v : Int) (y : BitVec 64) :
    LdpReadFacts (fun p => ¬ secK p) w0 (stK k) ∧
    LdpReadFacts (fun p => ¬ secK p) w0 { stK k with choiceOcc := (stK k).choiceOcc } ∧
    LdpReadFacts (fun p => ¬ secK p) w0 { stK k with regs := Register.SEE.set v (stK k).regs } ∧
    LdpReadFacts (fun p => ¬ secK p) w0
      { stK k with regs := IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 8#5 y (stK k).regs } ∧
    ∀ (st : State) (D : AccessDescriptor), st.regs = Register.SEE.set seeI (stK k).regs →
      st.mem = (stK k).mem →
      ∃ v t, (Call.mem (IsaWitness.Std.Mem.Call.readP (ldpVA w0 (stK k).regs)
        (IsaWitness.Forms.Impl.LdstKit.pbytes2 64)
        (ldpAcc D (Register.SEE.set seeI (stK k).regs)) true)).run st = .ok v t := by
  have h := ldpReadFacts_stK k
  have hp := bigEndPre_of_userCtx (user k)
  have hw := w0_rn
  revert h hp
  generalize stK k = s0
  intro h hp
  exact ⟨h, ldpReadFacts_regs_mem rfl rfl hp h, ldpReadFacts_seeSet v h,
    ldpReadFacts_writeX64 8#5 y hw hp h, ldpReadFacts_hcall h⟩

/-- **D2049** for `readPAs_keep`: its premises at `stK k` along the `SEE` write. -/
theorem readPAs_keep_nonvacuous (k : Bool) (v : Int) :
    ∀ c, cfgAt { stK k with regs := Register.SEE.set v (stK k).regs } 0x48#64 = some c →
      ∀ pa u, okResult (translate c (memOf { stK k with regs := Register.SEE.set v (stK k).regs })
        CertiFFI.Card.Rules.Release.TwoRun.ViewKeepRead.rdAcc 0x48#64) = some (pa, u) → True :=
  CertiFFI.Card.Rules.Release.TwoRun.ViewKeepRead.readPAs_keep
    (CertiFFI.Card.Rules.Release.TwoRun.ViewKeep.viewKeep_seeSet (stK k) v) (fun _ _ _ _ _ => trivial)

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.LdpReadFactsWitness
