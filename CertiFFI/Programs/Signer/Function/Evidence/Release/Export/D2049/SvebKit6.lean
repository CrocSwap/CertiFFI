/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit6Defs
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessStart
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitnessSys
public import CertiFFI.Card.Rules.Release.Export.SvebCycleTaken
public import CertiFFI.Card.Rules.Release.Export.SvebLeafFlags
public import CertiFFI.Card.Rules.Release.Export.SvebViewKeep
public import CertiFFI.Card.Rules.Release.Export.SvebAbiView
public import CertiFFI.Card.Rules.Release.Export.S3RebuildMem
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed
/-!
# IsaWitness.Release.Export.D2049.SvebKit6: D2049 joint witnesses (Doug D2189), batch 6

The rows over a taken run and a translation configuration, at the sealed state
`IscSealWitness.stS` with the trivial run `e = stS` (`S3RebuildMem.takenInv_refl`): its
configuration (`IscSealWitness.total`), the code page's fetch and leaf facts
(`IscSealWitness.readByte`, `normalLeaf`), its descriptor disjointness, and the closed
`ForArch` / `PropsWalk` instances.
-/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit6
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
set_option autoImplicit false
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitness (stS)

theorem c0_eq : cfgAt stS 0#64 = some c0 := (Option.some_get _).symm

theorem fa_reads : (translate c0 (memOf stS) fa 0#64).reads.isEmpty = false := by
  rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitness.mem]; decide +kernel

theorem fa_ok : (okResult (translate c0 (memOf stS) fa 0#64)).isSome = true := by
  rw [CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitness.mem]; decide +kernel

theorem mem0 : (stS.mem.get? 0).isSome = true :=
  (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitness.backed 0 (.inl (by decide))).1

theorem descStep_refl (c : Cfg) (d : BitVec 64) : DescStep c d d :=
  ⟨fun _ _ _ => rfl, fun h => h, fun _ => rfl, .inr rfl⟩

theorem w_layout : ∃ (va : BitVec 64) (c : Cfg), cfgAt stS va = some c := ⟨0#64, c0, c0_eq⟩

theorem w_readsBacked : ∃ (va : BitVec 64) (c : Cfg), cfgAt stS va = some c ∧
    ∃ (acc : Translate.Access) (a : Nat), a ∈ (translate c (memOf stS) acc va).reads ∧
      ∃ i : Nat, i < 8 := by
  refine ⟨0#64, c0, c0_eq, fa, ?_⟩
  have h := fa_reads
  revert h
  cases (translate c0 (memOf stS) fa 0#64).reads with
  | nil => intro h; cases h
  | cons a _ => intro _; exact ⟨a, List.mem_cons_self, 0, by decide⟩

theorem w_dom_of_taken : ∃ s e : State, TakenInv s e ∧ ∃ a, (s.mem.get? a).isSome = true :=
  ⟨stS, stS, CertiFFI.Card.Rules.Release.Export.S3RebuildMem.takenInv_refl stS, 0, mem0⟩

theorem w_reads_of_taken : ∃ (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts ∧
    ∃ s e : State, TakenInv s e ∧ ∃ (va : BitVec 64) (c : Cfg), cfgAt s va = some c :=
  ⟨CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_ForArch,
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk,
    stS, stS, CertiFFI.Card.Rules.Release.Export.S3RebuildMem.takenInv_refl stS, 0#64, c0, c0_eq⟩

theorem w_fetchPA_of_taken : ∃ (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts ∧
    ∃ s e : State, TakenInv s e ∧ (∀ x : BitVec 64, cfgAt e x = cfgAt s x) ∧
      ∃ x : BitVec 64, (el0FetchPA? s x).isSome = true :=
  ⟨CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_ForArch,
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk,
    stS, stS, CertiFFI.Card.Rules.Release.Export.S3RebuildMem.takenInv_refl stS, fun _ => rfl,
    BitVec.ofNat 64 0x48, (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitness.readByte 0x48 (by decide)).2⟩

theorem w_normalLeaf_of_taken : ∃ (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts ∧
    ∃ s e : State, TakenInv s e ∧ (∀ x : BitVec 64, cfgAt e x = cfgAt s x) ∧
      ∃ x : BitVec 64, IsaWitness.Release.Export.ReadReadyView.NormalLeaf s x :=
  ⟨CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_ForArch,
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk,
    stS, stS, CertiFFI.Card.Rules.Release.Export.S3RebuildMem.takenInv_refl stS, fun _ => rfl,
    BitVec.ofNat 64 0x48, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitness.normalLeaf 0x48 (by decide)⟩

theorem w_readDesc_of_taken : ∃ (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts ∧
    ∃ s e : State, TakenInv s e ∧ (∀ x : BitVec 64, cfgAt e x = cfgAt s x) ∧
      IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s :=
  ⟨CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_ForArch,
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk,
    stS, stS, CertiFFI.Card.Rules.Release.Export.S3RebuildMem.takenInv_refl stS, fun _ => rfl,
    CertiFFI.Programs.Signer.Function.Evidence.Release.Export.IscSealWitness.readDescDisjoint⟩

theorem w_fetch_ok_step : ∃ (_ : IsaWitness.ModelIface.ModelFacts.ForArch),
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts ∧
    ∃ (c : Cfg) (m m' : Nat → BitVec 8) (va : BitVec 64),
      (∀ y : Nat, y ∈ (translate c m ⟨true, false, false, true⟩ va).reads →
        DescStep c (readDesc m c.ee y) (readDesc m' c.ee y)) ∧
      (okResult (translate c m ⟨true, false, false, true⟩ va)).isSome = true :=
  ⟨CertiFFI.Card.Rules.Release.Export.SveV1Closed.modelFacts_ForArch,
    CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk,
    c0, memOf stS, memOf stS, 0#64, fun _ _ => descStep_refl _ _, fa_ok⟩

theorem w_abiView_congr : ∃ s t : State,
    UserView.projRegs t = UserView.projRegs s ∧ t.regs.PSTATE.DIT = s.regs.PSTATE.DIT ∧
    t.regs.PSTATE.SSBS = s.regs.PSTATE.SSBS ∧ (∀ va, el0ReadByte? t va = el0ReadByte? s va) ∧
    (∀ va, el0ReadPA? t va = el0ReadPA? s va) ∧ (∀ va, el0FetchPA? t va = el0FetchPA? s va) :=
  ⟨stS, stS, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit6
