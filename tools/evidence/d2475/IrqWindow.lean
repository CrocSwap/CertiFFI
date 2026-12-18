module
public import TagPatch
public import OSWitness.Linux.VdsoFacts
public import OSWitness.Linux.LaunchWitness
public import OSWitness.Standard.V1CallLinuxA
public import IsaWitness.Release.Export.LtbSealIrqCycle
public import CardQ
/-!
# D2475 positive test: an IRQ window on a card state with a vvar tick seen at the alias

At `stQ` (the card state with the virtual-timer IRQ pending), under the tag-closed OSW
(`irqw/tagclose`): the environment chain `kQ, qPre ⇝ kQ, stQ` is one named environment step, a
vvar time update (`VvarUpdate`: the seq word at `baseVA` goes `0xffffffff → 0`, changing the raw
bytes AND their top-byte aliases); the view is kept on splice's tag-interior `SignerFootprint` and
NOT kept on the old raw footprint (the alias `baseVA + 2^56` is in the old `F` and changed); then
the IRQ entry from `stQ` (`irqCycle`) and its Linux event (an asynchronous entry, silent, the
thread switched out: `.block`). This is `OwnStepW`'s third arm with `P` = the view kept on `F`.
-/
@[expose] public noncomputable section
open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Standard OSWitness.Deploy
open Sail CertiFFI.Programs.Signer.Runtime IsaWitness.Release.Export.LtbSealIrqWitness
namespace TagTest
set_option autoImplicit false

/-- Some Linux kernel state (the launch witness's). -/
def k0 : LinuxK := (Classical.choose_spec B5Witness.linuxLaunch_init_admits).choose

open Classical in
/-- The kernel state: the launch state with the vvar pages at `baseVA` (read-only, vvar-backed) as
its only regions and no rseq registration. -/
def kQ : LinuxK :=
  { k0 with
    regions := fun va => if InBuffers [⟨baseVA, vvarLen⟩] va then
      some ⟨⟨true, false, false⟩, .vvar⟩ else none
    rseqReg := fun _ => none }

theorem vvarByte_kQ (va : VA) : VvarByte kQ va ↔ InBuffers [⟨baseVA, vvarLen⟩] va := by
  unfold VvarByte
  by_cases h : InBuffers [⟨baseVA, vvarLen⟩] va <;> simp [kQ, h]

theorem memT : MemConfinedT ((provided baseVA).kernelRegions kQ) u.mem uNext.mem := by
  rw [provided_kernelRegions]
  intro x hx
  apply Classical.byContradiction
  intro hne
  obtain ⟨i, hi, he⟩ := confined x hne
  exact hx ⟨baseVA + BitVec.ofNat 64 i, (inBuffers_vvarBytes kQ _).2 ((vvarByte_kQ _).2
    ⟨_, List.mem_singleton_self _, i, by show i < vvarLen; unfold vvarLen vvarPages pageBytes; omega,
      rfl⟩), he⟩

set_option maxRecDepth 200000 in
/-- **The vvar tick is a named environment effect** (tag-closed `VvarUpdate`). -/
theorem vvarUpdate_Q : VvarUpdate recQ.os kQ u uNext :=
  ⟨userRegsEq, mapEq, memT, baseVA, vvarByte_kQ, (tested kQ).1⟩

/-- **The environment chain** `kQ, qPre ⇝ kQ, stQ`: one vvar time update. -/
theorem envChain_Q (F₀ : ArmFull.Feature → Bool) (E : RealRun → Prop) :
    EnvChain recQ.os (signerD recQ [] (fun _ => []) F₀ E) (0 : Nat) kQ qPre kQ stQ :=
  .env (q := qPre) (q' := stQ) ⟨rfl, rfl⟩ (Or.inl ⟨rfl, vvarUpdate_Q⟩) regs.symm rfl
    (.done ⟨rfl, rfl⟩)

/-- **The IRQ event** from `stQ`'s entry: asynchronous, silent, the thread switched out. -/
theorem irqEvent_Q (t : IsaWitness.Std.State) (hpc : t.regs._PC.extractLsb' 7 2 = 1#2) :
    recQ.os.Event stQ t kQ (0 : Nat) (.block (recQ.os.threads.save kQ (0 : Nat) (userSide t).regs)) := by
  refine Or.inr ?_
  have hk : (entryOf stQ t).kind = .irq := entryOf_kind_irq hpc
  rw [if_neg (by rw [hk]; decide)]
  refine ⟨.silent, ?_, userSide t, kQ, ?_, Or.inr (Or.inl rfl)⟩
  · show classifyWith _ (entryOf stQ t) kQ 0 .silent
    unfold classifyWith
    rw [if_neg (by rw [hk]; decide)]
  · refine ⟨by show RseqUpdate none (userSide t) (userSide t); rfl, ⟨kQ.stored, kQ.lazyFree, silentK_of_writable _ trivial trivial⟩,
      fun _ _ => .inl rfl, fun a ha => ?_, fun _ h => h⟩
    cases ha

/-- **D2475 positive test (+ negative control).** In `stQ`'s IRQ window: a vvar tick (a named
environment step that changes the seq word at the raw VA and at its top-byte alias), the view kept
on the tag-interior `SignerFootprint` and not on the old footprint, then the IRQ entry and its
Linux event. At `stQ` the card's entry facts hold (`CardEntryS`, `ResidentX`: the endpoint `p` of
`PredT`), so the window is one the card premise admits. -/
theorem irqWindow (real : Type) [SailReal real] (F₀ : ArmFull.Feature → Bool)
    (E : RealRun → Prop) :
    ∃ t, EnvChain recQ.os (signerD recQ [] (fun _ => []) F₀ E) (0 : Nat) kQ qPre kQ stQ ∧
      uNext.mem aliasVA ≠ u.mem aliasVA ∧
      ViewKept recQ.os (SignerFootprint recQ) kQ u kQ uNext ∧
      ¬ ViewKept recQ.os (OldFootprint recQ) kQ u kQ uNext ∧
      CertiFFI.Generic.Card.LessThanBit.CardEntryS 0x80#64 0#64 0#64 stQ ∧
      CertiFFI.Generic.Card.LessThanBit.ResidentX 0x80#64 0#64 0#64 stQ ∧
      EntryStep real stQ t ∧
      recQ.os.Event stQ t kQ (0 : Nat) (.block (recQ.os.threads.save kQ (0 : Nat) (userSide t).regs)) := by
  obtain ⟨t, hrun, hel, hpc, -⟩ := IsaWitness.Release.Export.LtbSealIrqCycle.irqCycle
  refine ⟨t, envChain_Q F₀ E, aliasChanged, (tested kQ).2.2.1, (tested kQ).2.2.2,
    cardEntryS_stQ, residentX_stQ,
    ⟨?_, el, by rw [hel]; decide⟩, irqEvent_Q t hpc⟩
  unfold SailCycleV42
  rw [show resetSeeV42 stQ = stQ from seeReset_stQ]
  exact hrun real

end TagTest
