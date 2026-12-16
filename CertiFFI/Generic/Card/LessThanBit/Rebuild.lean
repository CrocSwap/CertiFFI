module
public import CertiFFI.Generic.Card.LessThanBit.Defs
public import IsaWitness.Release.Export.S3RebuildMem
public import IsaWitness.Release.Export.S3RebuildStart
public import IsaWitness.Release.Export.SvebBtypeEnd

/-!
# CertiFFI.Generic.Card.LessThanBit.Rebuild

Card v2: `hRebuild` from `S3RebuildMem.s3RebuildFull`. `Ready k` at `seeReset s` is an
`S3Rebuild.Start` at `s` (`start_of_ready`); one user cycle and the next word facts give a
`Start` at the next state, hence `Ready (k+1)` with the next `Site` (`rebuild_of_next`). What is
left per index: `hav` (the per-word rebuild obligation, over `rebuildAvoid ++ btLocs`), `hti`
(the executing word in `__ThisInstr`), non-ERET words, the next-word facts and the next site (given
the rebuilt `Start` and `BTYPE = 0` from `SvebBtypeEnd.next_btype`).
`ready0_of_entry` gives `h0` from `S3RebuildStart.start_of_entry` (entry premises, the first
word's facts, site 0).
-/

@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.S3Rebuild
open IsaWitness.Release.Export.CycleKeepsUserSplitPL IsaWitness.Release.Export.CycleKeepsUserSplitPT
open IsaWitness.Release.Export.CodeFetchView IsaWitness.Release
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3RebuildStart
open IsaWitness.Std.Release

namespace CertiFFI.Generic.Card.LessThanBit
set_option linter.unusedSectionVars false
set_option autoImplicit false

/-- The canonical inventory is the full L6 inventory for every instance on the export data
(`Instance.inventory` projects `fullData`; the validity proofs are irrelevant). -/
theorem canon_eq_full {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
    [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V] :
    IsaWitness.Forms.Export.Inventory.canon I hI =
      IsaWitness.Release.Export.L6Retry.fullInventory := by
  funext f
  simp only [IsaWitness.Forms.Export.Inventory.canon,
    IsaWitness.Release.Export.L6Retry.fullInventory, IsaWitness.Release.Export.L6Retry.fullInstance,
    IsaWitness.Forms.Api.Instance.inventory, IsaWitness.Forms.Export.Inventory.fullInstance]
  split <;> rfl

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
variable
  [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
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
  {real : Type} [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)

/-- `Ready k` at `seeReset s` is a rebuild `Start` at `s` fetching `words k`. -/
theorem start_of_ready (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (k : Nat) (s : State)
    (h : Ready I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 k (seeReset s)) :
    ∃ (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State),
      Start real inv s c acc (words k) sF := by
  obtain ⟨c, acc, H, hcs, hWR, hRS, -, -, -, hRT, hK, hP, ⟨sF, hf⟩, -, -, -⟩ := h
  rw [canon_eq_full I hI] at H
  exact ⟨c, acc, sF, ⟨H, hcs, hWR, hRS, hRT, hf, hK, hP⟩⟩

/-- A rebuild `Start` at `t` fetching `words k`, with the next-word facts and the site, is
`Ready k` at `seeReset t`. -/
theorem ready_of_start (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (k : Nat) (t : State)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State} {e0 e1 e2 e3 : BitVec 8}
    (B : Start real inv t c acc (codeWord e0 e1 e2 e3) sF) (hw : codeWord e0 e1 e2 e3 = words k)
    (N : NextWordFacts inv (seeReset t) e0 e1 e2 e3)
    (hsite : Site a0 a1 a2 a3 b0 b1 b2 b3 k (seeReset t))
    (hbn : Register.BTypeNext.get (seeReset t).regs = 0#2) :
    Ready I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 k (seeReset t) := by
  have H := B.H
  rw [← canon_eq_full I hI] at H
  refine ⟨c, acc, H, B.hcs, B.hWR, B.hRS, ?_, B.H.ready.el0, hsite, B.hRT, B.hK, B.hP,
    ⟨sF, hw ▸ B.hfetch⟩, hw ▸ fetchWord_of_code N.hcode, N.hal, hbn⟩
  intro w' sF' h
  rw [B.hfetch] at h
  cases h
  exact hw

/-- **`hRebuild` from `s3RebuildFull`.** Per index: the rebuild obligation of the word (over
`rebuildAvoid ++ btLocs`), the word in `__ThisInstr` after the prefix, a non-ERET word, the next
word's facts, and the next site from the rebuilt `Start` with `BTYPE = 0` (the BTYPE carry). -/
theorem rebuild_of_next (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs)
    (hav : ∀ k : Nat, k + 1 < 35 →
      FormAvoidsOkPL @scallPT userPcall inv (rebuildAvoid ++ btLocs) (words k))
    (hti : ∀ (k : Nat) (s : State), k + 1 < 35 →
      Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k s →
      ∀ sF sX drawn, ReachExec (seeReset s) sF sX drawn (words k) →
        Register.__ThisInstr.get sX.regs = words k)
    (hw : ∀ k : Nat, k + 1 < 35 → (words k).extractLsb' 12 20 ≠ eretTop)
    (hN : ∀ (k : Nat) (s t : State), k + 1 < 35 →
      Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k s → UserCycle real inv s t →
      ∃ e0 e1 e2 e3 : BitVec 8, codeWord e0 e1 e2 e3 = words (k + 1) ∧
        NextWordFacts inv (seeReset t) e0 e1 e2 e3)
    (hS : ∀ (k : Nat) (s t : State) (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State),
      k + 1 < 35 → Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k s →
      UserCycle real inv s t → Start real inv t c acc (words (k + 1)) sF →
      (seeReset t).regs.PSTATE.BTYPE = 0#2 → Site a0 a1 a2 a3 b0 b1 b2 b3 (k + 1) (seeReset t)) :
    ∀ (k : Nat) (s t : State), k + 1 < 35 →
      Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k s → UserCycle real inv s t →
      Ready I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 (k + 1) (seeReset t) := by
  intro k s t hk hI' hc
  obtain ⟨c, acc, sF, B⟩ := start_of_ready I hI inv a0 a1 a2 a3 b0 b1 b2 b3 k s hI'.2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hbn0⟩ := hI'.2
  have hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2 :=
    (next_btype B (hav k hk) (hti k s hk hI') (hw k hk) hc).trans hbn0
  obtain ⟨e0, e1, e2, e3, hw', N⟩ := hN k s t hk hI' hc
  obtain ⟨c', acc', sF', B'⟩ := IsaWitness.Release.Export.S3RebuildMem.s3RebuildFull B
    (formAvoidsOkPL_append_left (hav k hk)) hc N
  exact ready_of_start I hI inv a0 a1 a2 a3 b0 b1 b2 b3 (k + 1) t B' hw' N
    (hS k s t c' acc' sF' hk hI' hc (hw' ▸ B') hbt) (next_btypeNext hc)

/-- **`h0` from `start_of_entry`.** The entry bundle `Ready 0` from the entry premises (chip, OS,
entry run, configuration scope, emulator off, user state, `BTypeNext = 0`: the entry is just after
an instruction end), the first word's facts, the LS64 exclusion, the inventory inclusion, and
site 0. -/
theorem ready0_of_entry (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (s : State) {e0 e1 e2 e3 : BitVec 8}
    (chip : ChipPremises (seeReset s)) (os : OsMaintainedPremises (seeReset s))
    (run : EntryRun (seeReset s)) (hcs : CfgScope (seeReset s))
    (hemu : ModelEmulatorOff (seeReset s))
    (hP : IsaWitness.Release.Export.CycleKeepsUserOk.userP (seeReset s))
    (hw : codeWord e0 e1 e2 e3 = words 0) (N : NextWordFacts inv (seeReset s) e0 e1 e2 e3)
    (hls : featureAt (seeReset s).regs .FEAT_LS64 = true → ∀ f ∈ ls64Forms, inv f = none)
    (hcanon : ∀ (f : Form) (w : FormWitness f), inv f = some w →
      IsaWitness.Release.Export.L6Retry.fullInventory f = some w)
    (hsite : Site a0 a1 a2 a3 b0 b1 b2 b3 0 (seeReset s))
    (hbn : Register.BTypeNext.get (seeReset s).regs = 0#2) :
    Ready I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 0 (seeReset s) := by
  obtain ⟨c, acc, sF, B⟩ := start_of_entry (real := real) chip os run hcs hemu hP N hls hcanon
  exact ready_of_start I hI inv a0 a1 a2 a3 b0 b1 b2 b3 0 s B hw N hsite hbn

end CertiFFI.Generic.Card.LessThanBit
