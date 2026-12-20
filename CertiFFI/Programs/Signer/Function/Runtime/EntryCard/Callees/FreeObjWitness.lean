/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.FreeObjState
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.FreeObj.ViewMono
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.FreeObjText
public import CertiFFI.Card.Entry.Transfer

/-! D2712. The direct free's entry predicate is inhabited by the witness's initial machine state
with the PC moved to `lean_free_object` (the load base plus the generated entry offset) and `X0` pointing at a block of the thread's own page.
Memory, translation and every other register are those of the initial state. The block is a
free-list block with a zero header word, not an object the program allocated: `XF` asks for the
header tag, the page owner and the `used` count, not for liveness. The return address is the
initial `X30`. -/
public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
open Seal Seal.ProgramWitness Seal.ArchWitness Seal.Evidence Seal.Evidence.Join
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.ModelIface.Model S3Rebuild S3RebuildCfg ArmFull ArmFull.Functions
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
attribute [local instance] SveV1Closed.step_StepFacts SveV1Closed.modelFacts_ForArch

/-- The image's bytes as a partial view. -/
noncomputable def freeView (q : VA) : Option (BitVec 8) :=
  if (pageClass (page q)).isSome then some (virtualByte q) else none

/-- The entry values: the block's header word is zero, its page `0x20020000` is owned by the
thread, has eight blocks in use and local free head `0x20030070`. -/
noncomputable def freeEnt : FreeObj.Ent :=
  { b := 0x400000#64, g0 := freeGpr, sp := state.regs.SP_EL0, hi := 0#32, l1 := 0x30000000#64,
    l2 := 0x30020000#64, pg := 0x20020000#64, own := 0x50000800#64, tls := 0x50000800#64,
    head := 0x20030070#64, used := 8#32, V := freeView }

instance freeFootDec (e : FreeObj.Ent) (x : BitVec 64) : Decidable (e.foot x) := by
  unfold FreeObj.Ent.foot KitMem.InFootX; infer_instance

instance freeRegionDec (e : FreeObj.Ent) (x : BitVec 64) : Decidable (freeRegion e x) := by
  unfold freeRegion; infer_instance

local notation "E₀" => (FreeObj.Ent.over freeEnt freeView)

private theorem hi0 : ∀ j : Fin 4, FreeObj.Ent.viewAt E₀ 0
    (FreeObj.Ent.a E₀ + 4#64 + BitVec.ofNat 64 j.val) =
    some (Push.Ent.le (FreeObj.Ent.hi E₀) j.val) := by decide +kernel
private theorem map0 : ∀ j : Fin 8, FreeObj.Ent.viewAt E₀ 12
    (FreeObj.Ent.b E₀ + FreeObj.mapSlot + BitVec.ofNat 64 j.val) =
    some (Push.Ent.le (FreeObj.Ent.l1 E₀) j.val) := by decide +kernel
private theorem l10 : ∀ j : Fin 8, FreeObj.Ent.viewAt E₀ 15
    (FreeObj.Ent.l1Slot E₀ + BitVec.ofNat 64 j.val) =
    some (Push.Ent.le (FreeObj.Ent.l2 E₀) j.val) := by decide +kernel
private theorem l20 : ∀ j : Fin 8, FreeObj.Ent.viewAt E₀ 16
    (FreeObj.Ent.l2Slot E₀ + BitVec.ofNat 64 j.val) =
    some (Push.Ent.le (FreeObj.Ent.pg E₀) j.val) := by decide +kernel
private theorem own0 : ∀ j : Fin 8, FreeObj.Ent.viewAt E₀ 18
    (FreeObj.Ent.pg E₀ + BitVec.ofNat 64 j.val) =
    some (Push.Ent.le (FreeObj.Ent.own E₀) j.val) := by decide +kernel
private theorem head0 : ∀ j : Fin 8, FreeObj.Ent.viewAt E₀ 22
    (FreeObj.Ent.pg E₀ + 24#64 + BitVec.ofNat 64 j.val) =
    some (Push.Ent.le (FreeObj.Ent.head E₀) j.val) := by decide +kernel
private theorem used0 : ∀ j : Fin 4, FreeObj.Ent.viewAt E₀ 23
    (FreeObj.Ent.pg E₀ + 16#64 + BitVec.ofNat 64 j.val) =
    some (Push.Ent.le (FreeObj.Ent.used E₀) j.val) := by decide +kernel

private theorem foFree : ∀ i : Fin 116,
    ¬ freeEnt.foot (freeEnt.b + FreeObj.foEntry + BitVec.ofNat 64 i.val) := by decide +kernel
private theorem mfFree : ∀ i : Fin 84,
    ¬ freeEnt.foot (freeEnt.b + FreeObj.mfEntry + BitVec.ofNat 64 i.val) := by decide +kernel
private theorem retFree : ∀ j : Fin 4,
    ¬ freeEnt.foot (freeEnt.g0[30] + BitVec.ofNat 64 j.val) := by decide +kernel
private theorem retOut : ¬ freeRegion freeEnt freeEnt.g0[30] := by decide +kernel

private theorem foPage : ∀ i : Fin 116,
    pageClass (page (freeEnt.b + FreeObj.foEntry + BitVec.ofNat 64 i.val)) = some (false, true) := by
  decide +kernel
private theorem mfPage : ∀ i : Fin 84,
    pageClass (page (freeEnt.b + FreeObj.mfEntry + BitVec.ofNat 64 i.val)) = some (false, true) := by
  decide +kernel

/-- A generated slice of the image is a slice of a code image. -/
private theorem piece (base : VA) (img : Nat → BitVec 8) (off : Nat) {N n : Nat}
    {f : Nat → BitVec 8}
    (v : ∀ i, i < n → virtualByte (BitVec.ofNat 64 (bias + N) + BitVec.ofNat 64 i) = f i)
    (a : ∀ j : Fin n, base + BitVec.ofNat 64 (off + j.val) =
        BitVec.ofNat 64 (bias + N) + BitVec.ofNat 64 j.val ∧ f j.val = img (off + j.val)) :
    ∀ j, j < n → virtualByte (base + BitVec.ofNat 64 (off + j)) = img (off + j) := by
  intro j h
  have b := a ⟨j, h⟩
  rw [b.1, ← b.2]
  exact v j h

private theorem foOrigin (i : Nat) (h : i < 116) :
    virtualByte (freeEnt.b + FreeObj.foEntry + BitVec.ofNat 64 i) = FreeObj.foImg i := by
  by_cases lo : i < 64
  · have p := piece (freeEnt.b + FreeObj.foEntry) FreeObj.foImg 0
      virtual_freeObject0 (by decide +kernel) i lo
    simpa using p
  · have p := piece (freeEnt.b + FreeObj.foEntry) FreeObj.foImg 64
      virtual_freeObject64 (by decide +kernel) (i - 64) (by omega)
    rw [show 64 + (i - 64) = i by omega] at p
    exact p

private theorem mfOrigin (i : Nat) (h : i < 84) :
    virtualByte (freeEnt.b + FreeObj.mfEntry + BitVec.ofNat 64 i) = FreeObj.mfImg i := by
  by_cases lo : i < 64
  · have p := piece (freeEnt.b + FreeObj.mfEntry) FreeObj.mfImg 0
      virtual_miFree0 (by decide +kernel) i lo
    simpa using p
  · have p := piece (freeEnt.b + FreeObj.mfEntry) FreeObj.mfImg 64
      virtual_miFree64 (by decide +kernel) (i - 64) (by omega)
    rw [show 64 + (i - 64) = i by omega] at p
    exact p

private theorem storesWritable : ∀ r ∈ freeEnt.stores, ∀ i, i < r.2 →
    ((pageClass (page (r.1 + BitVec.ofNat 64 i))).isSome && wr (r.1 + BitVec.ofNat 64 i)) = true := by
  decide +kernel
private theorem loadsMapped : ∀ r ∈ freeEnt.loads, ∀ i, i < r.2 →
    (pageClass (page (r.1 + BitVec.ofNat 64 i))).isSome = true := by decide +kernel
private theorem csZero : ∀ i : Fin 8,
    (pageClass (page (ProcessChecks.base + 8 + BitVec.ofNat 64 i.val))).isSome ∧
      virtualByte (ProcessChecks.base + 8 + BitVec.ofNat 64 i.val) = 0 := by decide +kernel
private theorem flagsZero : ∀ i : Fin 4,
    (pageClass (page (ProcessChecks.base + 16 + BitVec.ofNat 64 i.val))).isSome ∧
      virtualByte (ProcessChecks.base + 16 + BitVec.ofNat 64 i.val) = 0 := by decide +kernel
private theorem workWide : ∀ r ∈ ((freeEnt.b + FreeObj.foEntry, FreeObj.foLen) ::
      (freeEnt.b + FreeObj.mfEntry, FreeObj.mfLen) :: (freeEnt.loads ++ freeEnt.stores)),
    ∀ j, j < r.2 →
    ((r.1 + BitVec.ofNat 64 j).toNat < 0x50000840 ∨
      (0x60010000 ≤ (r.1 + BitVec.ofNat 64 j).toNat ∧
        (r.1 + BitVec.ofNat 64 j).toNat < 0x80000000)) := by decide +kernel

private theorem grows : ∀ q b, freeView q = some b →
    el0ReadByte? (seeReset freeState) q = some b := by
  intro q b hq
  unfold freeView at hq
  split at hq
  · cases hq; exact freeContent ‹_›
  · cases hq

local notation "E" => (FreeObj.Ent.over freeEnt (el0ReadByte? (seeReset freeState)))

theorem freeOk : FreeObj.Ent.Ok E where
  tag := show (freeEnt.hi >>> 24).toNat < 0xf5 by decide +kernel
  pgNz := show freeEnt.pg ≠ 0#64 by decide +kernel
  owner := show freeEnt.own = freeEnt.tls by decide +kernel
  used2 := show 2 ≤ freeEnt.used.toNat by decide +kernel
  bAl := show freeEnt.b.toNat % 4096 = 0 by decide +kernel
  bLo := show freeEnt.b.toNat + 0x473dc8 ≤ 2 ^ 55 by decide +kernel
  aAl := show freeEnt.a.toNat % 8 = 0 by decide +kernel
  aLo := show freeEnt.a.toNat + 8 ≤ 2 ^ 55 by decide +kernel
  pgAl := show freeEnt.pg.toNat % 8 = 0 by decide +kernel
  pgLo := show freeEnt.pg.toNat + 32 ≤ 2 ^ 55 by decide +kernel
  l1Al := show freeEnt.l1Slot.toNat % 8 = 0 by decide +kernel
  l1Lo := show freeEnt.l1Slot.toNat + 8 ≤ 2 ^ 55 by decide +kernel
  l2Al := show freeEnt.l2Slot.toNat % 8 = 0 by decide +kernel
  l2Lo := show freeEnt.l2Slot.toNat + 8 ≤ 2 ^ 55 by decide +kernel
  codeFo := fun i hi => foFree ⟨i, hi⟩
  codeMf := fun i hi => mfFree ⟨i, hi⟩
  hiR := fun j hj => FreeObj.Ent.viewAt_mono freeEnt grows 0 _ _ (hi0 ⟨j, hj⟩)
  mapR := fun j hj => FreeObj.Ent.viewAt_mono freeEnt grows 12 _ _ (map0 ⟨j, hj⟩)
  l1R := fun j hj => FreeObj.Ent.viewAt_mono freeEnt grows 15 _ _ (l10 ⟨j, hj⟩)
  l2R := fun j hj => FreeObj.Ent.viewAt_mono freeEnt grows 16 _ _ (l20 ⟨j, hj⟩)
  ownR := fun j hj => FreeObj.Ent.viewAt_mono freeEnt grows 18 _ _ (own0 ⟨j, hj⟩)
  headR := fun j hj => FreeObj.Ent.viewAt_mono freeEnt grows 22 _ _ (head0 ⟨j, hj⟩)
  usedR := fun j hj => FreeObj.Ent.viewAt_mono freeEnt grows 23 _ _ (used0 ⟨j, hj⟩)

theorem freeLinkOk : freeLink E :=
  ⟨show freeEnt.g0[30].toNat % 4 = 0 by decide +kernel,
    show freeEnt.g0[30].toNat + 4 ≤ 2 ^ 55 by decide +kernel, retOut,
    fun j hj => retFree ⟨j, hj⟩⟩

theorem freeEntry : FreeObj.Inv E freeState 0 freeState where
  gpr := rfl
  sp := rfl
  sys := fun l _ => IsaWitness.Std.UserView.LocAlg.copy_self l _
  view := fun _ _ => rfl
  codeFo := by
    intro i hi
    have old := freeCode (p := freeEnt.b + FreeObj.foEntry) (n := 116)
      (fun j hj => foPage ⟨j, hj⟩) i hi
    exact ⟨old.1.trans (congrArg some (foOrigin i hi)), old.2⟩
  codeMf := by
    intro i hi
    have old := freeCode (p := freeEnt.b + FreeObj.mfEntry) (n := 84)
      (fun j hj => mfPage ⟨j, hj⟩) i hi
    exact ⟨old.1.trans (congrArg some (mfOrigin i hi)), old.2⟩
  rdd := freeSep
  wna := fun r _ => freeAlias r.1 r.2
  wr := fun r hr i hi => freeWrite (storesWritable r hr i hi)
  nl := fun r hr i hi => freeNormal (loadsMapped r hr i hi)
  cfg := fun _ => rfl
  fgt := by
    rw [freeReset]
    exact Or.inr (by decide +kernel)
  tls := by
    rw [freeReset]
    decide +kernel
  conds := ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
    fun h => absurd h (by decide)⟩
  fr := fun _ _ _ => rfl

theorem freeCovers : ∀ v, freeWork E v → SignerFootprint record v := by
  intro v hv
  apply inFootWide
  rcases hv with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨r, hr, j, hj, rfl⟩ | ⟨r, hr, j, hj, rfl⟩
  · exact workWide _ List.mem_cons_self j hj
  · exact workWide _ (List.mem_cons_of_mem _ List.mem_cons_self) j hj
  · exact workWide r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hr)))
      j hj
  · exact workWide r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hr)))
      j hj

/-- The initial state's entry premises. -/
theorem stateFacts : CertiFFI.Card.Entry.Facts state :=
  have chip0 : CertiFFI.Card.Execution.Assumptions.ChipPremises (initial .seal memory) := by
    have h := (chip (bt := .seal) memory).chip
    rw [reset (bt := .seal) memory] at h
    exact h
  ⟨host (bt := .seal) memory, chip0,
    maintained (bt := .seal) memory dataBacked, entryRun (bt := .seal) memory,
    by unfold Proof.CfgScope; decide +kernel,
    emulator (bt := .seal) memory, Seal.ArchWitness.user (bt := .seal) memory, cfg⟩

theorem freeFacts : CertiFFI.Card.Entry.Facts freeState := by
  have back : CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.FetchBacked
      (seeReset freeState) freePC := fun c hc => by
    rw [freeHop.2] at hc
    exact freeHop.fetchReads hc (fetchBacked freePC c hc)
  rw [freeReset] at back
  exact stateFacts.transfer (t := freeState) (pc := freePC) (g := freeGpr) rfl
    (agree_edit _ _ _ (by decide +kernel) (by decide +kernel)) (takenInv_edit _ _ _)
    (by decide +kernel) back

theorem freeSystem : SysEntry freeState := by
  have f := freeFacts
  have r := freeReset
  refine ⟨by rw [r]; exact f.host, by rw [r]; exact f.chip, by rw [r]; exact f.os,
    by rw [r]; exact f.run, by rw [r]; exact f.cfgScope, by rw [r]; exact f.emu,
    by rw [r]; exact f.user, by rw [r]; exact f.cfg0, by rw [r]; decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by rw [r]; decide +kernel,
    by decide +kernel, ?_⟩
  intro h
  have e : freeState.regs.«__ThisInstrEnc» = .__A64 := rfl
  rw [e] at h
  cases h

theorem freeEnv : Environment record (SignerFootprint record) kernel freeState := by
  have proc := joint.2.1
  have at8 : ∀ {v : VA}, (pageClass (page v)).isSome = true →
      userMem freeState v = some (virtualByte v) := by
    intro v h
    have b := freeContent h
    rw [SvebM1b.el0_seeReset] at b
    exact b
  have quiet := quietAt (s := freeState) (fun i hi =>
    (at8 (csZero ⟨i, hi⟩).1).trans (congrArg some (csZero ⟨i, hi⟩).2))
  have flags : readLE (userMem freeState) (record.rseqArea + 16) 4 = some 0 := by
    apply ProcessChecks.zeroRead
    intro i hi
    exact (at8 (flagsZero ⟨i, hi⟩).1).trans (congrArg some (flagsZero ⟨i, hi⟩).2)
  have pend : IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend freeState.regs := by
    unfold IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend
    decide +kernel
  exact ⟨freeFacts.run.el0, pend, proc.policy.1, proc.policy.2.2.2.1,
    proc.filter, proc.policy.2.2.2.2, proc.mode, quiet, isolated, proc.registered, flags,
    proc.tagged⟩

/-- D2712. The direct free's entry predicate is inhabited. -/
theorem freeObjWitness : FreeObjWitness :=
  ⟨record, SignerFootprint record, E, kernel, freeState, freeEnv, freeCovers, freeSystem, rfl,
    by decide +kernel, freeOk, freeLinkOk, freeEntry⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
end
