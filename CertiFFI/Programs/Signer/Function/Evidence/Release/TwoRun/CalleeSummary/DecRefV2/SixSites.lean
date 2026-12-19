/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2.Holds
public import CertiFFI.Programs.Signer.Interface.Facts

/-!
# `DecRefV2.SixSites`: six decrement call-site instantiation & allocator join (D2617 K3)

Instantiates `DecRefV2.summary b` (`lean_dec_ref_cold` + `mi_free` on `d69f2a75`) at all six
scale-up decrement call sites (`Signer.decref.{isCanonDC, highBit10c, highBit130, FEadd, FEhalf,
FEmul}`):
- Symbolic `bl` target (`b + site + disp = (summary b).entry`) and return address (`b + site + 4`)
  for all 6 sites, with zero tracked image literals (all offsets from generated `Signer.Facts` and
  `DecRefV2.Code`).
- `retOk_of_disjImage`: every site's return word `[b + site + 4, b + site + 8)` satisfies
  `Ent.RetOk` whenever the caller's stack frame `[sp - 64, sp)`, object header `[a, a + 8)`, and
  page metadata `[pg, pg + 32)` lie outside the image span `[b, b + mapLimit)`.
- `post_freelist_push`: allocator-join view of `DecRefV2.Post b`: `mi_free` pushes `e.a` onto
  page `e.pg`'s local free list (`pg + 24 := e.a`, `e.a := e.head`, `pg + 16 := e.used - 1`).
-/

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof CertiFFI.Card.Execution.Proof IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.LineCert
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.CalleeSummary
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Programs.Signer.Facts
open IsaWitness.Release.Export
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2
open Push.Ent (le)
set_option autoImplicit false

/-- The six `bl <lean_dec_ref_cold>` call sites of `D-DECREF` (image-relative offsets from
generated `Signer.Interface.Facts`). -/
abbrev sixSites : List Nat :=
  [decref.isCanonDC, decref.highBit10c, decref.highBit130,
   decref.FEadd, decref.FEhalf, decref.FEmul]

/-- Every site in `sixSites` is 4-byte aligned and its return word `[site + 4, site + 8)` lies
strictly inside `[0, mapLimit)`. -/
theorem sixSites_bounds :
    ∀ site ∈ sixSites, site % 4 = 0 ∧ site + 8 ≤ mapLimit := by
  intro site hs
  simp only [sixSites, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- At any 4 KiB-aligned load base `b` with `b + mapLimit ≤ 2^55`, every site's return address
`b + site + 4` is 4-byte aligned and `[b + site + 4, b + site + 8)` is low (`< 2^55`). -/
theorem sixSites_retAddr_ok {b : BitVec 64} (hbAl : b.toNat % 4096 = 0)
    (hbLo : b.toNat + mapLimit ≤ 2 ^ 55) {site : Nat} (hs : site ∈ sixSites) :
    (b + BitVec.ofNat 64 (site + 4)).toNat % 4 = 0 ∧
      (b + BitVec.ofNat 64 (site + 4)).toNat + 4 ≤ 2 ^ 55 := by
  obtain ⟨hal, hlim⟩ := sixSites_bounds site hs
  bv_omega

/-- Adding `decEntry - site` at `b + site` lands on `(summary b).entry = b + decEntry`. -/
theorem sixSites_bl_target (b : BitVec 64) (site : Nat) :
    (b + BitVec.ofNat 64 site) + (decEntry - BitVec.ofNat 64 site) = (summary b).entry := by
  simp only [summary]; bv_omega

/-- A span `[va, va + len)` is disjoint from the image `[b, b + mapLimit)` (modulo `2^64`). -/
def DisjImage (b : BitVec 64) (va : BitVec 64) (len : Nat) : Prop :=
  ∀ j < len, ∀ k < mapLimit, va + BitVec.ofNat 64 j ≠ b + BitVec.ofNat 64 k

/-- Whenever an entry `e` has `X30 = b + site + 4` for one of the 6 decrement call sites and its
64 B stack frame, 8 B object header, and 32 B page metadata are disjoint from `[b, b + mapLimit)`,
the return address satisfies `e.RetOk`. -/
theorem retOk_of_disjImage {e : Ent} (hok : e.Ok) {site : Nat} (hs : site ∈ sixSites)
    (hlr : e.g0[30] = e.b + BitVec.ofNat 64 (site + 4))
    (hsp : DisjImage e.b e.spF 64) (ha : DisjImage e.b e.a 8) (hpg : DisjImage e.b e.pg 32) :
    e.RetOk := by
  obtain ⟨hal, hlim⟩ := sixSites_bounds site hs
  obtain ⟨hretAl, hretLo⟩ := sixSites_retAddr_ok hok.bAl hok.bLo hs
  refine ⟨hlr ▸ hretAl, hlr ▸ hretLo, fun j hj hfoot => ?_⟩
  rw [hlr] at hfoot
  obtain ⟨r, hr, i, hi, heq⟩ := hfoot
  have hk : site + 4 + j < mapLimit := by omega
  have haddr : e.b + BitVec.ofNat 64 (site + 4) + BitVec.ofNat 64 j =
      e.b + BitVec.ofNat 64 (site + 4 + j) := by bv_omega
  rw [haddr] at heq
  simp only [Ent.stores, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hsp i (by omega) (site + 4 + j) hk heq.symm
  · exact hsp (16 + i) (by omega) (site + 4 + j) hk (by rw [heq]; dsimp only; bv_omega)
  · exact hsp (32 + i) (by omega) (site + 4 + j) hk (by rw [heq]; dsimp only; bv_omega)
  · exact hsp (48 + i) (by omega) (site + 4 + j) hk (by rw [heq]; dsimp only; bv_omega)
  · exact hpg (24 + i) (by omega) (site + 4 + j) hk (by rw [heq]; dsimp only; bv_omega)
  · exact ha i hi (site + 4 + j) hk heq.symm
  · exact hpg (16 + i) (by omega) (site + 4 + j) hk (by rw [heq]; dsimp only; bv_omega)

/-- Allocator-join view of `DecRefV2.Post b`: the returned state `t` exposes the exact 3 `mi_free`
free-list-push writes (`pg+24 := e.a`, `e.a := e.head`, `pg+16 := e.used - 1`) in
`el0ReadByte? (seeReset t)` while preserving `e.pg`, `e.a`, `e.head`, `e.used`, and low-128
SIMD/FP registers. -/
theorem post_freelist_push {b : BitVec 64} {s t : State} (hp : Post b s t) :
    ∃ e : Ent, e.b = b ∧ e.Ok ∧ e.RetOk ∧ Inv e s 0 s ∧
      (∀ j < 8, el0ReadByte? (seeReset t) ((e.pg + 24#64) + BitVec.ofNat 64 j) = some (le e.a j)) ∧
      (∀ j < 8, el0ReadByte? (seeReset t) (e.a + BitVec.ofNat 64 j) = some (le e.head j)) ∧
      (∀ j < 4, el0ReadByte? (seeReset t) ((e.pg + 16#64) + BitVec.ofNat 64 j) =
        some (le (e.used - 1#32) j)) := by
  obtain ⟨e, hb, hok, hro, h0, _, h1, h2, h3⟩ := hp
  exact ⟨e, hb, hok, hro, h0, h1, h2, h3⟩

/-- **Combined six-site `CalleeSummary.Holds` package** for `D-DECREF`: `Pie.PieHolds` for
`DecRefV2.summary` together with the `bl` target and `RetOk` discharge at all 6 decrement call
sites of `d69f2a75`. -/
theorem sixSites_package
    {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
    [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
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
    [IsaWitness.ModelIface.Step.S3Undef.Facts] [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]
    [IsaWitness.ModelIface.Arch.S3Interrupt.Facts] [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (hP : IsaWitness.Cycle.Proof.S3V2.SeeRetryInv.PrimNoSee)
    (hClean : CanonSeeClean
      (IsaWitness.Forms.Export.Inventory.canon I hI))
    (hDraws : ∀ (f : Form)
        (W : FormWitness f),
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W →
      ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases →
      ∀ x, (cs.prog real x).DrawsSafe)
    (hcanon : ∀ f W, Push.invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W) :
    Pie.PieHolds I hI real Push.invF summary mapLimit ∧
      (∀ b site, (b + BitVec.ofNat 64 site) + (decEntry - BitVec.ofNat 64 site) = (summary b).entry) ∧
      (∀ site ∈ sixSites, site % 4 = 0 ∧ site + 8 ≤ mapLimit) :=
  ⟨pieHolds I hI hCL hS4 hP hClean hDraws hcanon, sixSites_bl_target, sixSites_bounds⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2
