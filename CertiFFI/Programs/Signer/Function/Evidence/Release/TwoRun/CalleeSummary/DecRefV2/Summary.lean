/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2.Trajectory
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2.Site
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2.Words
public import CertiFFI.Card.Rules.Release.Export.CalleeSummary.Defs

/-!
# `DecRefV2.Summary`: the K (`lean_dec_ref_cold` + `mi_free`) `CalleeSummary.Summary` on `d69f2a75` (D2609 K)

Defines `Region`, `EntryFetch`, `Pre`, `Post`, `Footprint`, and `summary b : Summary` for the
46-step Local fast path of `lean_dec_ref_cold` (`decEntry`) + `mi_free` (`mfEntry`):
- `Pre b`: machine facts + Local fast-path guards only (`e.Ok ∧ Inv e s 0 s`, EL0, `EntryFetch`);
  no `HeapAt` or `Ready` premises (`Ready` stays in `Hyp`, `EntryFacts` derived from `Pre`).
- `Post b`: exact 3 `mi_free` heap stores (`pg+24 := a`, `a := head`, `pg+16 := used - 1`) in
  `el0ReadByte? (seeReset t)` retaining initial `pg`/`a` identifiers across state (ABI/Sys/Mem
  frames and `Resumes` are part of `CalleeSummary.Holds`).
-/

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open CertiFFI.Card.Rules.Release.Export.CalleeSummary
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Ent (le)
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2
open CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false

/-- The PCs the 46-step Local fast path visits at load base `b`. -/
def Region (b pc : BitVec 64) : Prop :=
  ∃ k < fastLen, pc = b + pcOf (idx k)

/-- The entry word's fetch translation is in scope at `seeReset s`. -/
def EntryFetch (s : State) : Prop :=
  ∃ (c : IsaWitness.Std.Translate.Cfg) (acc : AccessDescriptor),
    IsaWitness.Std.UserView.ifetchAcc (seeReset s) = some acc ∧
    IsaWitness.Std.Translate.InScope (seeReset s) (seeReset s).regs._PC acc c ∧ c.oaBits < 56

/-- Machine fast-path precondition at load base `b` (no `HeapAt` or `Ready` premise). -/
def Pre (b : BitVec 64) (s : State) : Prop :=
  s.regs.PSTATE.EL = 0#2 ∧ EntryFetch s ∧
    ∃ e : Ent, e.b = b ∧ e.Ok ∧ e.RetOk ∧ Inv e s 0 s

/-- Exact postcondition: the 3 `mi_free` heap stores (`pg+24 := a`, `a := head`, `pg+16 := used-1`)
as EL0-visible read bytes plus low-128 SIMD/FP (`D8`–`D15`) preservation, retaining the initial
`e.pg` and `e.a` identifiers across state. -/
def Post (b : BitVec 64) (s t : State) : Prop :=
  ∃ e : Ent, e.b = b ∧ e.Ok ∧ e.RetOk ∧ Inv e s 0 s ∧
    (∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128) ∧
    (∀ j < 8, el0ReadByte? (seeReset t) ((e.pg + 24#64) + BitVec.ofNat 64 j) = some (le e.a j)) ∧
    (∀ j < 8, el0ReadByte? (seeReset t) (e.a + BitVec.ofNat 64 j) = some (le e.head j)) ∧
    (∀ j < 4, el0ReadByte? (seeReset t) ((e.pg + 16#64) + BitVec.ofNat 64 j) = some (le (e.used - 1#32) j))

/-- The EL0 virtual bytes the 46-step Local fast path may modify (64B stack frame + 3 heap stores). -/
def Footprint (b : BitVec 64) (s : State) (x : BitVec 64) : Prop :=
  ∃ e : Ent, e.b = b ∧ e.Ok ∧ e.RetOk ∧ Inv e s 0 s ∧ e.foot x

/-- **The v2 `lean_dec_ref_cold` Local fast-path `CalleeSummary.Summary`** at load base `b`. -/
def summary (b : BitVec 64) : Summary where
  entry := b + decEntry
  words := words
  Site := Site
  Region := Region b
  Pre := Pre b
  fuel := fun _ => fastLen
  Post := Post b
  Footprint := Footprint b

/-- Entry PC belongs to `Region b`. -/
theorem entry_mem_region (b : BitVec 64) : Region b (b + decEntry) := by
  refine ⟨0, by decide, ?_⟩
  simp [idx, pcOf]

/-- Post-state `Inv e s0 46 t` immediately implies `Post b s0 t` (connecting `post_stores_readback`
to `el0ReadByte? (seeReset t)` via `Inv.view` on untagged low VAs, plus `vlow`). -/
theorem post_of_inv46 {b : BitVec 64} {e : Ent} {s0 t : State}
    (hb : e.b = b) (hok : e.Ok) (hro : e.RetOk) (hInv0 : Inv e s0 0 s0) (hInv46 : Inv e s0 46 t) :
    Post b s0 t := by
  obtain ⟨hpg24, ha, hpg16⟩ := e.post_stores_readback hok
  have haLo := hok.aLo
  have hpgLo := hok.pgLo
  refine ⟨e, hb, hok, hro, hInv0, hInv46.vlow, ?_, ?_, ?_⟩
  · intro j hj
    have hu : KitMem.Untagged ((e.pg + 24#64) + BitVec.ofNat 64 j) := by
      unfold KitMem.Untagged; bv_omega
    rw [hInv46.view _ hu]
    exact hpg24 j (by omega)
  · intro j hj
    have hu : KitMem.Untagged (e.a + BitVec.ofNat 64 j) := by
      unfold KitMem.Untagged; bv_omega
    rw [hInv46.view _ hu]
    exact ha j (by omega)
  · intro j hj
    have hu : KitMem.Untagged ((e.pg + 16#64) + BitVec.ofNat 64 j) := by
      unfold KitMem.Untagged; bv_omega
    rw [hInv46.view _ hu]
    exact hpg16 j (by omega)

/-- Post-state `Inv e s0 46 t` immediately implies `AbiFrame s0 t` (given `t.regs.PSTATE.EL = 0#2`). -/
theorem abiFrame_of_inv46 {e : Ent} {s0 t : State}
    (hInv0 : Inv e s0 0 s0) (hInv46 : Inv e s0 46 t) (hel : t.regs.PSTATE.EL = 0#2) :
    AbiFrame s0 t := by
  refine ⟨?_, ?_, hel⟩
  · intro i hi h19
    rw [hInv46.gpr, hInv0.gpr]
    exact e.gAt_46_abi i hi h19
  · rw [hInv46.sp, hInv0.sp]
    rfl

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRefV2
