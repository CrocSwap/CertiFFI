/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.Defs
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.AllocWrap
public import CertiFFI.Card.Walk.Terminal
public import CertiFFI.Card.Walk.Checks

/-! D2899 Lean Piece 2. Machine-level 1-cycle AArch64 contract for the bump-arena
no-op free routines (`mi_free`, `mi_free_size`, `free`, `lean_mi_theap_cache_init`
in `signer_alloc.c`), each compiled to a single `ret` (`0xd65f03c0`).

Parameterized by any low, 4-byte-aligned entry address `entry : VA`, so no image
addresses are pinned here; after the batched signer repin, each symbol instantiates
`bumpFreeProgress` with its concrete VA. -/
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (extraKept_refl)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.KitMem (Untagged)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
open CertiFFI.Card.Interrupt.Entry
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.CalleeSummary (AbiFrame)
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open IsaWitness.Release.Export.KitMem (Untagged)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (extraKept_refl)
open CertiFFI.Card.Walk
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

/-- Encoded AArch64 `ret` (`RET X30`). -/
def retWord : BitVec 32 := 0xd65f03c0#32

/-- 1-row walk table for a 1-instruction `ret` callee at `entry`. -/
def bumpFreeTable (entry : VA) (g0 : Vector (BitVec 64) 31) (sp0 : BitVec 64)
    (v0 : Bytes) : Table where
  len := 1
  pc := fun i => if i = 0 then entry else g0[30]
  word := fun _ => retWord
  gpr := fun _ => g0
  sp := fun _ => sp0
  view := fun _ => v0
  region := fun pc => pc = entry
  writes := fun _ => False
  ret := g0[30]
  test := fun _ _ => True

/-- Entry predicate for a 1-instruction `ret` callee at `entry`. -/
structure XBF (r : LaunchRecord) (P : VA → Prop) (entry : VA) (k : LinuxK) (s : State) :
    Prop where
  env : Environment r P k s
  entryLow : entry.toNat + 4 ≤ 2 ^ 55
  pc : s.regs._PC = entry
  retAligned : s.regs.gpr[30].toNat % 4 = 0
  retLow : s.regs.gpr[30].toNat + 4 ≤ 2 ^ 55
  retDistinct : entry ≠ s.regs.gpr[30]
  ready : Ready s entry retWord
  small : Small s
  btype : s.regs.PSTATE.BTYPE = 0#2
  sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s)
  fetch : FetchAt s entry retWord

/-- Return facts: every GPR, SP, and untagged byte is preserved identically, zero
memory writes occur, the caller continues, and `CardFrame` holds with empty write set. -/
def bumpFreePost (r : LaunchRecord) (k : LinuxK) (s t : State) : Prop :=
  t.regs.gpr = s.regs.gpr ∧
  t.regs.SP_EL0 = s.regs.SP_EL0 ∧
  (∀ q : VA, Untagged q →
    el0ReadByte? (seeReset t) q = el0ReadByte? (seeReset s) q) ∧
  Continues (fun _ => False) s t ∧
  CertiFFI.Card.CardFrame r.os.space Low (TagClosed (fun _ => False)) 0 k
    (userSide s) k (userSide t)

/-- D2899 no-op free contract: from every admitted entry at `entry`, one
uninterrupted cycle returns to `X30`, stays at `entry`, writes zero bytes,
and preserves all registers and memory. -/
def BumpFreeProgress : Prop :=
  ∀ r P entry k s, XBF r P entry k s →
    confined r.main 1 s.regs.gpr[30] (fun pc => pc = entry) (fun _ _ => False)
      (bumpFreePost r k s) k s

private theorem tagClosed_empty (q : VA) : ¬ TagClosed (fun _ => False) q := by
  rintro ⟨_, h, _⟩
  exact h

private theorem XBF.valid {r : LaunchRecord} {P : VA → Prop} {entry : VA} {k : LinuxK}
    {s : State} (x : XBF r P entry k s) :
    (bumpFreeTable entry s.regs.gpr s.regs.SP_EL0 (el0ReadByte? (seeReset s))).Valid where
  region := by intro i hi; dsimp only [bumpFreeTable] at hi; have h0 : i = 0 := by omega
               subst h0; rfl
  miss := by intro i hi; dsimp only [bumpFreeTable] at hi; have h0 : i = 0 := by omega
             subst h0; exact x.retDistinct
  low := by intro i hi; dsimp only [bumpFreeTable] at hi; have h0 : i = 0 := by omega
            subst h0; exact x.entryLow
  clear := by intro _ _ _ _; exact tagClosed_empty _

private theorem XBF.site {r : LaunchRecord} {P : VA → Prop} {entry : VA} {k : LinuxK}
    {s : State} (x : XBF r P entry k s) :
    (bumpFreeTable entry s.regs.gpr s.regs.SP_EL0 (el0ReadByte? (seeReset s))).ReturnSite s where
  lr := rfl
  aligned := x.retAligned
  low := x.retLow
  clear := fun _ _ => tagClosed_empty _

private theorem XBF.start {r : LaunchRecord} {P : VA → Prop} {entry : VA} {k : LinuxK}
    {s : State} (x : XBF r P entry k s) :
    (bumpFreeTable entry s.regs.gpr s.regs.SP_EL0 (el0ReadByte? (seeReset s))).At s 0 s := by
  refine Table.entry ⟨x.pc, rfl, rfl, fun _ _ => rfl, trivial⟩
    x.ready x.small x.btype x.sep ?_
  intro j hj
  dsimp only [bumpFreeTable] at hj
  have h0 : j = 0 := by omega
  subst h0
  exact x.fetch

theorem XBF.walk {r : LaunchRecord} {P : VA → Prop} {entry : VA} {k : LinuxK} {s : State}
    (x : XBF r P entry k s) :
    ∃ t, (bumpFreeTable entry s.regs.gpr s.regs.SP_EL0 (el0ReadByte? (seeReset s))).Returned s t ∧
         (bumpFreeTable entry s.regs.gpr s.regs.SP_EL0 (el0ReadByte? (seeReset s))).Row 1 t := by
  have ck : ChecksFor (rebuildAvoid ++ fpLocs) retWord :=
    ⟨by decide +kernel, by decide +kernel⟩
  have front : (bumpFreeTable entry s.regs.gpr s.regs.SP_EL0
      (el0ReadByte? (seeReset s))).Block s 0 0 :=
    fun s' h => ⟨s', ⟨fun _ k' => ⟨[], [k'], [], .nil k' s', rfl, fun _ hm => nomatch hm⟩,
      .refl _, IsaWitness.Release.Export.TwoRunRegAgree.agree_refl _ _, extraKept_refl _, fun _ => rfl,
      fun _ _ _ => rfl⟩, h⟩
  refine Table.returnLR x.valid rfl x.site front x.start ?_ ?_ ?_ ?_
    (ck.indirect (w := retWord) rfl) rfl rfl rfl rfl rfl (fun _ => trivial)
  · dsimp only [bumpFreeTable, retWord]; decide +kernel
  · dsimp only [bumpFreeTable, retWord]; decide +kernel
  · dsimp only [bumpFreeTable, retWord]; decide +kernel
  · dsimp only [bumpFreeTable, retWord]; decide +kernel

/-- Proof of `BumpFreeProgress` for every 1-instruction `ret` callee. -/
theorem bumpFreeProgress : BumpFreeProgress := by
  intro r P entry k s x
  obtain ⟨t, ret, row⟩ := x.walk
  obtain ⟨xs, ks, os, path, len, each, writes⟩ := ret.run.bounded r.main k
  have abi : AbiFrame s t := by
    refine ⟨fun i _ _ => ?_, row.sp, ret.el⟩
    rw [row.gpr]; rfl
  have fr := ret.run.frame
  refine ⟨xs, ks, os, t, path, Nat.le_of_eq len, ⟨ret.el, ret.pc⟩,
    fun st mem => ⟨fun h => (each st mem).1 h.2, (each st mem).2⟩, ?_, writes⟩
  refine ⟨row.gpr, row.sp, row.view,
    ⟨abi, ret.run.sys, ret.bt, ret.quiet, ret.resumes, ret.run.vec, ret.run.extra,
     ret.run.walk, ?_⟩,
    cardFrame x.env.level abi ret.run.extra fr⟩
  intro q lo out
  rw [IsaWitness.Release.Export.SvebM1b.el0_seeReset, IsaWitness.Release.Export.SvebM1b.el0_seeReset]
  exact fr q lo out

end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
end
