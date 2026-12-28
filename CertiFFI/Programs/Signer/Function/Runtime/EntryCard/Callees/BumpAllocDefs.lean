/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.Defs
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.AllocWrap
public import CertiFFI.Programs.Signer.Function.Runtime.Proofs.BumpArenaProofs
public import CertiFFI.Programs.Signer.Interface.Facts
public import CertiFFI.Card.Walk.OpStep
public import CertiFFI.Card.Walk.OpStepMem
public import CertiFFI.Card.Walk.Cbz
public import CertiFFI.Card.Walk.Ubfm
public import CertiFFI.Card.Walk.Ret
public import CertiFFI.Card.Walk.Return
public import CertiFFI.Card.Walk.System
public import CertiFFI.Card.Walk.Checks
public import CertiFFI.Card.Walk.Values
public import CertiFFI.Card.Walk.FlagsHi
public import CertiFFI.Card.Walk.Lower

/-! D2899 Lean Piece 3. Parameterized 21-cycle straight-line AArch64 fast-path walk
for `lean_alloc_small_object_core(unsigned sz)` in `signer_alloc.c`.

Zero `signer-v2.elf` image addresses are pinned: the walk is parameterized over any
low, 4-byte-aligned `entry : VA` and relocation bundle `rel : BumpAllocReloc`
(instantiable in one line of `decide +kernel` once the batched signer re-link/repin
lands).

The 21-instruction fast path (`0..20`):
- checks `w0 ≠ 0`, `cur ≤ defaultCap (4 MiB)`, and `cur + align16(w0) ≤ defaultCap`
  without taking any OOM branch,
- writes exactly 16 bytes (tag-closed): the updated bump cursor `cur + align16(w0)`
  at `[bumpAddr, bumpAddr + 8)` and the 8-byte Lean object header
  `BumpArena.leanHeaderWord w0` (`m_rc = 0, m_cs_sz = w0 & 0xffff, m_other = 0, m_tag = 0`)
  at `[arenaBase + cur, arenaBase + cur + 8)`,
- returns `va = arenaBase + cur` in `X0`, preserving `X6..X30` (including all
  callee-saved registers and `LR`) and `SP_EL0`,
- bridges the machine post-state directly to `BumpArena.allocStep` and `ArenaInv`
  from Piece 1 (`BumpArenaProofs.lean`). -/

open IsaWitness.Release.Export.S3Rebuild (NextWordFacts next_agree)
open IsaWitness.Release.Export.S3RebuildCfg (cfgAt_of_agree rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (ExtraKept extraKept_refl)
open IsaWitness.Release.Export.Walk (copyW maskX)
open IsaWitness.Release.Export.Walk.Region (ownWrites_of_noWrite)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.KitMem (Untagged)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
open CertiFFI.Card.Interrupt.Entry
abbrev arenaSizeBV : BitVec 64 := BitVec.ofNat 64 CertiFFI.Programs.Signer.Facts.signerArenaSize
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open OSWitness.Standard.SealStep
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.CalleeSummary (AbiFrame SysFrame Resumes)
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open IsaWitness.Release.Export.KitMem (Untagged)
open CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.S3RebuildCfg
open IsaWitness.Release.Export.S3RebuildCfg.CfgCarry
open IsaWitness.Release.Export.SvebM1b (ExtraKept extraKept_refl)
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Walk
open CertiFFI.Card.Walk.Region
open CertiFFI.Card.Walk.OpStep
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Translate IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Forms.Impl.Forms.LoadStore
open IsaWitness.Forms.Impl.LdstKit (dbytes storeData loadVal)
open IsaWitness.Release.Export.FormInventory (fullInventory)
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Facts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecSet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecChain
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Fetch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_EndOfDecode
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_UserEndFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3Undef
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3ProfileOff
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Interrupt
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3SyncEnd
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr

local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  IsaWitness.Release.s3V2Facts_of_remaining IsaWitness.Release.Export.FormInventory.fullInstance rfl

/-! ### 1. Exact step-counted region contracts and terminal `RET X30` -/

/-- Exact `n`-cycle SESE region contract. -/
def StepContract (E : Env) (n : Nat) (entryPC exitPC : BitVec 64)
    (P Q : State → Prop) : Prop :=
  ∀ s, Region.At E entryPC s → P s → ∃ t, Region.Run E n s t ∧ Region.At E exitPC t ∧ Q t

theorem StepContract.seq {E : Env} {n₁ n₂ : Nat} {pc₀ pc₁ pc₂ : BitVec 64}
    {P M Q : State → Prop}
    (c₁ : StepContract E n₁ pc₀ pc₁ P M) (c₂ : StepContract E n₂ pc₁ pc₂ M Q) :
    StepContract E (n₁ + n₂) pc₀ pc₂ P Q := by
  intro s hAt hP
  obtain ⟨t₁, r₁, hAt₁, hM⟩ := c₁ s hAt hP
  obtain ⟨t₂, r₂, hAt₂, hQ⟩ := c₂ t₁ hAt₁ hM
  exact ⟨t₂, r₁.append r₂, hAt₂, hQ⟩

theorem s1RegKeep {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    {rd : Nat} {val : BitVec 64}
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : CertiFFI.Card.Walk.Continues w)
    (hnext : pc + 4#64 = nextPC)
    (hstep : ∀ (s : State), s.regs._PC = pc → Cursor E.code s pc w → atState s₀ g sp fl V s →
      ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧
        RegPost s t w rd val (IsaWitness.Release.Export.KitL1.userNZCV (projRegs s))) :
    StepContract E 1 pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds rd val) sp fl V) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  obtain ⟨t, _, _, rp⟩ := hstep s atPC cur' hSt
  have hp : t.regs._PC = nextPC := by rw [rp.out.1, atPC, hnext]
  obtain ⟨run, hAt'⟩ := Region.stepReg good mem nextMem atPC cur' hw rp hp
  refine ⟨t, run, hAt', hSt.1.trans run.walk, ?_, ?_, ?_, ?_⟩
  · rw [rp.out.2.1, hSt.2.1]
  · rw [rp.out.2.2.2.1, hSt.2.2.1]
  · exact flagsMatch_of_userNZCV cur'.ready.el hSt.2.2.2.1
      rp.out.2.2.1.1 rp.out.2.2.1.2.1 rp.out.2.2.1.2.2.1 rp.out.2.2.1.2.2.2
  · intro q hq
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, rp.frame q]
    exact hSt.2.2.2.2 q hq

theorem s1RegFlags {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    {rd : Nat} {val : BitVec 64} {fl' : BitVec 4}
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : CertiFFI.Card.Walk.Continues w)
    (hnext : pc + 4#64 = nextPC)
    (hstep : ∀ (s : State), s.regs._PC = pc → Cursor E.code s pc w → atState s₀ g sp fl V s →
      ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧ RegPost s t w rd val fl') :
    StepContract E 1 pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds rd val) sp (some fl') V) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  obtain ⟨t, _, _, rp⟩ := hstep s atPC cur' hSt
  have hp : t.regs._PC = nextPC := by rw [rp.out.1, atPC, hnext]
  obtain ⟨run, hAt'⟩ := Region.stepReg good mem nextMem atPC cur' hw rp hp
  refine ⟨t, run, hAt', hSt.1.trans run.walk, ?_, ?_, ?_, ?_⟩
  · rw [rp.out.2.1, hSt.2.1]
  · rw [rp.out.2.2.2.1, hSt.2.2.1]
  · exact ⟨rp.out.2.2.1.1, rp.out.2.2.1.2.1, rp.out.2.2.1.2.2.1, rp.out.2.2.1.2.2.2⟩
  · intro q hq
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, rp.frame q]
    exact hSt.2.2.2.2 q hq

theorem s1Load {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    {Rt : BitVec 5} {val : BitVec 64}
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : CertiFFI.Card.Walk.Continues w)
    (hnext : pc + 4#64 = nextPC)
    (hstep : ∀ (s : State), s.regs._PC = pc → Cursor E.code s pc w → atState s₀ g sp fl V s →
      ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧ LoadPost s t Rt val) :
    StepContract E 1 pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds Rt.toNat val) sp fl V) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  obtain ⟨t, _, _, lp⟩ := hstep s atPC cur' hSt
  have hp : t.regs._PC = nextPC := by rw [lp.pc, atPC, hnext]
  obtain ⟨run, hAt'⟩ := Region.stepLoad good mem nextMem atPC cur' hw lp hp
  refine ⟨t, run, hAt', hSt.1.trans run.walk, ?_, ?_, ?_, ?_⟩
  · rw [lp.gpr, hSt.2.1]
  · rw [lp.kept.1.1, hSt.2.2.1]
  · exact flagsMatch_of_eq hSt.2.2.2.1
      lp.flags.1 lp.flags.2.1 lp.flags.2.2.1 lp.flags.2.2.2
  · intro q hq
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, lp.frame q hq.low]
    exact hSt.2.2.2.2 q hq

theorem s1Store {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    {va : BitVec 64} {n : Nat} {v : BitVec (n * 8)}
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : CertiFFI.Card.Walk.Continues w)
    (hnext : pc + 4#64 = nextPC)
    (hlow : va.toNat + n ≤ 2 ^ 55)
    (inW : ∀ q, IsaWitness.Release.Export.KitMem.InFoot va n q → TagClosed E.writes q)
    (hstep : ∀ (s : State), s.regs._PC = pc → Cursor E.code s pc w → atState s₀ g sp fl V s →
      ∃ t, SailCycleV42 Rat s t ∧ t.regs.PSTATE.EL = 0#2 ∧ WritePost s t va n v) :
    StepContract E 1 pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g sp fl (patch V va n (fun j => v.extractLsb' (8 * j) 8))) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  obtain ⟨t, _, _, wp⟩ := hstep s atPC cur' hSt
  have hp : t.regs._PC = nextPC := by rw [wp.pc, atPC, hnext]
  obtain ⟨run, hAt'⟩ := Region.stepStore good mem nextMem atPC cur' hw wp hp inW
  refine ⟨t, run, hAt', hSt.1.trans run.walk, ?_, ?_, ?_, ?_⟩
  · rw [wp.gpr, hSt.2.1]
  · rw [wp.kept.1.1, hSt.2.2.1]
  · exact flagsMatch_of_eq hSt.2.2.2.1
      wp.kept.1.2.2.1 wp.kept.1.2.2.2.1 wp.kept.1.2.2.2.2.1 wp.kept.1.2.2.2.2.2.1
  · intro q hq
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset]
    unfold patch
    by_cases hIn : (q - va).toNat < n
    · rw [ite_eq_left_iff.mpr (fun h => absurd hIn h)]
      have hqEq : va + BitVec.ofNat 64 (q - va).toNat = q := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
      have hbyte := wp.bytes (q - va).toNat hIn
      rw [hqEq] at hbyte
      exact hbyte
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hIn)]
      have hNotIn : ¬ IsaWitness.Release.Export.KitMem.InFoot va n q := by
        rintro ⟨j, hj, hteq⟩
        have huj : Untagged (va + BitVec.ofNat 64 j) := CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt (by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        have hqEq : q = va + BitVec.ofNat 64 j := by
          have h1 : IsaWitness.Release.Export.KitMem.untag q = q := KitMem.untag_of_lt (by unfold Untagged at hq; omega)
          have h2 : IsaWitness.Release.Export.KitMem.untag (va + BitVec.ofNat 64 j) = va + BitVec.ofNat 64 j :=
            KitMem.untag_of_lt (by unfold Untagged at huj; omega)
          rw [← h1, ← h2]; exact hteq
        apply hIn
        rw [hqEq]
        have hsub : va + BitVec.ofNat 64 j - va = BitVec.ofNat 64 j := by bv_omega
        rw [hsub, BitVec.toNat_ofNat]
        exact Nat.lt_of_le_of_lt (Nat.mod_le j (2 ^ 64)) hj
      rw [wp.frame q hq.low hNotIn]
      exact hSt.2.2.2.2 q hq


theorem s1LdrU {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : LdrImmU.Fields) (d : BitVec (dbytes (LdrImmU.dsz x) * 8))
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : CertiFFI.Card.Walk.Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LdrImmU.form)
    (enc : LdrImmU.encode x = w)
    (rt : x.Rt.toNat ≠ 31)
    (addr : baseOf g sp x.Rn + LdrImmU.offset x = b)
    (hsp : stackOK sp x.Rn)
    (sz : Table.Width (dbytes (LdrImmU.dsz x)))
    (read : ReadOK s₀ V b (dbytes (LdrImmU.dsz x)) d)
    (al : Mem.Store.isAligned b (dbytes (LdrImmU.dsz x)) = true) :
    StepContract E 1 pc nextPC (atState s₀ g sp fl V)
      (atState s₀ (g.setIfInBounds x.Rt.toNat
        (loadVal (LdrImmU.dsz x) (LdrImmU.regsz x) false (Sail.BitVec.castWidth d))) sp fl V) :=
  s1Load good det mem nextMem hw hnext fun _ _ cur hSt =>
    ldr cur.ready x cf enc rt d (loadView_of_atState cur hw nr hSt addr hsp sz read al)

theorem s1StrU {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : StrImmU.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : CertiFFI.Card.Walk.Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some StrImmU.form)
    (enc : StrImmU.encode x = w)
    (addr : baseOf g sp x.Rn + StrImmU.offset x = b)
    (hsp : stackOK sp x.Rn)
    (sz : Table.Width (dbytes (StrImmU.dsz x)))
    (wr : WriteOK E s₀ b (dbytes (StrImmU.dsz x)))
    (al : Mem.Store.isAligned b (dbytes (StrImmU.dsz x)) = true) :
    StepContract E 1 pc nextPC (atState s₀ g sp fl V)
      (atState s₀ g sp fl (patch V b (dbytes (StrImmU.dsz x))
        (fun j => (Sail.BitVec.castWidth (m := dbytes (StrImmU.dsz x) * 8)
          (storeData (StrImmU.dsz x) x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) :=
  s1Store good det mem nextMem hw hnext wr.access.low wr.inW fun s _ cur hSt => by
    have hva : IsaWitness.Release.Export.KitStore.storeVAB x.Rn (StrImmU.offset x) s.regs = b := by
      change IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs + StrImmU.offset x = b
      rw [baseVal_of_atState hSt, addr]
    obtain ⟨t, hc, hel, wp⟩ := strU cur.ready x cf enc
      (writeGuard_of_atState cur hw nr hSt hva hsp sz wr.access al)
    rw [hva, storeData_of_atState hSt] at wp
    exact ⟨t, hc, hel, wp⟩

theorem s1Bcond {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : BitVec 4} {V : Bytes}
    (x : Branch.BCond.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : CertiFFI.Card.Walk.Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (cf : classifyForm w = some Branch.BCond.form)
    (enc : Branch.BCond.encode x = w)
    (hlow : (Table.destination pc x.imm19).toNat < 2 ^ 55)
    (hfall : condHolds x.cond fl = false)
    (hnext : pc + 4#64 = nextPC) :
    StepContract E 1 pc nextPC (atState s₀ g sp (some fl) V) (atState s₀ g sp (some fl) V) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  have rg := regGuardOf cur' hw nr
  have bg : BcondGuard s w' x :=
    { cf := cf, enc := enc, nr := rg.nr, av := rg.av, bt := rg.bt, sep := rg.sep,
      low := by simp only [Branch.Cond.target, Table.destination, atPC] at hlow ⊢; exact hlow }
  obtain ⟨t, _, _, bk⟩ := bcondKept cur'.ready bg
  have hcond : Conditional.holds x.cond s.regs.PSTATE = false := by
    have hf := hSt.2.2.2.1
    simp only [flagsMatch] at hf
    have hc : Conditional.holds x.cond s.regs.PSTATE = condHolds x.cond fl := by
      simp only [Conditional.holds, condHolds, IsaWitness.Release.Export.KitL1.holdsU, snapRegs,
        hf.1, hf.2.1, hf.2.2.1, hf.2.2.2]
    rw [hc, hfall]
  have hp : t.regs._PC = nextPC := by
    rw [bk.pc, hcond]; simp [atPC, hnext]
  obtain ⟨run, hAt'⟩ := Region.stepBcond good mem nextMem atPC cur' hw bk hp
  refine ⟨t, run, hAt', hSt.1.trans run.walk, ?_, ?_, ?_, ?_⟩
  · rw [bk.gpr, hSt.2.1]
  · rw [bk.sp, hSt.2.2.1]
  · exact flagsMatch_of_eq hSt.2.2.2.1
      bk.kept.1.2.2.1 bk.kept.1.2.2.2.1 bk.kept.1.2.2.2.2.1 bk.kept.1.2.2.2.2.2.1
  · intro q hq
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, bk.frame q]
    exact hSt.2.2.2.2 q hq

theorem s1CbzFall {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {V : Bytes}
    (x : Branch.CBZ.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : CertiFFI.Card.Walk.Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (cf : classifyForm w = some Branch.CBZ.form)
    (enc : Branch.CBZ.encode x = w)
    (hlow : (Table.destination pc x.imm19).toNat < 2 ^ 55)
    (hfall : IsZero (Branch.Compare.operand x.sf x.Rt.toNat (IsaWitness.Release.Export.KitL1.onGpr g)) = false)
    (hnext : pc + 4#64 = nextPC) :
    StepContract E 1 pc nextPC (atState s₀ g sp none V) (atState s₀ g sp none V) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  have rg := regGuardOf cur' hw nr
  have cg : CbzGuard s w' x :=
    { cf := cf, enc := enc, nr := rg.nr, av := rg.av, bt := rg.bt, sep := rg.sep,
      low := by simp only [Branch.Compare.target, Table.destination, atPC] at hlow ⊢; exact hlow }
  obtain ⟨t, _, _, cp⟩ := cbz cur'.ready cg
  have hop : Branch.Compare.operand x.sf x.Rt.toNat s.regs =
      Branch.Compare.operand x.sf x.Rt.toNat (IsaWitness.Release.Export.KitL1.onGpr g) := by
    unfold Branch.Compare.operand Branch.Compare.gprValue IsaWitness.Release.Export.KitL1.onGpr
    rw [hSt.2.1]
  have hp : t.regs._PC = nextPC := by
    have hpc := cp.pc
    rw [hop] at hpc
    simp [hfall, atPC, hnext] at hpc
    exact hpc
  obtain ⟨run, hAt'⟩ := Region.stepCbz good mem nextMem atPC cur' hw cp hp
  refine ⟨t, run, hAt', hSt.1.trans run.walk, ?_, ?_, trivial, ?_⟩
  · rw [cp.gpr, hSt.2.1]
  · rw [cp.sp, hSt.2.2.1]
  · intro q hq
    rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, cp.frame q]
    exact hSt.2.2.2.2 q hq

theorem agreeBank {A B : Regs} (k : Bank_BitVec_64)
    (h : B.bank_BitVec_64 k = A.bank_BitVec_64 k) :
    Agree [.bBitVec_64 k] A B := by
  intro l hl
  cases List.mem_singleton.mp hl
  show { B with bank_BitVec_64 := RegMap.set B.bank_BitVec_64 k (A.bank_BitVec_64 k) } = B
  rw [← h]
  have eq : RegMap.set B.bank_BitVec_64 k (B.bank_BitVec_64 k) = B.bank_BitVec_64 := by
    funext j; show (if j = k then _ else _) = _; split <;> simp_all
  rw [eq]

theorem regionRunSys {E : Env} {n : Nat} {s t : State} (h : Region.Run E n s t) :
    SysFrame s t := by
  intro l hl
  rcases List.mem_append.mp hl with hl | hl
  · exact h.agree l hl
  · rcases List.mem_cons.mp hl with rfl | hl
    · exact agreeBank (A := (seeReset s).regs) (B := (seeReset t).regs) .TPIDR_EL0
        h.extra.2.2.2.1 _ (List.mem_singleton.mpr rfl)
    · exact agreeBank (A := (seeReset s).regs) (B := (seeReset t).regs) .TPIDRRO_EL0
        h.extra.2.2.2.2 _ hl

/-- Return-site obligations for a region ending with `RET X30`. -/
structure RegionReturnSite (E : Env) (s₀ : State) : Prop where
  lr : E.ret = s₀.regs.gpr[30]
  aligned : E.ret.toNat % 4 = 0
  low : E.ret.toNat + 4 ≤ 2 ^ 55
  clear : ∀ j < 4, ¬ TagClosed E.writes (E.ret + BitVec.ofNat 64 j)

/-- Result of executing a region followed by `RET X30`. -/
structure RegionReturned (E : Env) (n : Nat) (s₀ t : State) : Prop where
  run : Region.Run E n s₀ t
  pc : t.regs._PC = E.ret
  el : t.regs.PSTATE.EL = 0#2
  bt : t.regs.PSTATE.BTYPE = 0#2
  quiet : QuietPend t.regs
  resumes : Resumes Rat fullInventory s₀ t

/-- Encoded AArch64 `RET X30`. -/
def bumpRetWord : BitVec 32 := 0xd65f03c0#32

theorem finishRetLR {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {n : Nat} {pc : BitVec 64} {s₀ s : State}
    {g : Vector (BitVec 64) 31} {sp : BitVec 64} {fl : Option (BitVec 4)} {V : Bytes}
    (mem : E.code pc bumpRetWord)
    (prev : Region.Run E n s₀ s)
    (hAt : Region.At E pc s)
    (hSt : atState s₀ g sp fl V s)
    (site : RegionReturnSite E s₀)
    (hlr : g[30] = E.ret) :
    ∃ t, RegionReturned E (n + 1) s₀ t ∧
      t.regs.gpr = g ∧ t.regs.SP_EL0 = sp ∧
      (∀ q : VA, Untagged q → el0ReadByte? (seeReset t) q = V q) := by
  obtain ⟨atPC, w', mem', cur⟩ := hAt
  have heq : w' = bumpRetWord := det pc w' bumpRetWord mem' mem
  subst heq
  have ck : ChecksFor (rebuildAvoid ++ fpLocs) bumpRetWord :=
    ⟨by decide +kernel, by decide +kernel⟩
  have av : FormAvoidsOkPL @scallPT userPcall fullInventory rebuildAvoid bumpRetWord :=
    ck.indirect (w := bumpRetWord) rfl
  have nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord bumpRetWord = true := by decide +kernel
  have cf : classifyForm bumpRetWord = some Branch.RET.form := by decide +kernel
  have enc : Branch.RET.encode ⟨30⟩ = bumpRetWord := by decide +kernel
  have ne : bumpRetWord.extractLsb' 12 20 ≠ 0b11010110100111110000#20 := by decide +kernel
  have lo := site.low
  have guard : RetGuard s bumpRetWord ⟨30⟩ :=
    ⟨cf, enc, nr, av, cur.bt, cur.sep, rfl, by rw [hSt.2.1, hlr]; omega⟩
  obtain ⟨t, _, _, r⟩ := CertiFFI.Card.Walk.ret cur.ready guard
  have hp : t.regs._PC = E.ret := by rw [r.pc, hSt.2.1, hlr]
  obtain ⟨c, acc, _, B⟩ := cur.ready.start
  have hin : InScope (seeReset s) (seeReset s).regs._PC acc c := by
    cases B.H.tr <;> assumption
  have cfg := hin.cfg
  have ag := next_agree B av r.cycle
  obtain ⟨_, h1, h2⟩ := Step.cycle_hops B av r.cycle
  have one : Region.Run E 1 s t :=
    Region.Run.ofStep good mem atPC cur r.cycle (.snoc (.snoc (.refl _) h1) h2)
      ag r.extra r.vec (ownWrites_of_noWrite (fun q _ => r.frame q))
      (fun _ => retClear cur.ready guard ne r.cycle)
  have run : Region.Run E (n + 1) s₀ t := prev.append one
  have hbt : t.regs.PSTATE.BTYPE = 0#2 := retClear cur.ready guard ne r.cycle
  have hq : QuietPend t.regs := by
    obtain ⟨_, hh, _⟩ := IsaWitness.Release.Export.CardJoinKit.host_of_rebuildAgree cfg ag
    have hreg : Register.HCR_EL2.get t.regs = Register.HCR_EL2.get s.regs := hh
    refine ⟨?_, by rw [hreg]; exact cur.ready.quiet.2⟩
    rcases IsaWitness.Release.Export.GicPendingMono.instrCycle_gicPendingMono r.cycle with hq | hq
    · exact hq
    · exact hq.trans cur.ready.quiet.1
  have hres : Resumes Rat fullInventory s₀ t := by
    refine ⟨IsaWitness.Release.Export.SvebM1b.next_btypeNext r.cycle, ?_⟩
    intro e0 e1 e2 e3 st code back
    rw [← site.lr] at code back
    have img := Step.CodeImg.keepK run.walk.keeps (fun j hj => by
      rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset]
      refine run.frame _ (IsaWitness.Release.Export.KitMem.Untagged.low (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt ?_)) (site.clear j hj)
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega) (Step.codeImg4 code back)
    have pt : (seeReset t).regs._PC = E.ret := hp
    have half : (seeReset t).regs._PC.getLsbD 55 = (seeReset s).regs._PC.getLsbD 55 := by
      change t.regs._PC.getLsbD 55 = s.regs._PC.getLsbD 55
      have hpcLow := good.low pc bumpRetWord mem
      rw [hp, atPC]
      have h1' : E.ret.getLsbD 55 = false := (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt (by omega)).low
      have h2' : pc.getLsbD 55 = false := (CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt (by omega)).low
      rw [h1', h2']
    have cfg' : cfgAt (seeReset t) (seeReset t).regs._PC = some c :=
      (cfgAt_of_agree ag _).trans
        ((SvebViewKeep.cfgAt_sameHalf (seeReset s) _ _ half).trans cfg)
    have bytes := img.codeAt (k := 0) (by decide)
    have desc := img.backed (k := 0) (by decide)
    simp only [BitVec.add_zero] at bytes desc
    have scope := SvebM1b.hcfg_next B av r.cycle (cur.small c cfg) half
      (by rw [pt] at cfg' ⊢; exact desc c cfg')
    obtain ⟨cls, l, d, f, k, retry, _, _⟩ := st
    have N : NextWordFacts fullInventory (seeReset t) e0 e1 e2 e3 :=
      ⟨scope, by rw [pt]; exact site.aligned, by rw [pt]; exact bytes, cls, l, d, f, k, retry⟩
    exact ⟨S3RebuildMem.s3RebuildFull B av r.cycle N, N⟩
  refine ⟨t, ⟨run, hp, r.cycle.2.2.2, hbt, hq, hres⟩,
    r.gpr.trans hSt.2.1, r.sp.trans hSt.2.2.1, ?_⟩
  intro q hq'
  rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, r.frame q, hSt.2.2.2.2 q hq']

/-! ### 2. Relocation parameters and 21-instruction fast-path listing -/

/-- Relocated instruction fields for `lean_alloc_small_object_core` in any linked
AArch64 binary. Every side condition is discharged in one line by `decide +kernel`
once concrete linker immediates are supplied. -/
structure BumpAllocReloc where
  bumpAdrp  : AddressRelative.Adrp.Fields
  bumpOff   : BitVec 12
  arenaAdrp : AddressRelative.Adrp.Fields
  arenaOff  : BitVec 12
  bumpRd    : (AddressRelative.Adrp.operands bumpAdrp).Rd = 5#5
  arenaRd   : (AddressRelative.Adrp.operands arenaAdrp).Rd = 1#5
  w1_cf  : classifyForm (AddressRelative.Adrp.data.encode bumpAdrp) = some AddressRelative.Adrp.form
  w1_ok  : wordContinuesOk (AddressRelative.Adrp.data.encode bumpAdrp) = true
  w1_nr  : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (AddressRelative.Adrp.data.encode bumpAdrp) = true
  w5_cf  : classifyForm (LdrImmU.encode ⟨1#1, bumpOff, 5#5, 4#5⟩) = some LdrImmU.form
  w5_ok  : wordContinuesOk (LdrImmU.encode ⟨1#1, bumpOff, 5#5, 4#5⟩) = true
  w5_nr  : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (LdrImmU.encode ⟨1#1, bumpOff, 5#5, 4#5⟩) = true
  w13_cf : classifyForm (AddressRelative.Adrp.data.encode arenaAdrp) = some AddressRelative.Adrp.form
  w13_ok : wordContinuesOk (AddressRelative.Adrp.data.encode arenaAdrp) = true
  w13_nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (AddressRelative.Adrp.data.encode arenaAdrp) = true
  w14_cf : classifyForm (AddSubImm.Add.data.encode ⟨1#1, 1#5, 1#5, arenaOff, 0#1⟩) =
             some AddSubImm.Add.form
  w14_ok : wordContinuesOk (AddSubImm.Add.data.encode ⟨1#1, 1#5, 1#5, arenaOff, 0#1⟩) = true
  w14_nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (AddSubImm.Add.data.encode ⟨1#1, 1#5, 1#5, arenaOff, 0#1⟩) = true
  w17_cf : classifyForm (StrImmU.encode ⟨1#1, bumpOff, 5#5, 2#5⟩) = some StrImmU.form
  w17_ok : wordContinuesOk (StrImmU.encode ⟨1#1, bumpOff, 5#5, 2#5⟩) = true
  w17_nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (StrImmU.encode ⟨1#1, bumpOff, 5#5, 2#5⟩) = true

theorem exampleReloc_ok :
    ([AddressRelative.Adrp.data.encode ⟨0#2, 0#19, 5#5⟩,
      LdrImmU.encode ⟨1#1, 0#12, 5#5, 4#5⟩,
      AddressRelative.Adrp.data.encode ⟨0#2, 0#19, 1#5⟩,
      AddSubImm.Add.data.encode ⟨1#1, 1#5, 1#5, 0#12, 0#1⟩,
      StrImmU.encode ⟨1#1, 0#12, 5#5, 2#5⟩] : List (BitVec 32)).all
      (fun w => wordContinuesOk w && IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w) = true := by
  decide +kernel

/-- Concrete non-vacuity witness using the unlinked `.o` zero-immediate encodings. -/
def exampleBumpAllocReloc : BumpAllocReloc where
  bumpAdrp  := ⟨0#2, 0#19, 5#5⟩
  bumpOff   := 0#12
  arenaAdrp := ⟨0#2, 0#19, 1#5⟩
  arenaOff  := 0#12
  bumpRd  := by decide
  arenaRd := by decide
  w1_cf   := by decide +kernel
  w1_ok   := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp exampleReloc_ok _ (by simp))).1
  w1_nr   := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp exampleReloc_ok _ (by simp))).2
  w5_cf   := by decide +kernel
  w5_ok   := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp exampleReloc_ok _ (by simp))).1
  w5_nr   := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp exampleReloc_ok _ (by simp))).2
  w13_cf  := by decide +kernel
  w13_ok  := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp exampleReloc_ok _ (by simp))).1
  w13_nr  := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp exampleReloc_ok _ (by simp))).2
  w14_cf  := by decide +kernel
  w14_ok  := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp exampleReloc_ok _ (by simp))).1
  w14_nr  := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp exampleReloc_ok _ (by simp))).2
  w17_cf  := by decide +kernel
  w17_ok  := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp exampleReloc_ok _ (by simp))).1
  w17_nr  := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp exampleReloc_ok _ (by simp))).2

/-- The 21 fast-path AArch64 instruction words of `lean_alloc_small_object_core`
(indices `0..20`). -/
def bumpAllocWord (rel : BumpAllocReloc) : Nat → BitVec 32
  | 0  => 0x340002a0#32
  | 1  => AddressRelative.Adrp.data.encode rel.bumpAdrp
  | 2  => 0x2a0003e2#32
  | 3  => 0x91003c42#32
  | 4  => 0x2a0003e3#32
  | 5  => LdrImmU.encode ⟨1#1, rel.bumpOff, 5#5, 4#5⟩
  | 6  => 0x927cec42#32
  | 7  => 0xf150009f#32
  | 8  => 0x540001a8#32
  | 9  => 0xd2a00800#32
  | 10 => 0xcb040000#32
  | 11 => 0xeb02001f#32
  | 12 => 0x54000123#32
  | 13 => AddressRelative.Adrp.data.encode rel.arenaAdrp
  | 14 => AddSubImm.Add.data.encode ⟨1#1, 1#5, 1#5, rel.arenaOff, 0#1⟩
  | 15 => 0x8b040042#32
  | 16 => 0x8b010080#32
  | 17 => StrImmU.encode ⟨1#1, rel.bumpOff, 5#5, 2#5⟩
  | 18 => 0xd3603c63#32
  | 19 => 0xf9000003#32
  | 20 => bumpRetWord
  | _  => 0#32

def bumpAllocPC (entry : VA) (i : Nat) : VA :=
  entry + BitVec.ofNat 64 (4 * i)

def bumpAllocCode (rel : BumpAllocReloc) (entry : VA) : Text :=
  fun p w => ∃ i < 21, p = bumpAllocPC entry i ∧ w = bumpAllocWord rel i

def bumpAllocRegion (entry : VA) : VA → Prop :=
  fun pc => ∃ i < 21, pc = bumpAllocPC entry i

/-- Exact 16-byte write footprint: `[bumpAddr, bumpAddr+8) ∪ [va, va+8)`. -/
def bumpAllocFoot (bumpAddr va : VA) : VA → Prop :=
  fun q =>
    (∃ j < 8, q = bumpAddr + BitVec.ofNat 64 j) ∨
    (∃ j < 8, q = va + BitVec.ofNat 64 j)

/-- Little-endian byte `j` of a 64-bit word `v`. -/
def leByte64 (v : BitVec 64) (j : Nat) : BitVec 8 :=
  v.extractLsb' (8 * j) 8

/-- Post-call memory view after writing `newBump` at `bumpAddr` and `hdr` at `va`. -/
def bumpAllocMem (V : Bytes) (bumpAddr va newBump hdr : BitVec 64) : Bytes :=
  patch (patch V bumpAddr 8 (leByte64 newBump)) va 8 (leByte64 hdr)

/-- Resolved page address of `signer_bump` from `entry` and `rel`. -/
def bumpPageAddr (rel : BumpAllocReloc) (entry : VA) : VA :=
  IsaWitness.Release.Export.KitL1.addrRelU true (AddressRelative.Adrp.operands rel.bumpAdrp)
    (snapRegs (bumpAllocPC entry 1) (Vector.replicate 31 0#64) 0#64 0#4)

/-- Resolved VA of `signer_bump`. -/
def bumpVarAddr (rel : BumpAllocReloc) (entry : VA) : VA :=
  bumpPageAddr rel entry + LdrImmU.offset ⟨1#1, rel.bumpOff, 5#5, 4#5⟩

/-- Resolved page address of `signer_arena` from `entry` and `rel`. -/
def arenaPageAddr (rel : BumpAllocReloc) (entry : VA) : VA :=
  IsaWitness.Release.Export.KitL1.addrRelU true (AddressRelative.Adrp.operands rel.arenaAdrp)
    (snapRegs (bumpAllocPC entry 13) (Vector.replicate 31 0#64) 0#64 0#4)

/-- Resolved base VA of `signer_arena`. -/
def arenaBaseAddr (rel : BumpAllocReloc) (entry : VA) : VA :=
  arenaPageAddr rel entry + rel.arenaOff.zeroExtend 64

def bumpAllocEnv (rel : BumpAllocReloc) (entry cur ret : VA) : Region.Env where
  code   := bumpAllocCode rel entry
  region := bumpAllocRegion entry
  writes := bumpAllocFoot (bumpVarAddr rel entry) (arenaBaseAddr rel entry + cur)
  ret    := ret

/-! ### 3. Fixed-word decode certificates and pure BitVec simplifications -/

def fixedWordSpecs : List (Nat × BitVec 32 × IsaWitness.Std.Form) :=
  [ (0,  0x340002a0#32, Branch.CBZ.form),
    (2,  0x2a0003e2#32, LogicalShift.Orr.form),
    (3,  0x91003c42#32, AddSubImm.Add.form),
    (4,  0x2a0003e3#32, LogicalShift.Orr.form),
    (6,  0x927cec42#32, LogicalImm.And.form),
    (7,  0xf150009f#32, AddSubImm.Subs.form),
    (8,  0x540001a8#32, Branch.BCond.form),
    (9,  0xd2a00800#32, MoveWide.Movz.form),
    (10, 0xcb040000#32, AddSubShift.Sub.form),
    (11, 0xeb02001f#32, AddSubShift.Subs.form),
    (12, 0x54000123#32, Branch.BCond.form),
    (15, 0x8b040042#32, AddSubShift.Add.form),
    (16, 0x8b010080#32, AddSubShift.Add.form),
    (18, 0xd3603c63#32, Bitfield.Ubfm.form),
    (19, 0xf9000003#32, StrImmU.form) ]

theorem fixedSpecs_ok :
    fixedWordSpecs.all (fun p =>
      wordContinuesOk p.2.1 &&
      IsaWitness.Release.Export.CardNoRetry.NonRaiserWord p.2.1 &&
      (classifyForm p.2.1 == some p.2.2)) = true := by
  decide +kernel

theorem fixed_cont (i : Nat) (w : BitVec 32)
    (f : IsaWitness.Std.Form) (hmem : (i, w, f) ∈ fixedWordSpecs) : CertiFFI.Card.Walk.Continues w := by
  have h := List.all_eq_true.mp fixedSpecs_ok (i, w, f) hmem
  simp only [Bool.and_eq_true] at h
  exact continues_of_ok h.1.1

theorem fixed_nr (i : Nat) (w : BitVec 32)
    (f : IsaWitness.Std.Form) (hmem : (i, w, f) ∈ fixedWordSpecs) : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true := by
  have h := List.all_eq_true.mp fixedSpecs_ok (i, w, f) hmem
  simp only [Bool.and_eq_true] at h
  exact h.1.2

theorem fixed_cf (i : Nat) (w : BitVec 32)
    (f : IsaWitness.Std.Form) (hmem : (i, w, f) ∈ fixedWordSpecs) : classifyForm w = some f := by
  have h := List.all_eq_true.mp fixedSpecs_ok (i, w, f) hmem
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

theorem bumpAlloc_fixed_ok :
    ([0, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 15, 16, 18, 19] : List Nat).all
      (fun i => wordContinuesOk (bumpAllocWord exampleBumpAllocReloc i) &&
                IsaWitness.Release.Export.CardNoRetry.NonRaiserWord (bumpAllocWord exampleBumpAllocReloc i)) = true := by
  have h := List.all_eq_true.mp fixedSpecs_ok
  simp only [List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false]
  rintro i (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact (Bool.and_eq_true _ _ |>.mp (h (0, 0x340002a0#32, Branch.CBZ.form) (by decide))).1
  · exact (Bool.and_eq_true _ _ |>.mp (h (2, 0x2a0003e2#32, LogicalShift.Orr.form) (by decide))).1
  · exact (Bool.and_eq_true _ _ |>.mp (h (3, 0x91003c42#32, AddSubImm.Add.form) (by decide))).1
  · exact (Bool.and_eq_true _ _ |>.mp (h (4, 0x2a0003e3#32, LogicalShift.Orr.form) (by decide))).1
  · exact (Bool.and_eq_true _ _ |>.mp (h (6, 0x927cec42#32, LogicalImm.And.form) (by decide))).1
  · exact (Bool.and_eq_true _ _ |>.mp (h (7, 0xf150009f#32, AddSubImm.Subs.form) (by decide))).1
  · exact (Bool.and_eq_true _ _ |>.mp (h (8, 0x540001a8#32, Branch.BCond.form) (by decide))).1
  · exact (Bool.and_eq_true _ _ |>.mp (h (9, 0xd2a00800#32, MoveWide.Movz.form) (by decide))).1
  · exact (Bool.and_eq_true _ _ |>.mp (h (10, 0xcb040000#32, AddSubShift.Sub.form) (by decide))).1
  · exact (Bool.and_eq_true _ _ |>.mp (h (11, 0xeb02001f#32, AddSubShift.Subs.form) (by decide))).1
  · exact (Bool.and_eq_true _ _ |>.mp (h (12, 0x54000123#32, Branch.BCond.form) (by decide))).1
  · exact (Bool.and_eq_true _ _ |>.mp (h (15, 0x8b040042#32, AddSubShift.Add.form) (by decide))).1
  · exact (Bool.and_eq_true _ _ |>.mp (h (16, 0x8b010080#32, AddSubShift.Add.form) (by decide))).1
  · exact (Bool.and_eq_true _ _ |>.mp (h (18, 0xd3603c63#32, Bitfield.Ubfm.form) (by decide))).1
  · exact (Bool.and_eq_true _ _ |>.mp (h (19, 0xf9000003#32, StrImmU.form) (by decide))).1

theorem w0_cf : classifyForm 0x340002a0#32 = some Branch.CBZ.form := fixed_cf 0 _ _ (by decide)
theorem w0_enc : Branch.CBZ.encode ⟨0#1, 21#19, 0#5⟩ = 0x340002a0#32 := by decide
theorem w2_cf : classifyForm 0x2a0003e2#32 = some LogicalShift.Orr.form := fixed_cf 2 _ _ (by decide)
theorem w2_enc : LogicalShift.Orr.data.encode ⟨0#1, 0#2, 0#5, 0#6, 31#5, 2#5⟩ = 0x2a0003e2#32 := by decide
theorem w2_ok : LogicalShift.bad (LogicalShift.Orr.operands ⟨0#1, 0#2, 0#5, 0#6, 31#5, 2#5⟩) = false := by decide
theorem w3_cf : classifyForm 0x91003c42#32 = some AddSubImm.Add.form := fixed_cf 3 _ _ (by decide)
theorem w3_enc : AddSubImm.Add.data.encode ⟨1#1, 2#5, 2#5, 15#12, 0#1⟩ = 0x91003c42#32 := by decide
theorem w4_cf : classifyForm 0x2a0003e3#32 = some LogicalShift.Orr.form := fixed_cf 4 _ _ (by decide)
theorem w4_enc : LogicalShift.Orr.data.encode ⟨0#1, 0#2, 0#5, 0#6, 31#5, 3#5⟩ = 0x2a0003e3#32 := by decide
theorem w4_ok : LogicalShift.bad (LogicalShift.Orr.operands ⟨0#1, 0#2, 0#5, 0#6, 31#5, 3#5⟩) = false := by decide
theorem w6_cf : classifyForm 0x927cec42#32 = some LogicalImm.And.form := fixed_cf 6 _ _ (by decide)
theorem w6_enc : LogicalImm.And.data.encode ⟨1#1, 1#1, 60#6, 59#6, 2#5, 2#5⟩ = 0x927cec42#32 := by decide
theorem w6_nr : LogicalImm.rejectsBeforeBti ⟨1#1, 1#1, 60#6, 59#6, 2#5, 2#5⟩ = false := by decide +kernel
theorem w6_ww : LogicalImm.wrongWidth ⟨1#1, 1#1, 60#6, 59#6, 2#5, 2#5⟩ = false := by decide +kernel
theorem w6_hm : (LogicalImm.masks ⟨1#1, 1#1, 60#6, 59#6, 2#5, 2#5⟩).isSome = true := by decide +kernel
theorem w7_cf : classifyForm 0xf150009f#32 = some AddSubImm.Subs.form := fixed_cf 7 _ _ (by decide)
theorem w7_enc : AddSubImm.Subs.data.encode ⟨1#1, 31#5, 4#5, 1024#12, 1#1⟩ = 0xf150009f#32 := by decide
theorem w8_cf : classifyForm 0x540001a8#32 = some Branch.BCond.form := fixed_cf 8 _ _ (by decide)
theorem w8_enc : Branch.BCond.encode ⟨13#19, 8#4⟩ = 0x540001a8#32 := by decide
theorem w9_cf : classifyForm 0xd2a00800#32 = some MoveWide.Movz.form := fixed_cf 9 _ _ (by decide)
theorem w9_enc : MoveWide.Movz.data.encode ⟨1#1, 1#2, 64#16, 0#5⟩ = 0xd2a00800#32 := by decide
theorem w9_ok : MoveWide.bad ⟨1#1, 1#2, 64#16, 0#5⟩ = false := by decide
theorem w10_cf : classifyForm 0xcb040000#32 = some AddSubShift.Sub.form := fixed_cf 10 _ _ (by decide)
theorem w10_enc : AddSubShift.Sub.data.encode ⟨1#1, 0#2, 4#5, 0#6, 0#5, 0#5⟩ = 0xcb040000#32 := by decide
theorem w10_ok : AddSubShift.bad ⟨1#1, 0#2, 4#5, 0#6, 0#5, 0#5⟩ = false := by decide
theorem w11_cf : classifyForm 0xeb02001f#32 = some AddSubShift.Subs.form := fixed_cf 11 _ _ (by decide)
theorem w11_enc : AddSubShift.Subs.data.encode ⟨1#1, 0#2, 2#5, 0#6, 0#5, 31#5⟩ = 0xeb02001f#32 := by decide
theorem w11_ok : AddSubShift.bad ⟨1#1, 0#2, 2#5, 0#6, 0#5, 31#5⟩ = false := by decide
theorem w12_cf : classifyForm 0x54000123#32 = some Branch.BCond.form := fixed_cf 12 _ _ (by decide)
theorem w12_enc : Branch.BCond.encode ⟨9#19, 3#4⟩ = 0x54000123#32 := by decide
theorem w15_cf : classifyForm 0x8b040042#32 = some AddSubShift.Add.form := fixed_cf 15 _ _ (by decide)
theorem w15_enc : AddSubShift.Add.data.encode ⟨1#1, 0#2, 4#5, 0#6, 2#5, 2#5⟩ = 0x8b040042#32 := by decide
theorem w15_ok : AddSubShift.bad ⟨1#1, 0#2, 4#5, 0#6, 2#5, 2#5⟩ = false := by decide
theorem w16_cf : classifyForm 0x8b010080#32 = some AddSubShift.Add.form := fixed_cf 16 _ _ (by decide)
theorem w16_enc : AddSubShift.Add.data.encode ⟨1#1, 0#2, 1#5, 0#6, 4#5, 0#5⟩ = 0x8b010080#32 := by decide
theorem w16_ok : AddSubShift.bad ⟨1#1, 0#2, 1#5, 0#6, 4#5, 0#5⟩ = false := by decide
theorem w18_cf : classifyForm 0xd3603c63#32 = some Bitfield.Ubfm.form := fixed_cf 18 _ _ (by decide)
theorem w18_enc : Bitfield.Ubfm.data.encode ⟨1#1, 1#1, 32#6, 15#6, 3#5, 3#5⟩ = 0xd3603c63#32 := by decide
theorem w18_nr : Bitfield.rejectsBeforeBti ⟨1#1, 1#1, 32#6, 15#6, 3#5, 3#5⟩ = false := by decide +kernel
theorem w18_wf : Bitfield.wrongFields ⟨1#1, 1#1, 32#6, 15#6, 3#5, 3#5⟩ = false := by decide +kernel
theorem w18_hm : (Bitfield.masks ⟨1#1, 1#1, 32#6, 15#6, 3#5, 3#5⟩).isSome = true := by decide +kernel
theorem w19_cf : classifyForm 0xf9000003#32 = some StrImmU.form := fixed_cf 19 _ _ (by decide)
theorem w19_enc : StrImmU.encode ⟨1#1, 0#12, 0#5, 3#5⟩ = 0xf9000003#32 := by decide

theorem bumpAllocCode_det (rel : BumpAllocReloc) (entry : VA)
    (hlow : entry.toNat + 84 < 2 ^ 55) :
    CodeDet (bumpAllocCode rel entry) := by
  intro p w₁ w₂ ⟨i, hi, hp₁, hw₁⟩ ⟨j, hj, hp₂, hw₂⟩
  have hij : i = j := by
    have heq : bumpAllocPC entry i = bumpAllocPC entry j := hp₁.symm.trans hp₂
    simp only [bumpAllocPC] at heq
    have hnat := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
    have h2 : (entry.toNat + 4 * i) % 2 ^ 64 = entry.toNat + 4 * i :=
      Nat.mod_eq_of_lt (by omega)
    have h3 : (entry.toNat + 4 * j) % 2 ^ 64 = entry.toNat + 4 * j :=
      Nat.mod_eq_of_lt (by omega)
    have h4 : (4 * i) % 2 ^ 64 = 4 * i := Nat.mod_eq_of_lt (by omega)
    have h5 : (4 * j) % 2 ^ 64 = 4 * j := Nat.mod_eq_of_lt (by omega)
    rw [h4, h5, h2, h3] at hnat
    omega
  subst hij
  exact hw₁.trans hw₂.symm

theorem addrRelU_indep (o : AddressRelative.Operands) (pc : BitVec 64)
    (g₁ g₂ : Vector (BitVec 64) 31) (sp₁ sp₂ : BitVec 64) :
    IsaWitness.Release.Export.KitL1.addrRelU true o (snapRegs pc g₁ sp₁ 0#4) =
      IsaWitness.Release.Export.KitL1.addrRelU true o (snapRegs pc g₂ sp₂ 0#4) :=
  rfl

theorem cbz_w0_fall (g : Vector (BitVec 64) 31)
    (hw0 : g[0].extractLsb' 0 32 ≠ 0#32) :
    IsZero (Branch.Compare.operand 0#1 0 (IsaWitness.Release.Export.KitL1.onGpr g)) = false := by
  change (g[0].setWidth 32 == 0#32) = false
  exact beq_false_of_ne (by simpa [BitVec.extractLsb'] using hw0)

theorem orr_wzr_w0_val (g : Vector (BitVec 64) 31) (rd : BitVec 5) :
    (LogicalShift.result .LogicalOp_ORR false
      (LogicalShift.Orr.operands ⟨0#1, 0#2, 0#5, 0#6, 31#5, rd⟩) (IsaWitness.Release.Export.KitL1.onGpr g)).1 =
      (g[0].extractLsb' 0 32).zeroExtend 64 := by
  have h := copyW g 0#5 rd (by decide)
  simpa [BitVec.extractLsb', BitVec.setWidth_eq] using h

theorem addImm_gpr_val (pc : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (rn rd : BitVec 5) (imm : BitVec 12) (hrn : rn.toNat < 31) :
    (IsaWitness.Release.Export.KitL1.addSubImmU false ⟨1#1, rd, rn, imm, 0#1⟩ (snapRegs pc g sp 0#4)).1 =
      g[rn.toNat] + imm.zeroExtend 64 := by
  unfold IsaWitness.Release.Export.KitL1.addSubImmU
  simp only [↓reduceIte, IsaWitness.Release.Export.KitL1.awc_add64, IsaWitness.Release.Export.KitL1.op64U, AddSubImm.immOf, snapRegs,
    hrn, ↓reduceDIte, Sail.BitVec.zeroExtend]
  rfl

theorem andImm_masks_fst :
    (((LogicalImm.masks ⟨1#1, 1#1, 60#6, 59#6, 2#5, 2#5⟩).get w6_hm).1 : BitVec 64) =
      0xfffffffffffffff0#64 := by
  have h : BitVec.setWidth 64 ((LogicalImm.masks ⟨1#1, 1#1, 60#6, 59#6, 2#5, 2#5⟩).get w6_hm).1 =
      0xfffffffffffffff0#64 := by decide +kernel
  exact (BitVec.setWidth_eq (x := (((LogicalImm.masks ⟨1#1, 1#1, 60#6, 59#6, 2#5, 2#5⟩).get w6_hm).1 : BitVec 64))).symm.trans h

theorem andImm_x2_neg16_val (g : Vector (BitVec 64) 31) :
    Sail.BitVec.zeroExtend
      (IsaWitness.Release.Export.KitL1.logicalImmG .LogicalOp_AND 2#5
        ((LogicalImm.masks ⟨1#1, 1#1, 60#6, 59#6, 2#5, 2#5⟩).get w6_hm).1 g) 64 =
      g[2] &&& 0xfffffffffffffff0#64 := by
  rw [andImm_masks_fst]
  exact maskX g 2#5 0xfffffffffffffff0#64 (by decide)

theorem condHolds_bhi_of_zc (fl : BitVec 4)
    (h : Sail.BitVec.extractLsb fl 2 2 = 1#1 ∨ Sail.BitVec.extractLsb fl 1 1 = 0#1) :
    condHolds 8#4 fl = false := by
  unfold condHolds IsaWitness.Release.Export.KitL1.holdsU
  simp only [snapRegs]
  rw [IsaWitness.Release.Export.KitL1.holds_nzcv]
  rcases h with hz | hc
  · rw [hz]
    rcases IsaWitness.Release.Export.Walk.Lower.bit1 (Sail.BitVec.extractLsb fl 3 3) with hn | hn <;>
    rcases IsaWitness.Release.Export.Walk.Lower.bit1 (Sail.BitVec.extractLsb fl 1 1) with hc' | hc' <;>
    rcases IsaWitness.Release.Export.Walk.Lower.bit1 (Sail.BitVec.extractLsb fl 0 0) with hv | hv <;>
      rw [hn, hc', hv] <;> decide
  · rw [hc]
    rcases IsaWitness.Release.Export.Walk.Lower.bit1 (Sail.BitVec.extractLsb fl 3 3) with hn | hn <;>
    rcases IsaWitness.Release.Export.Walk.Lower.bit1 (Sail.BitVec.extractLsb fl 2 2) with hz' | hz' <;>
    rcases IsaWitness.Release.Export.Walk.Lower.bit1 (Sail.BitVec.extractLsb fl 0 0) with hv | hv <;>
      rw [hn, hz', hv] <;> decide

theorem condHolds_bcc_of_c (fl : BitVec 4)
    (h : Sail.BitVec.extractLsb fl 1 1 = 1#1) :
    condHolds 3#4 fl = false := by
  unfold condHolds IsaWitness.Release.Export.KitL1.holdsU
  simp only [snapRegs]
  rw [IsaWitness.Release.Export.KitL1.holds_nzcv, h]
  rcases IsaWitness.Release.Export.Walk.Lower.bit1 (Sail.BitVec.extractLsb fl 3 3) with hn | hn <;>
  rcases IsaWitness.Release.Export.Walk.Lower.bit1 (Sail.BitVec.extractLsb fl 2 2) with hz | hz <;>
  rcases IsaWitness.Release.Export.Walk.Lower.bit1 (Sail.BitVec.extractLsb fl 0 0) with hv | hv <;>
    rw [hn, hz, hv] <;> decide

theorem condHolds_bhi_of_le (x y : BitVec 64) (hle : x.toNat ≤ y.toNat) :
    condHolds 8#4 (AddWithCarry x (~~~y) 1#1).2 = false := by
  apply condHolds_bhi_of_zc
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact Or.inr (IsaWitness.Release.Export.Walk.Lower.subs x y hlt).2
  · have hxy : x = y := BitVec.eq_of_toNat_eq heq
    subst hxy
    exact Or.inl (IsaWitness.Release.Export.Walk.Lower.subsSame x)

theorem condHolds_bcc_of_ge (x y : BitVec 64) (hge : y.toNat ≤ x.toNat) :
    condHolds 3#4 (AddWithCarry x (~~~y) 1#1).2 = false := by
  apply condHolds_bcc_of_c
  rcases Nat.lt_or_eq_of_le hge with hlt | heq
  · exact (IsaWitness.Release.Export.Walk.Lower.subsHigher x y hlt).2
  · have hxy : y = x := BitVec.eq_of_toNat_eq heq
    subst hxy
    rw [IsaWitness.ModelIface.KitL1BitsM.awc64_snd, IsaWitness.Release.Export.Walk.Lower.flagC]
    have e : ¬ ((y + ~~~y + (1#1).setWidth 64).toNat : Int) =
        (y.toNat : Int) + (~~~y).toNat + (1#1).toNat := by
      have hy := y.isLt
      simp only [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    rw [ite_eq_right e]

theorem subsImm_bhi_false (pc : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (hcur : g[4].toNat ≤ BumpArena.defaultCap) :
    condHolds 8#4 (IsaWitness.Release.Export.KitL1.addSubImmU true ⟨1#1, 31#5, 4#5, 1024#12, 1#1⟩
      (snapRegs pc g sp 0#4)).2 = false := by
  have h : (IsaWitness.Release.Export.KitL1.addSubImmU true ⟨1#1, 31#5, 4#5, 1024#12, 1#1⟩
      (snapRegs pc g sp 0#4)).2 = (AddWithCarry g[4] (~~~arenaSizeBV) 1#1).2 := by
    rfl
  rw [h]
  exact condHolds_bhi_of_le g[4] arenaSizeBV hcur

theorem movz_4m_val (g : Vector (BitVec 64) 31) :
    IsaWitness.Release.Export.KitL1.moveWideG .MoveWideOp_Z ⟨1#1, 1#2, 64#16, 0#5⟩ g = arenaSizeBV := by
  unfold IsaWitness.Release.Export.KitL1.moveWideG MoveWide.moveResult
  simp only [show (ArmFull.MoveWideOp.MoveWideOp_Z == ArmFull.MoveWideOp.MoveWideOp_N) = false by decide,
    show (ArmFull.MoveWideOp.MoveWideOp_Z == ArmFull.MoveWideOp.MoveWideOp_K) = false by decide,
    Bool.false_eq_true, ↓reduceIte]
  decide

theorem subShift_x0_x4_val (g : Vector (BitVec 64) 31) :
    (AddSubShift.result false true ⟨1#1, 0#2, 4#5, 0#6, 0#5, 0#5⟩ (IsaWitness.Release.Export.KitL1.onGpr g)).1 =
      g[0] - g[4] := by
  change (AddWithCarry g[0] (AddSubImm.opnd2 true (g[4] <<< (0 : Nat))) (AddSubImm.cin true)).1 = _
  rw [BitVec.shiftLeft_zero, IsaWitness.Release.Export.KitL1.awc_sub64]

theorem subsShift_bcc_false (g : Vector (BitVec 64) 31)
    (hfit : g[2].toNat ≤ g[0].toNat) :
    condHolds 3#4 (AddSubShift.result true true ⟨1#1, 0#2, 2#5, 0#6, 0#5, 31#5⟩
      (IsaWitness.Release.Export.KitL1.onGpr g)).2 = false := by
  have h : (AddSubShift.result true true ⟨1#1, 0#2, 2#5, 0#6, 0#5, 31#5⟩
      (IsaWitness.Release.Export.KitL1.onGpr g)).2 = (AddWithCarry g[0] (~~~g[2]) 1#1).2 := by
    change (AddWithCarry g[0] (~~~(g[2] <<< (0 : Nat))) 1#1).2 = _
    rw [BitVec.shiftLeft_zero]
  rw [h]
  exact condHolds_bcc_of_ge g[0] g[2] hfit

theorem ubfm_masks_fst :
    (((Bitfield.masks ⟨1#1, 1#1, 32#6, 15#6, 3#5, 3#5⟩).get w18_hm).1 : BitVec 64) =
      0x0000ffff00000000#64 := by
  have h : BitVec.setWidth 64 ((Bitfield.masks ⟨1#1, 1#1, 32#6, 15#6, 3#5, 3#5⟩).get w18_hm).1 =
      0x0000ffff00000000#64 := by decide +kernel
  exact (BitVec.setWidth_eq (x := (((Bitfield.masks ⟨1#1, 1#1, 32#6, 15#6, 3#5, 3#5⟩).get w18_hm).1 : BitVec 64))).symm.trans h

theorem ubfm_masks_snd :
    (((Bitfield.masks ⟨1#1, 1#1, 32#6, 15#6, 3#5, 3#5⟩).get w18_hm).2 : BitVec 64) =
      0x0000ffffffffffff#64 := by
  have h : BitVec.setWidth 64 ((Bitfield.masks ⟨1#1, 1#1, 32#6, 15#6, 3#5, 3#5⟩).get w18_hm).2 =
      0x0000ffffffffffff#64 := by decide +kernel
  exact (BitVec.setWidth_eq (x := (((Bitfield.masks ⟨1#1, 1#1, 32#6, 15#6, 3#5, 3#5⟩).get w18_hm).2 : BitVec 64))).symm.trans h

theorem ror32_header (w0 : BitVec 32) :
    (ArmFull.Functions.ROR (w0.zeroExtend 64) 32 &&& 0x0000ffff00000000#64) &&& 0x0000ffffffffffff#64 =
      BumpArena.leanHeaderWord w0 := by
  have hror : ArmFull.Functions.ROR (w0.zeroExtend 64) 32 =
      (w0.zeroExtend 64 >>> 32 ||| w0.zeroExtend 64 <<< 32) := by
    unfold ArmFull.Functions.ROR
    have h0 : ((32 : Nat) == 0) = false := rfl
    simp only [h0, Bool.false_eq_true, ↓reduceIte, Sail.BitVec.length, Sail.BitVec.castWidth]
    have hmod : (32 : Nat).mod 64 = 32 := rfl
    rw [hmod]
    rfl
  rw [hror]
  unfold BumpArena.leanHeaderWord
  have hzr : w0.zeroExtend 64 >>> 32 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    have hw := w0.isLt
    simp [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth]
    omega
  rw [hzr, BitVec.zero_or, BitVec.and_assoc]
  have hm : (0x0000ffff00000000#64 &&& 0x0000ffffffffffff#64) = (0xffff#64 <<< 32) := by decide
  rw [hm, ← BitVec.shiftLeft_and_distrib]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have hw := w0.isLt
  have h16 : (w0.toNat &&& 65535) = w0.toNat % 65536 := by
    have := Nat.and_two_pow_sub_one_eq_mod w0.toNat 16
    simpa using this
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), h16]
  omega

theorem ubfm_header_val (g : Vector (BitVec 64) 31) (w0 : BitVec 32)
    (hg3 : g[3] = w0.zeroExtend 64) :
    IsaWitness.Release.Export.KitL1.bitfieldG false true ⟨1#1, 1#1, 32#6, 15#6, 3#5, 3#5⟩
      ((Bitfield.masks ⟨1#1, 1#1, 32#6, 15#6, 3#5, 3#5⟩).get w18_hm).1
      ((Bitfield.masks ⟨1#1, 1#1, 32#6, 15#6, 3#5, 3#5⟩).get w18_hm).2 g =
      BumpArena.leanHeaderWord w0 := by
  have hop : IsaWitness.Release.Export.KitL1.operandG 64 3#5 g = w0.zeroExtend 64 := by
    unfold IsaWitness.Release.Export.KitL1.operandG LogicalImm.operand AddSubShift.rd64 IsaWitness.Release.Export.KitL1.onGpr
    simp [hg3]
  have h1 : Bitfield.result false true (w0.zeroExtend 64) (w0.zeroExtend 64)
      32 15 0x0000ffff00000000#64 0x0000ffffffffffff#64 = BumpArena.leanHeaderWord w0 := by
    unfold Bitfield.result
    dsimp only
    simp only [↓reduceIte, Bool.false_eq_true]
    have hz : (0 : BitVec 64) = 0#64 := rfl
    rw [hz, BitVec.zero_and, BitVec.zero_or, BitVec.zero_and, BitVec.zero_or]
    exact ror32_header w0
  unfold IsaWitness.Release.Export.KitL1.bitfieldG
  rw [ubfm_masks_fst, ubfm_masks_snd]
  have h2 : BitVec.setWidth 64
      (Bitfield.result false true (IsaWitness.Release.Export.KitL1.operandG 64 3#5 g) (IsaWitness.Release.Export.KitL1.operandG 64 3#5 g)
        32 15 0x0000ffff00000000#64 0x0000ffffffffffff#64) = BumpArena.leanHeaderWord w0 := by
    rw [BitVec.setWidth_eq, hop]
    exact h1
  exact h2

/-! ### 4. Exact 20-step fast-path body (`0..19`) -/

/-- Exact post-call register file after the 21-instruction fast path. -/
def bumpAllocPostGpr (rel : BumpAllocReloc) (entry cur : VA) (g0 : Vector (BitVec 64) 31) :
    Vector (BitVec 64) 31 :=
  let w0 := g0[0].extractLsb' 0 32
  let w0_64 := w0.zeroExtend 64
  let alignedSz := (w0_64 + 15#64) &&& 0xfffffffffffffff0#64
  let g1 := g0.setIfInBounds 5 (bumpPageAddr rel entry)
  let g2 := g1.setIfInBounds 2 w0_64
  let g3 := g2.setIfInBounds 2 (w0_64 + 15#64)
  let g4 := g3.setIfInBounds 3 w0_64
  let g5 := g4.setIfInBounds 4 cur
  let g6 := g5.setIfInBounds 2 alignedSz
  let g9 := g6.setIfInBounds 0 arenaSizeBV
  let g10 := g9.setIfInBounds 0 (arenaSizeBV - cur)
  let g13 := g10.setIfInBounds 1 (arenaPageAddr rel entry)
  let g14 := g13.setIfInBounds 1 (arenaBaseAddr rel entry)
  let g15 := g14.setIfInBounds 2 (alignedSz + cur)
  let g16 := g15.setIfInBounds 0 (cur + arenaBaseAddr rel entry)
  g16.setIfInBounds 3 (BumpArena.leanHeaderWord w0)

theorem bumpAllocPostGpr_x0 (rel : BumpAllocReloc) (entry cur : VA) (g0 : Vector (BitVec 64) 31) :
    (bumpAllocPostGpr rel entry cur g0)[0] = arenaBaseAddr rel entry + cur := by
  simp only [bumpAllocPostGpr, Vector.getElem_setIfInBounds]
  exact BitVec.add_comm cur (arenaBaseAddr rel entry)

theorem bumpAllocPostGpr_kept (rel : BumpAllocReloc) (entry cur : VA) (g0 : Vector (BitVec 64) 31)
    (i : Nat) (hi : i < 31) (h6 : 6 ≤ i) :
    (bumpAllocPostGpr rel entry cur g0)[i] = g0[i] := by
  simp only [bumpAllocPostGpr, Vector.getElem_setIfInBounds,
    show 3 ≠ i by omega, show 0 ≠ i by omega, show 2 ≠ i by omega,
    show 1 ≠ i by omega, show 4 ≠ i by omega, show 5 ≠ i by omega, ↓reduceIte]

def baW0 (g0 : Vector (BitVec 64) 31) : BitVec 32 := g0[0].extractLsb' 0 32
def baW0_64 (g0 : Vector (BitVec 64) 31) : BitVec 64 := (baW0 g0).zeroExtend 64
def baAlignedSz (g0 : Vector (BitVec 64) 31) : BitVec 64 :=
  (baW0_64 g0 + 15#64) &&& 0xfffffffffffffff0#64
def baG1 (rel : BumpAllocReloc) (entry : VA) (g0 : Vector (BitVec 64) 31) :=
  g0.setIfInBounds 5 (bumpPageAddr rel entry)
def baG2 (rel : BumpAllocReloc) (entry : VA) (g0 : Vector (BitVec 64) 31) :=
  (baG1 rel entry g0).setIfInBounds 2 (baW0_64 g0)
def baG3 (rel : BumpAllocReloc) (entry : VA) (g0 : Vector (BitVec 64) 31) :=
  (baG2 rel entry g0).setIfInBounds 2 (baW0_64 g0 + 15#64)
def baG4 (rel : BumpAllocReloc) (entry : VA) (g0 : Vector (BitVec 64) 31) :=
  (baG3 rel entry g0).setIfInBounds 3 (baW0_64 g0)
def baG5 (rel : BumpAllocReloc) (entry cur : VA) (g0 : Vector (BitVec 64) 31) :=
  (baG4 rel entry g0).setIfInBounds 4 cur
def baG6 (rel : BumpAllocReloc) (entry cur : VA) (g0 : Vector (BitVec 64) 31) :=
  (baG5 rel entry cur g0).setIfInBounds 2 (baAlignedSz g0)
def baG9 (rel : BumpAllocReloc) (entry cur : VA) (g0 : Vector (BitVec 64) 31) :=
  (baG6 rel entry cur g0).setIfInBounds 0 arenaSizeBV
def baG10 (rel : BumpAllocReloc) (entry cur : VA) (g0 : Vector (BitVec 64) 31) :=
  (baG9 rel entry cur g0).setIfInBounds 0 (arenaSizeBV - cur)
def baG13 (rel : BumpAllocReloc) (entry cur : VA) (g0 : Vector (BitVec 64) 31) :=
  (baG10 rel entry cur g0).setIfInBounds 1 (arenaPageAddr rel entry)
def baG14 (rel : BumpAllocReloc) (entry cur : VA) (g0 : Vector (BitVec 64) 31) :=
  (baG13 rel entry cur g0).setIfInBounds 1 (arenaBaseAddr rel entry)
def baG15 (rel : BumpAllocReloc) (entry cur : VA) (g0 : Vector (BitVec 64) 31) :=
  (baG14 rel entry cur g0).setIfInBounds 2 (baAlignedSz g0 + cur)
def baG16 (rel : BumpAllocReloc) (entry cur : VA) (g0 : Vector (BitVec 64) 31) :=
  (baG15 rel entry cur g0).setIfInBounds 0 (cur + arenaBaseAddr rel entry)
def baG18 (rel : BumpAllocReloc) (entry cur : VA) (g0 : Vector (BitVec 64) 31) :=
  (baG16 rel entry cur g0).setIfInBounds 3 (BumpArena.leanHeaderWord (baW0 g0))

theorem baG18_eq_postGpr (rel : BumpAllocReloc) (entry cur : VA) (g0 : Vector (BitVec 64) 31) :
    baG18 rel entry cur g0 = bumpAllocPostGpr rel entry cur g0 := rfl

theorem ba_pc_succ (entry : VA) (i : Nat) :
    bumpAllocPC entry i + 4#64 = bumpAllocPC entry (i + 1) := by
  simp only [bumpAllocPC]; bv_omega

theorem ba_oom_low {entry : VA} (hlow : entry.toNat + 84 < 2 ^ 55) :
    (entry + 84#64).toNat < 2 ^ 55 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h84 : 84 % 2 ^ 64 = 84 := by decide
  rw [h84, Nat.mod_eq_of_lt (by omega)]
  omega

theorem baseOf_lt (g : Vector (BitVec 64) 31) (sp : BitVec 64) (r : BitVec 5)
    (h : r.toNat < 31) : baseOf g sp r = g[r.toNat] := by
  unfold baseOf IsaWitness.Release.Export.KitL1.rd64G
  simp only [Nat.ne_of_lt h, ↓reduceIte, Vector.getElem?_eq_getElem h, Option.getD_some]


end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
end
