/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunWalkOpStepSys
public import CertiFFI.Card.Walk.OpStepMem
public import CertiFFI.Card.Walk.StpPost
public import CertiFFI.Card.Walk.EnvelopeSys

/-!
# `CertiFFI.Card.Walk.OpStepSys`: `OpStep` lifters for `StpPost`, `SB`, `MRS DIT`, `MSR DIT/SSBS`

Leaf extension of `OpStep` / `OpStepMem` for the 5 remaining instructions in
DIT/SSBS/SB system-instruction envelope sequences (D2936 Step 2b).
-/

open IsaWitness.Release.Export.SvebM1b (eretTop formAvoidsOkPL_append_left)
open IsaWitness.Release.Export.Walk.OpStep (feat_of_rebuildAgree)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.OpStep
open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Walk
open CertiFFI.Card.Walk.Region
open KitMem S3Rebuild S3RebuildCfg SvebM1b CycleKeepsUser
open IsaWitness.Forms.Impl.Forms
open IsaWitness.Forms.Impl.LdstKit (storeData pbytes2)
open IsaWitness.Forms.System.Missing11
open Sail ArmFull
set_option autoImplicit false
set_option maxRecDepth 20000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

/-- Machine snapshot extended with `PSTATE.DIT`, `PSTATE.SSBS`, and `FeatureImpl` (carried
from `s₀` across steps via `Agree rebuildLocs`). -/
def atSysState (s₀ : State) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (dit ssbs : BitVec 1) (V : Bytes) (s : State) : Prop :=
  atState s₀ g sp fl V s ∧
  s.regs.PSTATE.DIT = dit ∧
  s.regs.PSTATE.SSBS = ssbs ∧
  s.regs.FeatureImpl = s₀.regs.FeatureImpl

structure SysSnap where
  g : Vector (BitVec 64) 31
  sp : BitVec 64
  fl : Option (BitVec 4)
  dit : BitVec 1
  ssbs : BitVec 1
  V : Bytes

abbrev atSysSnap (s₀ : State) (st : SysSnap) : State → Prop :=
  atSysState s₀ st.g st.sp st.fl st.dit st.ssbs st.V

/-- SESE region contract over `Region.SysRun` (for blocks that toggle `PSTATE.DIT`/`PSTATE.SSBS`). -/
def Region.SysContract (E : Env) (entry exit : BitVec 64) (P Q : State → Prop) : Prop :=
  ∀ s, At E entry s → P s → ∃ n t, Region.SysRun E n s t ∧ At E exit t ∧ Q t

theorem Region.SysContract.seq {E : Env} {a b c : BitVec 64} {P Q R : State → Prop}
    (h1 : Region.SysContract E a b P Q) (h2 : Region.SysContract E b c Q R) :
    Region.SysContract E a c P R := by
  intro s hAt hP
  obtain ⟨n1, t1, r1, hAt1, hQ⟩ := h1 s hAt hP
  obtain ⟨n2, t2, r2, hAt2, hR⟩ := h2 t1 hAt1 hQ
  exact ⟨n1 + n2, t2, r1.append r2, hAt2, hR⟩

/-- Lift any normal `Region.Contract` on `atState` into a `Region.SysContract` on `atSysState`. -/
theorem toSysContract {E : Env} {pc nextPC : BitVec 64} {s₀ : State}
    {g g' : Vector (BitVec 64) 31} {sp sp' : BitVec 64}
    {fl fl' : Option (BitVec 4)} {dit ssbs : BitVec 1} {V V' : Bytes}
    (h : Contract E pc nextPC (atState s₀ g sp fl V) (atState s₀ g' sp' fl' V')) :
    Region.SysContract E pc nextPC
      (atSysState s₀ g sp fl dit ssbs V) (atSysState s₀ g' sp' fl' dit ssbs V') := by
  intro s hAt hSt
  obtain ⟨n, t, run, hAt', hSt'⟩ := h s hAt hSt.1
  exact ⟨n, t, run.toSysRun, hAt', hSt',
    run.extra.2.1.trans hSt.2.1, run.extra.2.2.1.trans hSt.2.2.1,
    (feat_of_rebuildAgree run.agree).trans hSt.2.2.2⟩

/-- Lift a `stepRet`-style terminal `Run` into `SysRun` + `atSysState`. -/
theorem liftRetSys {E : Env} {pc : BitVec 64} {s₀ : State}
    {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {dit ssbs : BitVec 1} {V : Bytes}
    (h : ∀ s, At E pc s → atState s₀ g sp fl V s →
      ∃ t, Run E 1 s t ∧ t.regs._PC = g[30] ∧ atState s₀ g sp fl V t) :
    ∀ s, At E pc s → atSysState s₀ g sp fl dit ssbs V s →
      ∃ t, Region.SysRun E 1 s t ∧ t.regs._PC = g[30] ∧ atSysState s₀ g sp fl dit ssbs V t := by
  intro s hAt hSt
  obtain ⟨t, run, hpc, hSt'⟩ := h s hAt hSt.1
  exact ⟨t, run.toSysRun, hpc, hSt',
    run.extra.2.1.trans hSt.2.1, run.extra.2.2.1.trans hSt.2.2.1,
    (feat_of_rebuildAgree run.agree).trans hSt.2.2.2⟩

/-- `stp Xt, Xt2, [Xn|SP], #imm` (64-bit post-index, 8-byte aligned, any base `Rn`). -/
theorem stepStpPostTimed {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : LoadStore.StpPost.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LoadStore.StpPost.form)
    (enc : LoadStore.StpPost.encode x = w)
    (sf : x.sf = 1#1) (ov : LoadStore.StpPost.ovST x = false)
    (addr : baseOf g sp x.Rn = b)
    (hsp : stackOK sp x.Rn)
    (wr : WriteNormalOK E s₀ b 16)
    (al : Mem.Store.isAligned b 8 = true) :
    Timed 1 E pc nextPC (atState s₀ g sp fl V)
      (atState s₀
        (if x.Rn.toNat ≠ 31 then g.setIfInBounds x.Rn.toNat (b + LoadStore.StpPost.offset x) else g)
        (if x.Rn.toNat = 31 then b + LoadStore.StpPost.offset x else sp)
        fl
        (patch V b 16 (fun j =>
          (IsaWitness.Release.Export.KitStp.stpLE (storeData 64 x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))
            (storeData 64 x.Rt2 (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  have hva : IsaWitness.Release.Export.KitLdpPost.baseVal x.Rn s.regs = b := by rw [baseVal_of_atState hSt, addr]
  have h16 : pbytes2 64 = 16 := by decide
  have acc := wr.access.carry hSt.1
  have guard : StpPostGuard s w' x :=
    { cf := cf, enc := enc, sf := sf, ov := ov, nr := nr,
      av := formAvoidsOkPL_append_left hw.av, bt := cur'.bt,
      oa := cur'.small,
      sep := cur'.sep,
      noAlias := by rw [hva, h16]; exact acc.alias,
      sp := by rw [hSt.2.2.1]; exact hsp,
      wr := by rw [hva]; exact acc.wr,
      nl := by rw [hva]; exact fun j hj => hSt.1.normal (wr.normal j hj),
      al := by rw [hva]; exact al,
      low := by rw [hva]; exact acc.low }
  obtain ⟨t, _, _, post⟩ := stpPost cur'.ready guard
  have hsd1 := storeData_of_atState (sz := 64) (r := x.Rt) hSt
  have hsd2 := storeData_of_atState (sz := 64) (r := x.Rt2) hSt
  have hp : t.regs._PC = nextPC := by rw [post.pc, atPC, hnext]
  obtain ⟨run, hAt'⟩ := stepWrite good mem nextMem atPC cur' hw post.cycle hp
    post.extra post.vec post.frame (by rw [hva, h16]; exact wr.inW)
  refine ⟨t, .succ post.cycle (.zero _), run, hAt', hSt.1.trans run.walk, ?_, ?_,
    flagsMatch_of_eq hSt.2.2.2.1 post.flags.1 post.flags.2.1 post.flags.2.2.1 post.flags.2.2.2, ?_⟩
  · rw [post.gpr, hva, hSt.2.1]
  · rw [post.sp, hva, hSt.2.2.1]
  · exact patch_bytes_of_store wr.access.low hSt.2.2.2.2 (fun j hj => by have hb := post.bytes j (by rw [h16]; exact hj); rw [hva, hsd1, hsd2] at hb; exact hb)
      (fun q hlo hnot => by have hf := post.frame q hlo (by rw [hva, h16]; exact hnot); exact hf)

theorem stepStpPost {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes} {b : BitVec 64}
    (x : LoadStore.StpPost.Fields)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (hnext : pc + 4#64 = nextPC)
    (cf : classifyForm w = some LoadStore.StpPost.form)
    (enc : LoadStore.StpPost.encode x = w)
    (sf : x.sf = 1#1) (ov : LoadStore.StpPost.ovST x = false)
    (addr : baseOf g sp x.Rn = b)
    (hsp : stackOK sp x.Rn)
    (wr : WriteNormalOK E s₀ b 16)
    (al : Mem.Store.isAligned b 8 = true) :
    Contract E pc nextPC (atState s₀ g sp fl V)
      (atState s₀
        (if x.Rn.toNat ≠ 31 then g.setIfInBounds x.Rn.toNat (b + LoadStore.StpPost.offset x) else g)
        (if x.Rn.toNat = 31 then b + LoadStore.StpPost.offset x else sp)
        fl
        (patch V b 16 (fun j =>
          (IsaWitness.Release.Export.KitStp.stpLE (storeData 64 x.Rt (IsaWitness.Release.Export.KitL1.onGpr g))
            (storeData 64 x.Rt2 (IsaWitness.Release.Export.KitL1.onGpr g))).extractLsb' (8 * j) 8))) :=
  Timed.forget (stepStpPostTimed good det x mem nextMem hw nr hnext cf enc sf ov addr hsp wr al)

/-- `sb` (`0xD50330FF`) inside a `SysContract` block (no `Continues` needed). -/
theorem stepSbSys {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64} {fl : Option (BitVec 4)}
    {dit ssbs : BitVec 1} {V : Bytes}
    (mem : E.code pc w) (nextMem : E.code nextPC nextW)
    (hne : w.extractLsb' 12 20 ≠ eretTop)
    (hnext : pc + 4#64 = nextPC)
    (hcf : classifyForm w = some System.Sb.form)
    (henc : System.Sb.encode () = w)
    (hsb : featureAt s₀.regs .FEAT_SB = true) :
    Region.SysContract E pc nextPC
      (atSysState s₀ g sp fl dit ssbs V) (atSysState s₀ g sp fl dit ssbs V) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  have hsb' : featureAt s.regs .FEAT_SB = true := by unfold featureAt; rw [hSt.2.2.2]; exact hsb
  obtain ⟨t, post⟩ := sbStep cur'.ready hcf henc hne cur'.bt hsb' cur'.sep
  have hp : t.regs._PC = nextPC := by rw [post.pc, atPC, hnext]
  obtain ⟨run, hAt'⟩ := stepSysNoWriteOfPost good mem nextMem atPC cur' post hp
  refine ⟨1, t, run, hAt', ⟨hSt.1.1.trans run.walk, post.gpr.trans hSt.1.2.1, post.sp.trans hSt.1.2.2.1,
    flagsMatch_of_eq hSt.1.2.2.2.1 post.flags.1 post.flags.2.1 post.flags.2.2.1 post.flags.2.2.2, ?_⟩,
    post.dit.trans hSt.2.1, post.ssbs.trans hSt.2.2.1,
    (feat_of_rebuildAgree run.agree).trans hSt.2.2.2⟩
  intro q hu; rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, post.frame q hu.low, hSt.1.2.2.2.2 q hu]

/-- `mrs Xt, dit` (`0xD53B42A0 | Rt`) inside a `SysContract` block (no `Continues` needed). -/
theorem stepMrsDitSys {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64} {fl : Option (BitVec 4)}
    {dit ssbs : BitVec 1} {V : Bytes}
    (rt : BitVec 5)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW)
    (hne : w.extractLsb' 12 20 ≠ eretTop)
    (hnext : pc + 4#64 = nextPC)
    (hcf : classifyForm w = some Mrs.form)
    (henc : Mrs.encode ⟨1, 3, 4, 2, 5, rt⟩ = w) :
    Region.SysContract E pc nextPC
      (atSysState s₀ g sp fl dit ssbs V)
      (atSysState s₀
        (if rt.toNat < 31 then g.setIfInBounds rt.toNat (0#39 +++ dit +++ 0#24) else g)
        sp fl dit ssbs V) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  obtain ⟨t, post⟩ := mrsDitStep rt cur'.ready hcf henc hne cur'.bt cur'.sep
  have hp : t.regs._PC = nextPC := by rw [post.pc, atPC, hnext]
  obtain ⟨run, hAt'⟩ := stepSysNoWriteOfPost good mem nextMem atPC cur' post hp
  refine ⟨1, t, run, hAt', ⟨hSt.1.1.trans run.walk, ?_, post.sp.trans hSt.1.2.2.1,
    flagsMatch_of_eq hSt.1.2.2.2.1 post.flags.1 post.flags.2.1 post.flags.2.2.1 post.flags.2.2.2, ?_⟩,
    post.dit.trans hSt.2.1, post.ssbs.trans hSt.2.2.1,
    (feat_of_rebuildAgree run.agree).trans hSt.2.2.2⟩
  · rw [post.gpr, hSt.1.2.1, hSt.2.1]
  · intro q hu; rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, post.frame q hu.low, hSt.1.2.2.2.2 q hu]

/-- `msr dit, #imm` (`op1 = 3, op2 = 2`) inside a `SysContract` block (no `Continues` needed). -/
theorem stepMsrImmDitSys {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64} {fl : Option (BitVec 4)}
    {dit ssbs : BitVec 1} {V : Bytes}
    (crm : BitVec 4)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW)
    (hne : w.extractLsb' 12 20 ≠ eretTop)
    (hnext : pc + 4#64 = nextPC)
    (hcf : classifyForm w = some MsrImmediate.form)
    (henc : MsrImmediate.rawEncode ⟨3, crm, 2⟩ = w)
    (hditF : featureAt s₀.regs .FEAT_DIT = true) :
    Region.SysContract E pc nextPC
      (atSysState s₀ g sp fl dit ssbs V)
      (atSysState s₀ g sp fl (Sail.BitVec.access crm 0) ssbs V) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  have hditF' : featureAt s.regs .FEAT_DIT = true := by unfold featureAt; rw [hSt.2.2.2]; exact hditF
  obtain ⟨t, post⟩ := msrImmDitStep crm cur'.ready hcf henc hne cur'.bt hditF' cur'.sep
  have hp : t.regs._PC = nextPC := by rw [post.pc, atPC, hnext]
  obtain ⟨run, hAt'⟩ := stepSysNoWriteOfPost good mem nextMem atPC cur' post hp
  refine ⟨1, t, run, hAt', ⟨hSt.1.1.trans run.walk, post.gpr.trans hSt.1.2.1, post.sp.trans hSt.1.2.2.1,
    flagsMatch_of_eq hSt.1.2.2.2.1 post.flags.1 post.flags.2.1 post.flags.2.2.1 post.flags.2.2.2, ?_⟩,
    post.dit, post.ssbs.trans hSt.2.2.1,
    (feat_of_rebuildAgree run.agree).trans hSt.2.2.2⟩
  intro q hu; rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, post.frame q hu.low, hSt.1.2.2.2.2 q hu]

/-- `msr ssbs, #imm` (`op1 = 3, op2 = 1`) inside a `SysContract` block (no `Continues` needed). -/
theorem stepMsrImmSsbsSys {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64} {fl : Option (BitVec 4)}
    {dit ssbs : BitVec 1} {V : Bytes}
    (crm : BitVec 4)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW)
    (hne : w.extractLsb' 12 20 ≠ eretTop)
    (hnext : pc + 4#64 = nextPC)
    (hcf : classifyForm w = some MsrImmediate.form)
    (henc : MsrImmediate.rawEncode ⟨3, crm, 1⟩ = w)
    (hssbsF : featureAt s₀.regs .FEAT_SSBS = true) :
    Region.SysContract E pc nextPC
      (atSysState s₀ g sp fl dit ssbs V)
      (atSysState s₀ g sp fl dit (Sail.BitVec.access crm 0) V) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  have hssbsF' : featureAt s.regs .FEAT_SSBS = true := by unfold featureAt; rw [hSt.2.2.2]; exact hssbsF
  obtain ⟨t, post⟩ := msrImmSsbsStep crm cur'.ready hcf henc hne cur'.bt hssbsF' cur'.sep
  have hp : t.regs._PC = nextPC := by rw [post.pc, atPC, hnext]
  obtain ⟨run, hAt'⟩ := stepSysNoWriteOfPost good mem nextMem atPC cur' post hp
  refine ⟨1, t, run, hAt', ⟨hSt.1.1.trans run.walk, post.gpr.trans hSt.1.2.1, post.sp.trans hSt.1.2.2.1,
    flagsMatch_of_eq hSt.1.2.2.2.1 post.flags.1 post.flags.2.1 post.flags.2.2.1 post.flags.2.2.2, ?_⟩,
    post.dit.trans hSt.2.1, post.ssbs,
    (feat_of_rebuildAgree run.agree).trans hSt.2.2.2⟩
  intro q hu; rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, post.frame q hu.low, hSt.1.2.2.2.2 q hu]

/-- `msr dit, Xt` (`0xD51B42A0 | Rt`) inside a `SysContract` block (no `Continues` needed). -/
theorem stepMsrDitSys {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc nextPC : BitVec 64} {w nextW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64} {fl : Option (BitVec 4)}
    {dit ssbs : BitVec 1} {V : Bytes}
    (rt : BitVec 5)
    (mem : E.code pc w) (nextMem : E.code nextPC nextW)
    (hne : w.extractLsb' 12 20 ≠ eretTop)
    (hnext : pc + 4#64 = nextPC)
    (hcf : classifyForm w = some Msr.form)
    (henc : Msr.encode ⟨1, 3, 4, 2, 5, rt⟩ = w) :
    Region.SysContract E pc nextPC
      (atSysState s₀ g sp fl dit ssbs V)
      (atSysState s₀ g sp fl
        (BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access (IsaWitness.Release.Export.KitL1.rd64G rt g) 24]))
        ssbs V) := by
  intro s hAt hSt
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' mem
  subst heq
  obtain ⟨t, post⟩ := msrDitStep rt cur'.ready hcf henc hne cur'.bt cur'.sep
  have hp : t.regs._PC = nextPC := by rw [post.pc, atPC, hnext]
  obtain ⟨run, hAt'⟩ := stepSysNoWriteOfPost good mem nextMem atPC cur' post hp
  have hrd : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 rt s.regs = IsaWitness.Release.Export.KitL1.rd64G rt g := by
    unfold IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 IsaWitness.Release.Export.KitL1.rd64G
    by_cases h31 : rt.toNat = 31
    · simp only [h31, ↓reduceIte]
    · simp only [h31, ↓reduceIte, hSt.1.2.1]
  refine ⟨1, t, run, hAt', ⟨hSt.1.1.trans run.walk, post.gpr.trans hSt.1.2.1, post.sp.trans hSt.1.2.2.1,
    flagsMatch_of_eq hSt.1.2.2.2.1 post.flags.1 post.flags.2.1 post.flags.2.2.1 post.flags.2.2.2, ?_⟩,
    ?_, post.ssbs.trans hSt.2.2.1,
    (feat_of_rebuildAgree run.agree).trans hSt.2.2.2⟩
  · intro q hu; rw [IsaWitness.Release.Export.Walk.Site.el0ReadByte_seeReset, post.frame q hu.low, hSt.1.2.2.2.2 q hu]
  · rw [post.dit, hrd]

end CertiFFI.Card.Walk.OpStep
end
