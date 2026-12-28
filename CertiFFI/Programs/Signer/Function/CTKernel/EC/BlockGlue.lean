/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Walk.OpStepMem
public import CertiFFI.Card.Walk.Bl
public import CertiFFI.Card.Walk.Ret
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.TableBridge

/-!
# Phase 2 EC Basic-Block Glue (`OpStep.atState` ↔ `EC.Spec` / `FeCallees`)

Provides the minimal reusable glue connecting `tools/walk_gen --emit-blocks`
(`OpStep.atState` / `StateSnap` / `ReadOK` / `WriteOK`) to our `CTKernel/EC/`
callee contracts (`FeCallees`, `GejCmovCalleeContract`, etc.):
1. `Contract.withWalk`: threads `Walks (seeReset s₀) (seeReset t)` through any
   `Region.Contract` for free via `Region.Run.walk`.
2. `stepBlSnap` / `stepRetSnap`: 1-cycle `bl` and `ret` `Region.Contract` lifters
   over `OpStep.atState`.
3. `atState_of_state`: enters the next basic block directly from any post-call state
   carrying `Walks (seeReset s₀) (seeReset t)`.
4. `gprAt_of_atState`, `word64At_of_atState`, `feMemAt_of_atState`, `geMemAt_of_atState`,
   `gejMemAt_of_atState`, and `patch` readback helpers.
-/

open IsaWitness.Release.Export.S3Rebuild (NextWordFacts next_agree)
open IsaWitness.Release.Export.S3RebuildCfg (cfgAt_of_agree rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (next_btypeNext)
open IsaWitness.Release.Export.Walk.Region (ownWrites_of_noWrite)
open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
open IsaWitness.Release.Export.Walk (Ready)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.KitMem (Untagged)
open IsaWitness.Release.Export.SvebM1b (writesOkL)
open IsaWitness.Release.Export.Walk (candidates pathCalls)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.EC

open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT
open CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Walk
open CertiFFI.Card.Walk.Region
open CertiFFI.Card.Walk.OpStep
open IsaWitness.Release.Export.Walk.Site (el0ReadByte_seeReset)
open CertiFFI.Math.Limbs4
open CertiFFI.Programs.Signer.Function.CTKernel.FE
open CertiFFI.Programs.Signer.Function.CTKernel.EC.Secp256k1Table
open KitMem S3Rebuild S3RebuildCfg SvebM1b CycleKeepsUser
open Sail ArmFull

set_option autoImplicit false
set_option maxRecDepth 20000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore IsaWitness.Release.Export.SveV1Closed.step_StepFacts

/-! ## `Walks` Threading Through Any `Region.Contract` -/

/-- Any `Region.Contract` automatically preserves `Walks (seeReset s₀) (seeReset t)` via `Run.walk`. -/
theorem contract_withWalk {E : Env} {pc₀ pc₁ : BitVec 64} {P Q : State → Prop} {s₀ : State}
    (c : Contract E pc₀ pc₁ P Q)
    (hW : ∀ s, P s → Walks (seeReset s₀) (seeReset s)) :
    Contract E pc₀ pc₁ P (fun t => Q t ∧ Walks (seeReset s₀) (seeReset t)) := by
  intro s hAt hP
  obtain ⟨n, t, r, hAt', hQ⟩ := c s hAt hP
  exact ⟨n, t, r, hAt', hQ, (hW s hP).trans r.walk⟩

/-- Re-enter `OpStep.atState` at any state `t` reachable from `s₀` via `Walks`. -/
theorem atState_of_walk {s₀ t : State} (hW : Walks (seeReset s₀) (seeReset t)) :
    atState s₀ t.regs.gpr t.regs.SP_EL0 none (el0ReadByte? (seeReset t)) t :=
  ⟨hW, rfl, rfl, trivial, fun _ _ => rfl⟩

/-! ## 1-Cycle `BL` and `RET` Lifters Over `OpStep.atState` -/

/-- 1-cycle `bl target` lifter over `OpStep.atState`: sets `x30 := pc + 4` and jumps to `target`. -/
theorem stepBlSnap {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc target : BitVec 64} {w targetW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (x : BitVec 26)
    (mem : E.code pc w) (targetMem : E.code target targetW)
    (hw : Continues w) (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true)
    (cf : classifyForm w = some Forms.Branch.BL.form)
    (enc : Forms.Branch.BL.encode x = w)
    (htarget : ∀ s : State, s.regs._PC = pc → Forms.Branch.BL.target x s.regs = target) :
    Contract E pc target (atState s₀ g sp fl V)
      (atState s₀ (g.set 30 (pc + 4#64) (by decide)) sp none V) := by
  apply Contract.ofSingle
  intro s ⟨hPC, w', hMem', cur⟩ hSt
  have hwEq : w' = w := det pc w' w hMem' mem
  subst hwEq
  have hlow : (Forms.Branch.BL.target x s.regs).toNat < 2 ^ 55 := by
    rw [htarget s hPC]
    have := good.low target targetW targetMem
    omega
  have bg : BlGuard s w' x :=
    ⟨cf, enc, nr, (cur.guard hw nr).av, cur.bt, cur.sep, hlow⟩
  obtain ⟨t, _, _, bp⟩ := bl cur.ready bg
  have hpc' : t.regs._PC = target := bp.pc.trans (htarget s hPC)
  obtain ⟨run, hAt'⟩ := stepNoWrite good mem targetMem hPC cur hw bp.cycle hpc'
    bp.extra bp.vec (fun q _ => bp.frame q)
  refine ⟨t, run, hAt', hSt.1.trans run.walk, ?_, ?_, trivial, ?_⟩
  · rw [bp.gpr, hSt.2.1, hPC]
  · rw [bp.sp, hSt.2.2.1]
  · intro q hq
    rw [el0ReadByte_seeReset, bp.frame q]
    exact hSt.2.2.2.2 q hq

/-- `ret` (`0xd65f03c0`) avoids all `rebuildAvoid` locations (it only writes `BTYPE`,
which `Ret.retClear` resets to `0#2`). -/
theorem ret_avoids :
    FormAvoidsOkPL @scallPT userPcall fullInventory rebuildAvoid 0xd65f03c0#32 := by
  have h1 : writesOkL rebuildAvoid 0xd65f03c0#32 = true := by decide +kernel
  have h2 : ((candidates 0xd65f03c0#32).all fun f =>
    match fullInventory f with
    | none => true
    | some W => W.effects.calls.all fun k => decide (k ∈ pathCalls)) = true := by decide +kernel
  exact (⟨h1, h2⟩ : ChecksFor rebuildAvoid 0xd65f03c0#32).avoids rfl
    (fun _ h => List.mem_append_left _ (List.mem_append_left _ h))

theorem ret_nonRaiser : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord 0xd65f03c0#32 = true := by
  decide +kernel

/-- 1-cycle `ret` (`x30`) lifter over `OpStep.atState`: jumps to `retPC = g[30]`,
using `ret_avoids` + `Ret.retClear` (since `ret` is an indirect branch clearing `BTYPE`). -/
theorem stepRetSnap {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc retPC : BitVec 64} {retW : BitVec 32}
    {s₀ : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (mem : E.code pc 0xd65f03c0#32) (retMem : E.code retPC retW)
    (hlr : g[30] = retPC) :
    Contract E pc retPC (atState s₀ g sp fl V) (atState s₀ g sp none V) := by
  apply Contract.ofSingle
  intro s ⟨hPC, w', hMem', cur⟩ hSt
  have hwEq : w' = 0xd65f03c0#32 := det pc w' 0xd65f03c0#32 hMem' mem
  subst hwEq
  have hlow : s.regs.gpr[30].toNat < 2 ^ 55 := by
    rw [hSt.2.1, hlr]
    have := good.low retPC retW retMem
    omega
  have rg : RetGuard s 0xd65f03c0#32 ⟨30#5⟩ :=
    ⟨by decide +kernel, by decide +kernel, ret_nonRaiser, ret_avoids,
     cur.bt, cur.sep, rfl, hlow⟩
  obtain ⟨t, _, _, rp⟩ := ret cur.ready rg
  have hpc' : t.regs._PC = retPC := by rw [rp.pc, hSt.2.1, hlr]
  have hbt' : t.regs.PSTATE.BTYPE = 0#2 := retClear cur.ready rg (by decide +kernel) rp.cycle
  obtain ⟨c, a, f, B⟩ := cur.ready.start
  have ag := next_agree B ret_avoids rp.cycle
  have half : retPC.getLsbD 55 = pc.getLsbD 55 := by rw [good.half retMem, good.half mem]
  have img : ∀ q b, E.code q b → FetchAt t q b := by
    intro q b hb
    apply (cur.image q b hb).keep cur.ready rp.cycle ret_avoids
    intro i _
    rw [el0ReadByte_seeReset]
    exact rp.frame _
  have hcur' : Cursor E.code t retPC retW ∧ Walks (seeReset s) (seeReset t) := by
    have hin : InScope (seeReset s) (seeReset s).regs._PC a c := by cases B.H.tr <;> assumption
    have cfg := hin.cfg
    obtain ⟨_, hh, _⟩ := IsaWitness.Release.Export.CardJoinKit.host_of_rebuildAgree cfg ag
    have half' : (seeReset t).regs._PC.getLsbD 55 = (seeReset s).regs._PC.getLsbD 55 := by
      change t.regs._PC.getLsbD 55 = s.regs._PC.getLsbD 55
      rw [hpc', cur.ready.atPC, half]
    have cfg' : cfgAt (seeReset t) (seeReset t).regs._PC = some c :=
      (cfgAt_of_agree ag _).trans ((SvebViewKeep.cfgAt_sameHalf (seeReset s) _ _ half').trans cfg)
    have ft := img retPC retW retMem
    obtain ⟨im, hi, eq⟩ := ft.image
    have code := hi.codeAt (k := 0) (by decide)
    simp only [BitVec.add_zero] at code
    have back := hi.backed (k := 0) (by decide)
    simp only [BitVec.add_zero] at back
    have pt : (seeReset t).regs._PC = retPC := hpc'
    have scope := hcfg_next B ret_avoids rp.cycle (cur.small c cfg) half' (by rw [pt] at cfg' ⊢; exact back c cfg')
    have st := ft.static
    rw [← eq] at st
    obtain ⟨cls, l, i, e, k, retry, _, _⟩ := st
    have N : NextWordFacts fullInventory (seeReset t) (im 0) (im 1) (im 2) (im 3) :=
      ⟨scope, by rw [pt]; exact ft.aligned, by rw [pt]; exact code, cls, l, i, e, k, retry⟩
    have hreg : Register.HCR_EL2.get t.regs = Register.HCR_EL2.get s.regs := hh
    have r' : Ready t retPC retW :=
      ⟨hpc', rp.cycle.2.2.2,
       ⟨by rcases IsaWitness.Release.Export.GicPendingMono.instrCycle_gicPendingMono rp.cycle with h | h
           · exact h
           · exact h.trans cur.ready.quiet.1,
        by rw [hreg]; exact cur.ready.quiet.2⟩,
       next_btypeNext rp.cycle, ft.aligned, ⟨_, _, _, _, eq, code⟩,
       fun j hj => hi.backed hj, by rw [← eq]; exact S3RebuildMem.s3RebuildFull B ret_avoids rp.cycle N⟩
    have sm' : Small t := by
      intro d hd
      change cfgAt (seeReset t) (seeReset t).regs._PC = some d at hd
      rw [cfg'] at hd; cases hd; exact cur.small c cfg
    obtain ⟨_, h1, h2⟩ := Step.cycle_hops B ret_avoids rp.cycle
    exact ⟨⟨r', sm', hbt', h2.rdd (h1.rdd cur.sep), img⟩, .snoc (.snoc (.refl _) h1) h2⟩
  obtain ⟨cur', walk⟩ := hcur'
  have frame := ownWrites_of_noWrite (W := TagClosed E.writes) (fun q _ => rp.frame q)
  have run : Run E 1 s t := Run.ofStep good mem hPC cur rp.cycle walk ag rp.extra rp.vec frame
    (fun _ => hbt')
  refine ⟨t, run, ⟨hpc', retW, retMem, cur'⟩, hSt.1.trans run.walk, ?_, ?_, trivial, ?_⟩
  · rw [rp.gpr, hSt.2.1]
  · rw [rp.sp, hSt.2.2.1]
  · intro q hq
    rw [el0ReadByte_seeReset, rp.frame q]
    exact hSt.2.2.2.2 q hq

/-! ## `gprAt` and Byte-View / `Word64At` Bridges -/

theorem gprAt_eq_getElem {s : State} {i : Nat} (hi : i < 31) :
    gprAt s i = s.regs.gpr[i] := by
  unfold gprAt Vector.getD
  simp [hi]

theorem gprAt_of_atState {s₀ s : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (hSt : atState s₀ g sp fl V s) {i : Nat} (hi : i < 31) :
    gprAt s i = g[i] := by
  rw [gprAt_eq_getElem hi, hSt.2.1]

/-- Under `atState`, `el0ReadByte? s q = V q` for every untagged address `q`. -/
theorem el0ReadByte_of_atState {s₀ s : State} {g : Vector (BitVec 64) 31} {sp : BitVec 64}
    {fl : Option (BitVec 4)} {V : Bytes}
    (hSt : atState s₀ g sp fl V s) {q : BitVec 64} (hq : Untagged q) :
    el0ReadByte? s q = V q := by
  rw [← el0ReadByte_seeReset]
  exact hSt.2.2.2.2 q hq

/-- `MemAgreeOn` lifts from `V₁ = V₂` on all addresses satisfying `P` (assuming low-half). -/
theorem memAgreeOn_of_atState {s₀ s t : State}
    {g₁ g₂ : Vector (BitVec 64) 31} {sp₁ sp₂ : BitVec 64}
    {fl₁ fl₂ : Option (BitVec 4)} {V₁ V₂ : Bytes} {P : BitVec 64 → Prop}
    (h1 : atState s₀ g₁ sp₁ fl₁ V₁ s) (h2 : atState s₀ g₂ sp₂ fl₂ V₂ t)
    (hUnt : ∀ q, P q → Untagged q)
    (hV : ∀ q, P q → V₂ q = V₁ q) :
    MemAgreeOn P s t := by
  intro va hP
  rw [el0ReadByte_of_atState h2 (hUnt va hP), el0ReadByte_of_atState h1 (hUnt va hP)]
  exact hV va hP

/-! ## `BlSite` and `patch` Readback Helpers -/

/-- Linked `bl` call-site witness at `callPC` targeting `targetPC`. -/
structure BlSite (E : Env) (callPC targetPC : BitVec 64) where
  w : BitVec 32
  x : BitVec 26
  targetW : BitVec 32
  mem : E.code callPC w
  targetMem : E.code targetPC targetW
  resume : ∃ w, E.code (callPC + 4#64) w
  hw : Continues w
  nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true
  cf : classifyForm w = some Forms.Branch.BL.form
  enc : Forms.Branch.BL.encode x = w
  htarget : ∀ s : State, s.regs._PC = callPC → Forms.Branch.BL.target x s.regs = targetPC

/-- Lift a `BlSite` + callee `Contract` into a single `Region.Contract` from `callPC` to
`callPC + 4#64`, automatically threading `Walks (seeReset s₀) (seeReset t)`. -/
theorem stepBlCall {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {callPC targetPC : BitVec 64} {s₀ : State} {g : Vector (BitVec 64) 31}
    {sp : BitVec 64} {fl : Option (BitVec 4)} {V : Bytes}
    {Q : State → State → Prop}
    (site : BlSite E callPC targetPC)
    (hCallee : ∀ s_pre : State,
      atState s₀ (g.set 30 (callPC + 4#64) (by decide)) sp none V s_pre →
      Contract E targetPC (callPC + 4#64) (fun s => s = s_pre) (fun t => Q s_pre t)) :
    Contract E callPC (callPC + 4#64) (atState s₀ g sp fl V)
      (fun t => ∃ s_pre,
        atState s₀ (g.set 30 (callPC + 4#64) (by decide)) sp none V s_pre ∧
        Q s_pre t ∧
        Walks (seeReset s₀) (seeReset t)) := by
  have hBl := stepBlSnap good det (s₀ := s₀) (g := g) (sp := sp) (fl := fl) (V := V)
    site.x site.mem site.targetMem site.hw site.nr site.cf site.enc site.htarget
  intro s hAt hSt
  obtain ⟨n1, s_pre, r1, hAt1, hSt1⟩ := hBl s hAt hSt
  obtain ⟨n2, t, r2, hAt2, hQ⟩ := hCallee s_pre hSt1 s_pre hAt1 rfl
  exact ⟨n1 + n2, t, r1.append r2, hAt2, s_pre, hSt1, hQ, hSt1.1.trans r2.walk⟩

theorem patch_inside {V : Bytes} {a : BitVec 64} {n : Nat} {f : Nat → BitVec 8}
    {j : Nat} (hj : j < n) (hn : n < 2 ^ 64) :
    patch V a n f (a + BitVec.ofNat 64 j) = some (f j) := by
  unfold patch
  have hsub : (a + BitVec.ofNat 64 j) - a = BitVec.ofNat 64 j := by bv_omega
  rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp [hj]

theorem patch_outside {V : Bytes} {a x : BitVec 64} {n : Nat} {f : Nat → BitVec 8}
    (hout : ¬ InRange a n x) :
    patch V a n f x = V x := by
  unfold patch
  have hge : ¬ (x - a).toNat < n := by
    intro hlt
    apply hout
    refine ⟨(x - a).toNat, hlt, ?_⟩
    have hof : BitVec.ofNat 64 (x - a).toNat = x - a := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (x - a).isLt]
    rw [hof]
    bv_omega
  simp only [hge, ↓reduceIte]

/-! ## Reusable Register, Range, and Instruction Helpers for EC Block Proofs -/

/-- Two byte ranges `[a, a+n)` and `[b, b+m)` are disjoint. -/
def DisjointRange (a : BitVec 64) (n : Nat) (b : BitVec 64) (m : Nat) : Prop :=
  ∀ q, InRange a n q → ¬ InRange b m q

theorem getElem_setIfInBounds_eq {α : Type} {n : Nat} (v : Vector α n)
    {i : Nat} (hi : i < n) (x : α) :
    (v.setIfInBounds i x)[i] = x := by
  simp

theorem getElem_setIfInBounds_eq' {α : Type} {n : Nat} (v : Vector α n)
    {i j : Nat} (hj : j < n) (heq : i = j) (x : α) :
    (v.setIfInBounds i x)[j] = x := by
  subst heq; simp

theorem bv_sub_add (sp : BitVec 64) {frame k m : Nat}
    (hk : sp - BitVec.ofNat 64 frame + BitVec.ofNat 64 k = sp - BitVec.ofNat 64 m) (j : Nat) :
    sp - BitVec.ofNat 64 m + BitVec.ofNat 64 j = sp - BitVec.ofNat 64 frame + BitVec.ofNat 64 (k + j) := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, hk]

theorem bic_val (g : Vector (BitVec 64) 31) (rm rn rd : BitVec 5)
    (hrm : rm.toNat < 31) (hrn : rn.toNat < 31) :
    (LogicalShift.result .LogicalOp_AND true
      (LogicalShift.Bic.operands ⟨1, 0, rm, 0, rn, rd⟩) (IsaWitness.Release.Export.KitL1.onGpr g)).1 =
      g[rn.toNat] &&& ~~~g[rm.toNat] := by
  change IsaWitness.Release.Export.KitL1.rd64G rn g &&& ~~~(IsaWitness.Release.Export.KitL1.rd64G rm g <<< (0 : Nat)) = g[rn.toNat] &&& ~~~g[rm.toNat]
  rw [BitVec.shiftLeft_zero]
  simp only [IsaWitness.Release.Export.KitL1.rd64G, ite_eq_right (Nat.ne_of_lt hrn), ite_eq_right (Nat.ne_of_lt hrm),
    Vector.getElem?_eq_getElem hrn, Vector.getElem?_eq_getElem hrm, Option.getD_some]

theorem and_val (g : Vector (BitVec 64) 31) (rm rn rd : BitVec 5)
    (hrm : rm.toNat < 31) (hrn : rn.toNat < 31) :
    (LogicalShift.result .LogicalOp_AND false
      (LogicalShift.And.operands ⟨1, 0, rm, 0, rn, rd⟩) (IsaWitness.Release.Export.KitL1.onGpr g)).1 =
      g[rn.toNat] &&& g[rm.toNat] := by
  change IsaWitness.Release.Export.KitL1.rd64G rn g &&& (IsaWitness.Release.Export.KitL1.rd64G rm g <<< (0 : Nat)) = g[rn.toNat] &&& g[rm.toNat]
  rw [BitVec.shiftLeft_zero]
  simp only [IsaWitness.Release.Export.KitL1.rd64G, ite_eq_right (Nat.ne_of_lt hrn), ite_eq_right (Nat.ne_of_lt hrm),
    Vector.getElem?_eq_getElem hrn, Vector.getElem?_eq_getElem hrm, Option.getD_some]

theorem orr_val (g : Vector (BitVec 64) 31) (rm rn rd : BitVec 5)
    (hrm : rm.toNat < 31) (hrn : rn.toNat < 31) :
    (LogicalShift.result .LogicalOp_ORR false
      (LogicalShift.Orr.operands ⟨1, 0, rm, 0, rn, rd⟩) (IsaWitness.Release.Export.KitL1.onGpr g)).1 =
      g[rn.toNat] ||| g[rm.toNat] := by
  change IsaWitness.Release.Export.KitL1.rd64G rn g ||| (IsaWitness.Release.Export.KitL1.rd64G rm g <<< (0 : Nat)) = g[rn.toNat] ||| g[rm.toNat]
  rw [BitVec.shiftLeft_zero]
  simp only [IsaWitness.Release.Export.KitL1.rd64G, ite_eq_right (Nat.ne_of_lt hrn), ite_eq_right (Nat.ne_of_lt hrm),
    Vector.getElem?_eq_getElem hrn, Vector.getElem?_eq_getElem hrm, Option.getD_some]

theorem word64At_of_memAgree_all {s t : State} {ptr v : BitVec 64}
    {P : BitVec 64 → Prop} (hw : Word64At s ptr v)
    (hag : MemAgreeOn P s t)
    (hin : ∀ va, InRange ptr 8 va → P va) :
    Word64At t ptr v := by
  intro j hj
  rw [hag _ (hin _ ⟨j, hj, rfl⟩)]
  exact hw j hj

theorem word64At_of_bytes {s : State} {ptr v : BitVec 64}
    (h : ∀ j < 8, el0ReadByte? s (ptr + BitVec.ofNat 64 j) = some (v.extractLsb' (8 * j) 8)) :
    Word64At s ptr v := h

theorem pair16_extract_lo (lo hi : BitVec 64) {j : Nat} (hj : j < 8) :
    (IsaWitness.Release.Export.SvebM1b.pair16 lo hi).extractLsb' (8 * j) 8 = lo.extractLsb' (8 * j) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [IsaWitness.Release.Export.SvebM1b.pair16, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
  have hlt : 8 * j + i < 64 := by omega
  simp [hi', hlt]

theorem pair16_extract_hi (lo hi : BitVec 64) {j : Nat} (hj : j < 8) :
    (IsaWitness.Release.Export.SvebM1b.pair16 lo hi).extractLsb' (8 * (8 + j)) 8 = hi.extractLsb' (8 * j) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [IsaWitness.Release.Export.SvebM1b.pair16, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
  have hge : ¬ (8 * (8 + j) + i < 64) := by omega
  have hsub : 8 * (8 + j) + i - 64 = 8 * j + i := by omega
  simp [hi', hge, hsub]

theorem pair16_of_feMemAt {s : State} {ptr : BitVec 64} {v : Limbs4} (hf : FeMemAt s ptr v) :
    (∀ j < 16, el0ReadByte? s (ptr + BitVec.ofNat 64 j) =
      some ((IsaWitness.Release.Export.SvebM1b.pair16 v.d0 v.d1).extractLsb' (8 * j) 8)) ∧
    (∀ j < 16, el0ReadByte? s (ptr + 16#64 + BitVec.ofNat 64 j) =
      some ((IsaWitness.Release.Export.SvebM1b.pair16 v.d2 v.d3).extractLsb' (8 * j) 8)) := by
  constructor
  · intro j hj
    by_cases h8 : j < 8
    · rw [pair16_extract_lo _ _ h8]; exact hf.1 j h8
    · have hsub : j = 8 + (j - 8) := by omega
      rw [hsub, pair16_extract_hi _ _ (by omega), BitVec.ofNat_add, ← BitVec.add_assoc]
      exact hf.2.1 (j - 8) (by omega)
  · intro j hj
    by_cases h8 : j < 8
    · rw [pair16_extract_lo _ _ h8]; exact hf.2.2.1 j h8
    · have hsub : j = 8 + (j - 8) := by omega
      rw [hsub, pair16_extract_hi _ _ (by omega), BitVec.ofNat_add, ← BitVec.add_assoc,
          show ptr + 16#64 + 8#64 = ptr + 24#64 by bv_omega]
      exact hf.2.2.2 (j - 8) (by omega)

theorem feMemAt_of_pair16 {s : State} {ptr : BitVec 64} {v : Limbs4}
    (hlo : ∀ j < 16, el0ReadByte? s (ptr + BitVec.ofNat 64 j) =
      some ((IsaWitness.Release.Export.SvebM1b.pair16 v.d0 v.d1).extractLsb' (8 * j) 8))
    (hhi : ∀ j < 16, el0ReadByte? s (ptr + 16#64 + BitVec.ofNat 64 j) =
      some ((IsaWitness.Release.Export.SvebM1b.pair16 v.d2 v.d3).extractLsb' (8 * j) 8)) :
    FeMemAt s ptr v := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj; rw [← pair16_extract_lo v.d0 v.d1 hj]; exact hlo j (by omega)
  · intro j hj
    rw [← pair16_extract_hi v.d0 v.d1 hj, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hlo (8 + j) (by omega)
  · intro j hj; rw [← pair16_extract_lo v.d2 v.d3 hj]; exact hhi j (by omega)
  · intro j hj
    have heq : ptr + 24#64 + BitVec.ofNat 64 j = ptr + 16#64 + BitVec.ofNat 64 (8 + j) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, show ptr + 16#64 + 8#64 = ptr + 24#64 by bv_omega]
    rw [heq, ← pair16_extract_hi v.d2 v.d3 hj]; exact hhi (8 + j) (by omega)

theorem getElem_setIfInBounds_ne {α : Type} {n : Nat} (v : Vector α n)
    {i j : Nat} (hj : j < n) (hne : i ≠ j) (x : α) :
    (v.setIfInBounds i x)[j] = v[j] := by
  simp [hne]

theorem getElem_set_ne {α : Type} {n : Nat} (v : Vector α n)
    {i j : Nat} (hi : i < n) (hj : j < n) (hne : i ≠ j) (x : α) :
    (v.set i x hi)[j] = v[j] := by
  simp [hne]

theorem stpLE_eq_pair16 (lo hi : BitVec 64) :
    IsaWitness.Release.Export.KitStp.stpLE lo hi = IsaWitness.Release.Export.SvebM1b.pair16 lo hi := rfl

theorem storeData_64_onGpr (g : Vector (BitVec 64) 31) (r : BitVec 5) (hr : r.toNat < 31) :
    IsaWitness.Forms.Impl.LdstKit.storeData 64 r (IsaWitness.Release.Export.KitL1.onGpr g) = g[r.toNat] := by
  unfold IsaWitness.Forms.Impl.LdstKit.storeData IsaWitness.Release.Export.KitL1.onGpr Sail.BitVec.castWidth
  have hne : r.toNat ≠ 31 := by omega
  simp [hne, hr]

theorem loadVal_64_id (x : BitVec 64) :
    IsaWitness.Forms.Impl.LdstKit.loadVal 64 64 false (Sail.BitVec.castWidth x) = x := by
  unfold IsaWitness.Forms.Impl.LdstKit.loadVal Sail.BitVec.castWidth
  apply BitVec.eq_of_toNat_eq
  simp [Sail.BitVec.zeroExtend]

theorem baseOf_sp (g : Vector (BitVec 64) 31) (sp : BitVec 64) :
    baseOf g sp 31#5 = sp := rfl

theorem baseOf_gpr (g : Vector (BitVec 64) 31) (sp : BitVec 64) (r : BitVec 5) (hr : r.toNat < 31) :
    baseOf g sp r = g[r.toNat] := by
  unfold baseOf IsaWitness.Release.Export.KitL1.rd64G
  have hne : r.toNat ≠ 31 := by omega
  simp [hne, Vector.getElem?_eq_getElem hr]

theorem sp_sub_toNat {sp : BitVec 64} {k : Nat} (hk : k ≤ sp.toNat) :
    (sp - BitVec.ofNat 64 k).toNat = sp.toNat - k := by
  have hlt : k < 2 ^ 64 := Nat.lt_of_le_of_lt hk sp.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have := sp.isLt
  omega

theorem mov_orr_val (g : Vector (BitVec 64) 31) (rm rd : BitVec 5) (hrm : rm.toNat < 31) :
    (LogicalShift.result .LogicalOp_ORR false
      (LogicalShift.Orr.operands ⟨1, 0, rm, 0, 31, rd⟩) (IsaWitness.Release.Export.KitL1.onGpr g)).1 = g[rm.toNat] := by
  change 0#64 ||| (IsaWitness.Release.Export.KitL1.rd64G rm g <<< (0 : Nat)) = g[rm.toNat]
  rw [BitVec.shiftLeft_zero, BitVec.zero_or]
  simp only [IsaWitness.Release.Export.KitL1.rd64G, ite_eq_right (Nat.ne_of_lt hrm), Vector.getElem?_eq_getElem hrm,
    Option.getD_some]

theorem addImm_gpr_val (pc sp : BitVec 64) (g : Vector (BitVec 64) 31)
    (rd rn : BitVec 5) (imm12 : BitVec 12) (hrn : rn.toNat < 31) :
    (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, rd, rn, imm12, 0⟩ : AddSubImm.Fields)
      (snapRegs pc g sp 0#4)).1 = g[rn.toNat] + BitVec.ofNat 64 imm12.toNat := by
  change (ArmFull.Functions.AddWithCarry (IsaWitness.Release.Export.KitL1.op64U rn (snapRegs pc g sp 0#4))
    (AddSubImm.opnd2 false (AddSubImm.immOf imm12 0#1)) (AddSubImm.cin false)).1 = _
  rw [IsaWitness.Release.Export.KitL1.awc_add64]
  simp only [IsaWitness.Release.Export.KitL1.op64U, snapRegs, hrn, ↓reduceDIte, AddSubImm.immOf]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [Sail.BitVec.zeroExtend]

theorem addImm_sp_val (pc sp : BitVec 64) (g : Vector (BitVec 64) 31) (rd : BitVec 5)
    (imm12 : BitVec 12) :
    (IsaWitness.Release.Export.KitL1.addSubImmU false (⟨1, rd, 31, imm12, 0⟩ : AddSubImm.Fields)
      (snapRegs pc g sp 0#4)).1 = sp + BitVec.ofNat 64 imm12.toNat := by
  change (ArmFull.Functions.AddWithCarry (IsaWitness.Release.Export.KitL1.op64U 31#5 (snapRegs pc g sp 0#4))
    (AddSubImm.opnd2 false (AddSubImm.immOf imm12 0#1)) (AddSubImm.cin false)).1 = _
  rw [IsaWitness.Release.Export.KitL1.awc_add64]
  simp only [IsaWitness.Release.Export.KitL1.op64U, snapRegs, AddSubImm.immOf]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [Sail.BitVec.zeroExtend]

theorem subImm_gpr_val (pc sp : BitVec 64) (g : Vector (BitVec 64) 31)
    (rd rn : BitVec 5) (imm12 : BitVec 12) (hrn : rn.toNat < 31) :
    (IsaWitness.Release.Export.KitL1.addSubImmU true (⟨1, rd, rn, imm12, 0⟩ : AddSubImm.Fields)
      (snapRegs pc g sp 0#4)).1 = g[rn.toNat] - BitVec.ofNat 64 imm12.toNat := by
  change (ArmFull.Functions.AddWithCarry (IsaWitness.Release.Export.KitL1.op64U rn (snapRegs pc g sp 0#4))
    (AddSubImm.opnd2 true (AddSubImm.immOf imm12 0#1)) (AddSubImm.cin true)).1 = _
  rw [IsaWitness.Release.Export.KitL1.awc_sub64]
  simp only [IsaWitness.Release.Export.KitL1.op64U, snapRegs, hrn, ↓reduceDIte, AddSubImm.immOf]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [Sail.BitVec.zeroExtend]

theorem subImm_sp_val (pc sp : BitVec 64) (g : Vector (BitVec 64) 31) (rd : BitVec 5)
    (imm12 : BitVec 12) :
    (IsaWitness.Release.Export.KitL1.addSubImmU true (⟨1, rd, 31, imm12, 0⟩ : AddSubImm.Fields)
      (snapRegs pc g sp 0#4)).1 = sp - BitVec.ofNat 64 imm12.toNat := by
  change (ArmFull.Functions.AddWithCarry (IsaWitness.Release.Export.KitL1.op64U 31#5 (snapRegs pc g sp 0#4))
    (AddSubImm.opnd2 true (AddSubImm.immOf imm12 0#1)) (AddSubImm.cin true)).1 = _
  rw [IsaWitness.Release.Export.KitL1.awc_sub64]
  simp only [IsaWitness.Release.Export.KitL1.op64U, snapRegs, AddSubImm.immOf]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [Sail.BitVec.zeroExtend]

theorem range_sub_disj {base : BitVec 64} {total : Nat} (hlow : base.toNat + total ≤ 2 ^ 55)
    {off1 len1 off2 len2 : Nat} (ho1 : off1 + len1 ≤ total) (ho2 : off2 + len2 ≤ total)
    (hsep : off1 + len1 ≤ off2 ∨ off2 + len2 ≤ off1) :
    DisjointRange (base + BitVec.ofNat 64 off1) len1 (base + BitVec.ofNat 64 off2) len2 := by
  intro q ⟨j1, hj1, hq1⟩ ⟨j2, hj2, hq2⟩
  have heq : base + BitVec.ofNat 64 off1 + BitVec.ofNat 64 j1 =
      base + BitVec.ofNat 64 off2 + BitVec.ofNat 64 j2 := hq1.symm.trans hq2
  have hnat := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
  omega

theorem inRange_sub {base : BitVec 64} {off len total : Nat} (ho : off + len ≤ total)
    {q : BitVec 64} (hq : InRange (base + BitVec.ofNat 64 off) len q) :
    InRange base total q := by
  obtain ⟨j, hj, rfl⟩ := hq
  refine ⟨off + j, by omega, ?_⟩
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem untagged_of_inRange {base : BitVec 64} {n : Nat} (hlow : base.toNat + n ≤ 2 ^ 55)
    {va : BitVec 64} (h : InRange base n va) : Untagged va := by
  obtain ⟨j, hj, hva⟩ := h
  subst hva
  refine CertiFFI.Card.Rules.Release.Export.KitMem.Untagged.of_lt ?_
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem feMemAt_of_memAgree_all {s t : State} {ptr : BitVec 64} {v : Limbs4}
    {P : BitVec 64 → Prop} (hf : FeMemAt s ptr v)
    (hag : MemAgreeOn P s t)
    (hin : ∀ va, InRange ptr 32 va → P va) :
    FeMemAt t ptr v := by
  refine feMemAt_frame hf hag ?_ ?_ ?_ ?_
  · intro j hj; exact hin _ ⟨j, by omega, rfl⟩
  · intro j hj; exact hin _ ⟨8 + j, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩
  · intro j hj; exact hin _ ⟨16 + j, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩
  · intro j hj; exact hin _ ⟨24 + j, by omega, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩

/-- A `BlSite` call lifted over an opaque pre-state `s_entry` (no `OpStep.atState` needed!). -/
theorem stepBlCallOpaque {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {callPC targetPC : BitVec 64} {s₀ : State} {Q : State → State → Prop}
    (site : BlSite E callPC targetPC)
    (hCallee : ∀ s_entry s_pre : State,
      Walks (seeReset s₀) (seeReset s_entry) →
      atState s₀ (s_entry.regs.gpr.set 30 (callPC + 4#64) (by decide))
        s_entry.regs.SP_EL0 none (el0ReadByte? (seeReset s_entry)) s_pre →
      Contract E targetPC (callPC + 4#64) (fun s => s = s_pre) (fun t => Q s_entry t)) :
    Contract E callPC (callPC + 4#64)
      (fun s => Walks (seeReset s₀) (seeReset s))
      (fun t => ∃ s_entry, Walks (seeReset s₀) (seeReset s_entry) ∧ Q s_entry t ∧
        Walks (seeReset s₀) (seeReset t)) := by
  intro s hAt hW
  have hSt : atState s₀ s.regs.gpr s.regs.SP_EL0 none (el0ReadByte? (seeReset s)) s :=
    atState_of_walk hW
  have hBl := stepBlSnap good det (s₀ := s₀) (g := s.regs.gpr) (sp := s.regs.SP_EL0)
    (fl := none) (V := el0ReadByte? (seeReset s))
    site.x site.mem site.targetMem site.hw site.nr site.cf site.enc site.htarget
  obtain ⟨n1, s_pre, r1, hAt1, hSt1⟩ := hBl s hAt hSt
  obtain ⟨n2, t, r2, hAt2, hQ⟩ := hCallee s s_pre hW hSt1 s_pre hAt1 rfl
  exact ⟨n1 + n2, t, r1.append r2, hAt2, s, hW, hQ, hSt1.1.trans r2.walk⟩

/-! ## Generic Opaque `BL` Call Wrappers for `FeCallees` (Preserving `x19..x29`, `SP`, and Framing) -/

theorem call_fe_isZero {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {callPC pc : BitVec 64} {stk : Nat} {pre : BitVec 64 → State → Prop}
    (site : BlSite E callPC pc)
    (hCallee : FeIsZeroCalleeContract E pc stk pre)
    (s₀ s_entry : State) (aPtr : BitVec 64) (a : Limbs4) (P : BitVec 64 → Prop)
    (hW : Walks (seeReset s₀) (seeReset s_entry))
    (hALow : aPtr.toNat + 32 ≤ 2 ^ 55)
    (hP_scr : ∀ va, P va → ¬ InStackScratch s_entry.regs.SP_EL0 stk va)
    (hPre : ∀ s_pre, Walks (seeReset s₀) (seeReset s_pre) → (∃ w, E.code (gprAt s_pre 30) w) →
      s_pre.regs.SP_EL0 = s_entry.regs.SP_EL0 → pre aPtr s_pre)
    (h0 : gprAt s_entry 0 = aPtr) (hA : FeMemAt s_entry aPtr a) :
    Contract E callPC (callPC + 4#64) (fun s => s = s_entry)
      (fun t =>
        Walks (seeReset s₀) (seeReset t) ∧
        gprAt t 0 = (if a.val % secpP == 0 then 1#64 else 0#64) ∧
        t.regs.SP_EL0 = s_entry.regs.SP_EL0 ∧
        (∀ i, 19 ≤ i → i ≤ 29 → gprAt t i = gprAt s_entry i) ∧
        MemAgreeOn (fun q => Untagged q ∧ P q) s_entry t) := by
  intro s hAt hsEq; subst s
  have cCall := stepBlCall good det site
    (s₀ := s₀) (g := s_entry.regs.gpr) (sp := s_entry.regs.SP_EL0)
    (fl := none) (V := el0ReadByte? (seeReset s_entry))
    (Q := fun s_pre t =>
      gprAt t 0 = (if a.val % secpP == 0 then 1#64 else 0#64) ∧
      CalleeSavedEq s_pre t ∧ MemAgreeOn (fun q => Untagged q ∧ P q) s_pre t)
    (fun s_pre hSt_pre => by
      have hsp_pre : s_pre.regs.SP_EL0 = s_entry.regs.SP_EL0 := hSt_pre.2.2.1
      have hagree : MemAgreeOn (fun q => Untagged q) s_entry s_pre := by
        intro q hu; rw [el0ReadByte_of_atState hSt_pre hu, el0ReadByte_seeReset]
      have hA' := feMemAt_of_memAgree_all hA hagree (fun va h => untagged_of_inRange hALow h)
      have hc := hCallee s_pre (callPC + 4#64) aPtr a (fun q => Untagged q ∧ P q) (fun _ h => h.1) (fun va h => by rw [hsp_pre]; exact hP_scr va h.2)
      refine Contract.conseq (fun s' hs' => ?_) hc (fun _ hq => hq)
      subst s'
      refine ⟨rfl, hPre s_pre hSt_pre.1 (by rw [gprAt_of_atState hSt_pre (by decide), Vector.getElem_set_self]; exact site.resume) hsp_pre, ?_, ?_, hA'⟩
      · rw [gprAt_of_atState hSt_pre (by decide), getElem_set_ne _ (by decide) (by decide) (by decide),
            ← gprAt_eq_getElem (by decide)]; exact h0
      · rw [gprAt_of_atState hSt_pre (by decide)]; simp)
  obtain ⟨nc, t, rc, hAt', s_pre, hSt_pre, ⟨hRes, hCS, hMem⟩, hWt⟩ := cCall s_entry hAt (atState_of_walk hW)
  refine ⟨nc, t, rc, hAt', hWt, hRes, hCS.2.trans hSt_pre.2.2.1, ?_, ?_⟩
  · intro i hlo hhi; have hi : i < 31 := by omega
    have hcs := hCS.1 i hlo (by omega)
    rw [gprAt_of_atState hSt_pre hi, getElem_set_ne _ (by decide) hi (by omega), ← gprAt_eq_getElem hi] at hcs
    exact hcs
  · intro q ⟨hu, hq⟩; rw [hMem q ⟨hu,hq⟩, el0ReadByte_of_atState hSt_pre hu, el0ReadByte_seeReset]

theorem call_fe_inv {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {callPC pc : BitVec 64} {stk : Nat} {pre : BitVec 64 → BitVec 64 → State → Prop}
    (site : BlSite E callPC pc)
    (hCallee : FeInvCalleeContract E pc stk pre)
    (s₀ s_entry : State) (rPtr aPtr : BitVec 64) (a : Limbs4) (P : BitVec 64 → Prop)
    (hW : Walks (seeReset s₀) (seeReset s_entry))
    (hALow : aPtr.toNat + 32 ≤ 2 ^ 55)
    (hP_r : ∀ va, P va → ¬ InRange rPtr 32 va)
    (hP_scr : ∀ va, P va → ¬ InStackScratch s_entry.regs.SP_EL0 stk va)
    (hPre : ∀ s_pre, Walks (seeReset s₀) (seeReset s_pre) → (∃ w, E.code (gprAt s_pre 30) w) →
      s_pre.regs.SP_EL0 = s_entry.regs.SP_EL0 → pre rPtr aPtr s_pre)
    (h0 : gprAt s_entry 0 = rPtr) (h1 : gprAt s_entry 1 = aPtr) (hA : FeMemAt s_entry aPtr a) :
    Contract E callPC (callPC + 4#64) (fun s => s = s_entry)
      (fun t =>
        Walks (seeReset s₀) (seeReset t) ∧
        (∃ out : Limbs4, FeMemAt t rPtr out ∧ FeCanonical out ∧
          (a.val % secpP = 0 → out.val % secpP = 0) ∧
          (a.val % secpP ≠ 0 → (a.val * out.val) % secpP = 1)) ∧
        t.regs.SP_EL0 = s_entry.regs.SP_EL0 ∧
        (∀ i, 19 ≤ i → i ≤ 29 → gprAt t i = gprAt s_entry i) ∧
        MemAgreeOn (fun q => Untagged q ∧ P q) s_entry t) := by
  intro s hAt hsEq; subst s
  have cCall := stepBlCall good det site
    (s₀ := s₀) (g := s_entry.regs.gpr) (sp := s_entry.regs.SP_EL0)
    (fl := none) (V := el0ReadByte? (seeReset s_entry))
    (Q := fun s_pre t =>
      (∃ out : Limbs4, FeMemAt t rPtr out ∧ FeCanonical out ∧
        (a.val % secpP = 0 → out.val % secpP = 0) ∧
        (a.val % secpP ≠ 0 → (a.val * out.val) % secpP = 1)) ∧
      CalleeSavedEq s_pre t ∧ MemAgreeOn (fun q => Untagged q ∧ P q) s_pre t)
    (fun s_pre hSt_pre => by
      have hsp_pre : s_pre.regs.SP_EL0 = s_entry.regs.SP_EL0 := hSt_pre.2.2.1
      have hagree : MemAgreeOn (fun q => Untagged q) s_entry s_pre := by
        intro q hu; rw [el0ReadByte_of_atState hSt_pre hu, el0ReadByte_seeReset]
      have hA' := feMemAt_of_memAgree_all hA hagree (fun va h => untagged_of_inRange hALow h)
      have hc := hCallee s_pre (callPC + 4#64) rPtr aPtr a (fun q => Untagged q ∧ P q) (fun _ h => h.1) (fun q h => hP_r q h.2) (fun va h => by rw [hsp_pre]; exact hP_scr va h.2)
      refine Contract.conseq (fun s' hs' => ?_) hc (fun _ hq => hq)
      subst s'
      refine ⟨rfl, hPre s_pre hSt_pre.1 (by rw [gprAt_of_atState hSt_pre (by decide), Vector.getElem_set_self]; exact site.resume) hsp_pre, ?_, ?_, ?_, hA'⟩
      · rw [gprAt_of_atState hSt_pre (by decide), getElem_set_ne _ (by decide) (by decide) (by decide),
            ← gprAt_eq_getElem (by decide)]; exact h0
      · rw [gprAt_of_atState hSt_pre (by decide), getElem_set_ne _ (by decide) (by decide) (by decide),
            ← gprAt_eq_getElem (by decide)]; exact h1
      · rw [gprAt_of_atState hSt_pre (by decide)]; simp)
  obtain ⟨nc, t, rc, hAt', s_pre, hSt_pre, ⟨hRes, hCS, hMem⟩, hWt⟩ := cCall s_entry hAt (atState_of_walk hW)
  refine ⟨nc, t, rc, hAt', hWt, hRes, hCS.2.trans hSt_pre.2.2.1, ?_, ?_⟩
  · intro i hlo hhi; have hi : i < 31 := by omega
    have hcs := hCS.1 i hlo (by omega)
    rw [gprAt_of_atState hSt_pre hi, getElem_set_ne _ (by decide) hi (by omega), ← gprAt_eq_getElem hi] at hcs
    exact hcs
  · intro q ⟨hu, hq⟩; rw [hMem q ⟨hu,hq⟩, el0ReadByte_of_atState hSt_pre hu, el0ReadByte_seeReset]

theorem call_fe_sqr {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {callPC pc : BitVec 64} {stk : Nat} {pre : BitVec 64 → BitVec 64 → State → Prop}
    (site : BlSite E callPC pc)
    (hCallee : FeSqrCalleeContract E pc stk pre)
    (s₀ s_entry : State) (rPtr aPtr : BitVec 64) (a : Limbs4) (P : BitVec 64 → Prop)
    (hW : Walks (seeReset s₀) (seeReset s_entry))
    (hALow : aPtr.toNat + 32 ≤ 2 ^ 55)
    (hP_r : ∀ va, P va → ¬ InRange rPtr 32 va)
    (hP_scr : ∀ va, P va → ¬ InStackScratch s_entry.regs.SP_EL0 stk va)
    (hPre : ∀ s_pre, Walks (seeReset s₀) (seeReset s_pre) → (∃ w, E.code (gprAt s_pre 30) w) →
      s_pre.regs.SP_EL0 = s_entry.regs.SP_EL0 → pre rPtr aPtr s_pre)
    (h0 : gprAt s_entry 0 = rPtr) (h1 : gprAt s_entry 1 = aPtr) (hA : FeMemAt s_entry aPtr a) :
    Contract E callPC (callPC + 4#64) (fun s => s = s_entry)
      (fun t =>
        Walks (seeReset s₀) (seeReset t) ∧
        (∃ out : Limbs4, FeMemAt t rPtr out ∧ FeCanonical out ∧ out.val % secpP = (a.val * a.val) % secpP) ∧
        t.regs.SP_EL0 = s_entry.regs.SP_EL0 ∧
        (∀ i, 19 ≤ i → i ≤ 29 → gprAt t i = gprAt s_entry i) ∧
        MemAgreeOn (fun q => Untagged q ∧ P q) s_entry t) := by
  intro s hAt hsEq; subst s
  have cCall := stepBlCall good det site
    (s₀ := s₀) (g := s_entry.regs.gpr) (sp := s_entry.regs.SP_EL0)
    (fl := none) (V := el0ReadByte? (seeReset s_entry))
    (Q := fun s_pre t =>
      (∃ out : Limbs4, FeMemAt t rPtr out ∧ FeCanonical out ∧ out.val % secpP = (a.val * a.val) % secpP) ∧
      CalleeSavedEq s_pre t ∧ MemAgreeOn (fun q => Untagged q ∧ P q) s_pre t)
    (fun s_pre hSt_pre => by
      have hsp_pre : s_pre.regs.SP_EL0 = s_entry.regs.SP_EL0 := hSt_pre.2.2.1
      have hagree : MemAgreeOn (fun q => Untagged q) s_entry s_pre := by
        intro q hu; rw [el0ReadByte_of_atState hSt_pre hu, el0ReadByte_seeReset]
      have hA' := feMemAt_of_memAgree_all hA hagree (fun va h => untagged_of_inRange hALow h)
      have hc := hCallee s_pre (callPC + 4#64) rPtr aPtr a (fun q => Untagged q ∧ P q) (fun _ h => h.1) (fun q h => hP_r q h.2) (fun va h => by rw [hsp_pre]; exact hP_scr va h.2)
      refine Contract.conseq (fun s' hs' => ?_) hc (fun _ hq => hq)
      subst s'
      refine ⟨rfl, hPre s_pre hSt_pre.1 (by rw [gprAt_of_atState hSt_pre (by decide), Vector.getElem_set_self]; exact site.resume) hsp_pre, ?_, ?_, ?_, hA'⟩
      · rw [gprAt_of_atState hSt_pre (by decide), getElem_set_ne _ (by decide) (by decide) (by decide),
            ← gprAt_eq_getElem (by decide)]; exact h0
      · rw [gprAt_of_atState hSt_pre (by decide), getElem_set_ne _ (by decide) (by decide) (by decide),
            ← gprAt_eq_getElem (by decide)]; exact h1
      · rw [gprAt_of_atState hSt_pre (by decide)]; simp)
  obtain ⟨nc, t, rc, hAt', s_pre, hSt_pre, ⟨hRes, hCS, hMem⟩, hWt⟩ := cCall s_entry hAt (atState_of_walk hW)
  refine ⟨nc, t, rc, hAt', hWt, hRes, hCS.2.trans hSt_pre.2.2.1, ?_, ?_⟩
  · intro i hlo hhi; have hi : i < 31 := by omega
    have hcs := hCS.1 i hlo (by omega)
    rw [gprAt_of_atState hSt_pre hi, getElem_set_ne _ (by decide) hi (by omega), ← gprAt_eq_getElem hi] at hcs
    exact hcs
  · intro q ⟨hu, hq⟩; rw [hMem q ⟨hu,hq⟩, el0ReadByte_of_atState hSt_pre hu, el0ReadByte_seeReset]

theorem call_fe_mul {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {callPC pc : BitVec 64} {stk : Nat} {pre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop}
    (site : BlSite E callPC pc)
    (hCallee : FeMulCalleeContract E pc stk pre)
    (s₀ s_entry : State) (rPtr aPtr bPtr : BitVec 64) (a b : Limbs4) (P : BitVec 64 → Prop)
    (hW : Walks (seeReset s₀) (seeReset s_entry))
    (hALow : aPtr.toNat + 32 ≤ 2 ^ 55) (hBLow : bPtr.toNat + 32 ≤ 2 ^ 55)
    (hP_r : ∀ va, P va → ¬ InRange rPtr 32 va)
    (hP_scr : ∀ va, P va → ¬ InStackScratch s_entry.regs.SP_EL0 stk va)
    (hPre : ∀ s_pre, Walks (seeReset s₀) (seeReset s_pre) → (∃ w, E.code (gprAt s_pre 30) w) →
      s_pre.regs.SP_EL0 = s_entry.regs.SP_EL0 → pre rPtr aPtr bPtr s_pre)
    (h0 : gprAt s_entry 0 = rPtr) (h1 : gprAt s_entry 1 = aPtr) (h2 : gprAt s_entry 2 = bPtr)
    (hA : FeMemAt s_entry aPtr a) (hB : FeMemAt s_entry bPtr b) :
    Contract E callPC (callPC + 4#64) (fun s => s = s_entry)
      (fun t =>
        Walks (seeReset s₀) (seeReset t) ∧
        (∃ out : Limbs4, FeMemAt t rPtr out ∧ FeCanonical out ∧ out.val % secpP = (a.val * b.val) % secpP) ∧
        t.regs.SP_EL0 = s_entry.regs.SP_EL0 ∧
        (∀ i, 19 ≤ i → i ≤ 29 → gprAt t i = gprAt s_entry i) ∧
        MemAgreeOn (fun q => Untagged q ∧ P q) s_entry t) := by
  intro s hAt hsEq; subst s
  have cCall := stepBlCall good det site
    (s₀ := s₀) (g := s_entry.regs.gpr) (sp := s_entry.regs.SP_EL0)
    (fl := none) (V := el0ReadByte? (seeReset s_entry))
    (Q := fun s_pre t =>
      (∃ out : Limbs4, FeMemAt t rPtr out ∧ FeCanonical out ∧ out.val % secpP = (a.val * b.val) % secpP) ∧
      CalleeSavedEq s_pre t ∧ MemAgreeOn (fun q => Untagged q ∧ P q) s_pre t)
    (fun s_pre hSt_pre => by
      have hsp_pre : s_pre.regs.SP_EL0 = s_entry.regs.SP_EL0 := hSt_pre.2.2.1
      have hagree : MemAgreeOn (fun q => Untagged q) s_entry s_pre := by
        intro q hu; rw [el0ReadByte_of_atState hSt_pre hu, el0ReadByte_seeReset]
      have hA' := feMemAt_of_memAgree_all hA hagree (fun va h => untagged_of_inRange hALow h)
      have hB' := feMemAt_of_memAgree_all hB hagree (fun va h => untagged_of_inRange hBLow h)
      have hc := hCallee s_pre (callPC + 4#64) rPtr aPtr bPtr a b (fun q => Untagged q ∧ P q) (fun _ h => h.1) (fun q h => hP_r q h.2) (fun va h => by rw [hsp_pre]; exact hP_scr va h.2)
      refine Contract.conseq (fun s' hs' => ?_) hc (fun _ hq => hq)
      subst s'
      refine ⟨rfl, hPre s_pre hSt_pre.1 (by rw [gprAt_of_atState hSt_pre (by decide), Vector.getElem_set_self]; exact site.resume) hsp_pre, ?_, ?_, ?_, ?_, hA', hB'⟩
      · rw [gprAt_of_atState hSt_pre (by decide), getElem_set_ne _ (by decide) (by decide) (by decide),
            ← gprAt_eq_getElem (by decide)]; exact h0
      · rw [gprAt_of_atState hSt_pre (by decide), getElem_set_ne _ (by decide) (by decide) (by decide),
            ← gprAt_eq_getElem (by decide)]; exact h1
      · rw [gprAt_of_atState hSt_pre (by decide), getElem_set_ne _ (by decide) (by decide) (by decide),
            ← gprAt_eq_getElem (by decide)]; exact h2
      · rw [gprAt_of_atState hSt_pre (by decide)]; simp)
  obtain ⟨nc, t, rc, hAt', s_pre, hSt_pre, ⟨hRes, hCS, hMem⟩, hWt⟩ := cCall s_entry hAt (atState_of_walk hW)
  refine ⟨nc, t, rc, hAt', hWt, hRes, hCS.2.trans hSt_pre.2.2.1, ?_, ?_⟩
  · intro i hlo hhi; have hi : i < 31 := by omega
    have hcs := hCS.1 i hlo (by omega)
    rw [gprAt_of_atState hSt_pre hi, getElem_set_ne _ (by decide) hi (by omega), ← gprAt_eq_getElem hi] at hcs
    exact hcs
  · intro q ⟨hu, hq⟩; rw [hMem q ⟨hu,hq⟩, el0ReadByte_of_atState hSt_pre hu, el0ReadByte_seeReset]

theorem call_fe_norm {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {callPC pc : BitVec 64} {stk : Nat} {pre : BitVec 64 → State → Prop}
    (site : BlSite E callPC pc)
    (hCallee : FeNormCalleeContract E pc stk pre)
    (s₀ s_entry : State) (rPtr : BitVec 64) (a : Limbs4) (P : BitVec 64 → Prop)
    (hW : Walks (seeReset s₀) (seeReset s_entry))
    (hRLow : rPtr.toNat + 32 ≤ 2 ^ 55)
    (hP_r : ∀ va, P va → ¬ InRange rPtr 32 va)
    (hP_scr : ∀ va, P va → ¬ InStackScratch s_entry.regs.SP_EL0 stk va)
    (hPre : ∀ s_pre, Walks (seeReset s₀) (seeReset s_pre) → (∃ w, E.code (gprAt s_pre 30) w) →
      s_pre.regs.SP_EL0 = s_entry.regs.SP_EL0 → pre rPtr s_pre)
    (h0 : gprAt s_entry 0 = rPtr) (hA : FeMemAt s_entry rPtr a) :
    Contract E callPC (callPC + 4#64) (fun s => s = s_entry)
      (fun t =>
        Walks (seeReset s₀) (seeReset t) ∧
        (∃ out : Limbs4, FeMemAt t rPtr out ∧ FeCanonical out ∧ out.val % secpP = a.val % secpP) ∧
        t.regs.SP_EL0 = s_entry.regs.SP_EL0 ∧
        (∀ i, 19 ≤ i → i ≤ 29 → gprAt t i = gprAt s_entry i) ∧
        MemAgreeOn (fun q => Untagged q ∧ P q) s_entry t) := by
  intro s hAt hsEq; subst s
  have cCall := stepBlCall good det site
    (s₀ := s₀) (g := s_entry.regs.gpr) (sp := s_entry.regs.SP_EL0)
    (fl := none) (V := el0ReadByte? (seeReset s_entry))
    (Q := fun s_pre t =>
      (∃ out : Limbs4, FeMemAt t rPtr out ∧ FeCanonical out ∧ out.val % secpP = a.val % secpP) ∧
      CalleeSavedEq s_pre t ∧ MemAgreeOn (fun q => Untagged q ∧ P q) s_pre t)
    (fun s_pre hSt_pre => by
      have hsp_pre : s_pre.regs.SP_EL0 = s_entry.regs.SP_EL0 := hSt_pre.2.2.1
      have hagree : MemAgreeOn (fun q => Untagged q) s_entry s_pre := by
        intro q hu; rw [el0ReadByte_of_atState hSt_pre hu, el0ReadByte_seeReset]
      have hA' := feMemAt_of_memAgree_all hA hagree (fun va h => untagged_of_inRange hRLow h)
      have hc := hCallee s_pre (callPC + 4#64) rPtr a (fun q => Untagged q ∧ P q) (fun _ h => h.1) (fun q h => hP_r q h.2) (fun va h => by rw [hsp_pre]; exact hP_scr va h.2)
      refine Contract.conseq (fun s' hs' => ?_) hc (fun _ hq => hq)
      subst s'
      refine ⟨rfl, hPre s_pre hSt_pre.1 (by rw [gprAt_of_atState hSt_pre (by decide), Vector.getElem_set_self]; exact site.resume) hsp_pre, ?_, ?_, hA'⟩
      · rw [gprAt_of_atState hSt_pre (by decide), getElem_set_ne _ (by decide) (by decide) (by decide),
            ← gprAt_eq_getElem (by decide)]; exact h0
      · rw [gprAt_of_atState hSt_pre (by decide)]; simp)
  obtain ⟨nc, t, rc, hAt', s_pre, hSt_pre, ⟨hRes, hCS, hMem⟩, hWt⟩ := cCall s_entry hAt (atState_of_walk hW)
  refine ⟨nc, t, rc, hAt', hWt, hRes, hCS.2.trans hSt_pre.2.2.1, ?_, ?_⟩
  · intro i hlo hhi; have hi : i < 31 := by omega
    have hcs := hCS.1 i hlo (by omega)
    rw [gprAt_of_atState hSt_pre hi, getElem_set_ne _ (by decide) hi (by omega), ← gprAt_eq_getElem hi] at hcs
    exact hcs
  · intro q ⟨hu, hq⟩; rw [hMem q ⟨hu,hq⟩, el0ReadByte_of_atState hSt_pre hu, el0ReadByte_seeReset]

theorem call_fe_add {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {callPC pc : BitVec 64} {stk : Nat} {pre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop}
    (site : BlSite E callPC pc)
    (hCallee : FeAddCalleeContract E pc stk pre)
    (s₀ s_entry : State) (rPtr aPtr bPtr : BitVec 64) (a b : Limbs4) (P : BitVec 64 → Prop)
    (hW : Walks (seeReset s₀) (seeReset s_entry))
    (hALow : aPtr.toNat + 32 ≤ 2 ^ 55) (hBLow : bPtr.toNat + 32 ≤ 2 ^ 55)
    (hP_r : ∀ va, P va → ¬ InRange rPtr 32 va)
    (hP_scr : ∀ va, P va → ¬ InStackScratch s_entry.regs.SP_EL0 stk va)
    (hPre : ∀ s_pre, Walks (seeReset s₀) (seeReset s_pre) → (∃ w, E.code (gprAt s_pre 30) w) →
      s_pre.regs.SP_EL0 = s_entry.regs.SP_EL0 → pre rPtr aPtr bPtr s_pre)
    (h0 : gprAt s_entry 0 = rPtr) (h1 : gprAt s_entry 1 = aPtr) (h2 : gprAt s_entry 2 = bPtr)
    (hA : FeMemAt s_entry aPtr a) (hB : FeMemAt s_entry bPtr b)
    (hCA : FeCanonical a) (hCB : FeCanonical b) :
    Contract E callPC (callPC + 4#64) (fun s => s = s_entry)
      (fun t =>
        Walks (seeReset s₀) (seeReset t) ∧
        (∃ out : Limbs4, FeMemAt t rPtr out ∧ FeCanonical out ∧ out.val % secpP = (a.val + b.val) % secpP) ∧
        t.regs.SP_EL0 = s_entry.regs.SP_EL0 ∧
        (∀ i, 19 ≤ i → i ≤ 29 → gprAt t i = gprAt s_entry i) ∧
        MemAgreeOn (fun q => Untagged q ∧ P q) s_entry t) := by
  intro s hAt hsEq; subst s
  have cCall := stepBlCall good det site
    (s₀ := s₀) (g := s_entry.regs.gpr) (sp := s_entry.regs.SP_EL0)
    (fl := none) (V := el0ReadByte? (seeReset s_entry))
    (Q := fun s_pre t =>
      (∃ out : Limbs4, FeMemAt t rPtr out ∧ FeCanonical out ∧ out.val % secpP = (a.val + b.val) % secpP) ∧
      CalleeSavedEq s_pre t ∧ MemAgreeOn (fun q => Untagged q ∧ P q) s_pre t)
    (fun s_pre hSt_pre => by
      have hsp_pre : s_pre.regs.SP_EL0 = s_entry.regs.SP_EL0 := hSt_pre.2.2.1
      have hagree : MemAgreeOn (fun q => Untagged q) s_entry s_pre := by
        intro q hu; rw [el0ReadByte_of_atState hSt_pre hu, el0ReadByte_seeReset]
      have hA' := feMemAt_of_memAgree_all hA hagree (fun va h => untagged_of_inRange hALow h)
      have hB' := feMemAt_of_memAgree_all hB hagree (fun va h => untagged_of_inRange hBLow h)
      have hc := hCallee s_pre (callPC + 4#64) rPtr aPtr bPtr a b (fun q => Untagged q ∧ P q) hCA hCB (fun _ h => h.1) (fun q h => hP_r q h.2) (fun va h => by rw [hsp_pre]; exact hP_scr va h.2)
      refine Contract.conseq (fun s' hs' => ?_) hc (fun _ hq => hq)
      subst s'
      refine ⟨rfl, hPre s_pre hSt_pre.1 (by rw [gprAt_of_atState hSt_pre (by decide), Vector.getElem_set_self]; exact site.resume) hsp_pre, ?_, ?_, ?_, ?_, hA', hB'⟩
      · rw [gprAt_of_atState hSt_pre (by decide), getElem_set_ne _ (by decide) (by decide) (by decide),
            ← gprAt_eq_getElem (by decide)]; exact h0
      · rw [gprAt_of_atState hSt_pre (by decide), getElem_set_ne _ (by decide) (by decide) (by decide),
            ← gprAt_eq_getElem (by decide)]; exact h1
      · rw [gprAt_of_atState hSt_pre (by decide), getElem_set_ne _ (by decide) (by decide) (by decide),
            ← gprAt_eq_getElem (by decide)]; exact h2
      · rw [gprAt_of_atState hSt_pre (by decide)]; simp)
  obtain ⟨nc, t, rc, hAt', s_pre, hSt_pre, ⟨hRes, hCS, hMem⟩, hWt⟩ := cCall s_entry hAt (atState_of_walk hW)
  refine ⟨nc, t, rc, hAt', hWt, hRes, hCS.2.trans hSt_pre.2.2.1, ?_, ?_⟩
  · intro i hlo hhi; have hi : i < 31 := by omega
    have hcs := hCS.1 i hlo (by omega)
    rw [gprAt_of_atState hSt_pre hi, getElem_set_ne _ (by decide) hi (by omega), ← gprAt_eq_getElem hi] at hcs
    exact hcs
  · intro q ⟨hu, hq⟩; rw [hMem q ⟨hu,hq⟩, el0ReadByte_of_atState hSt_pre hu, el0ReadByte_seeReset]

theorem call_fe_sub {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {callPC pc : BitVec 64} {stk : Nat} {pre : BitVec 64 → BitVec 64 → BitVec 64 → State → Prop}
    (site : BlSite E callPC pc)
    (hCallee : FeSubCalleeContract E pc stk pre)
    (s₀ s_entry : State) (rPtr aPtr bPtr : BitVec 64) (a b : Limbs4) (P : BitVec 64 → Prop)
    (hW : Walks (seeReset s₀) (seeReset s_entry))
    (hALow : aPtr.toNat + 32 ≤ 2 ^ 55) (hBLow : bPtr.toNat + 32 ≤ 2 ^ 55)
    (hP_r : ∀ va, P va → ¬ InRange rPtr 32 va)
    (hP_scr : ∀ va, P va → ¬ InStackScratch s_entry.regs.SP_EL0 stk va)
    (hPre : ∀ s_pre, Walks (seeReset s₀) (seeReset s_pre) → (∃ w, E.code (gprAt s_pre 30) w) →
      s_pre.regs.SP_EL0 = s_entry.regs.SP_EL0 → pre rPtr aPtr bPtr s_pre)
    (h0 : gprAt s_entry 0 = rPtr) (h1 : gprAt s_entry 1 = aPtr) (h2 : gprAt s_entry 2 = bPtr)
    (hA : FeMemAt s_entry aPtr a) (hB : FeMemAt s_entry bPtr b)
    (hCA : FeCanonical a) (hCB : FeCanonical b) :
    Contract E callPC (callPC + 4#64) (fun s => s = s_entry)
      (fun t =>
        Walks (seeReset s₀) (seeReset t) ∧
        (∃ out : Limbs4, FeMemAt t rPtr out ∧ FeCanonical out ∧ (out.val + b.val) % secpP = a.val % secpP) ∧
        t.regs.SP_EL0 = s_entry.regs.SP_EL0 ∧
        (∀ i, 19 ≤ i → i ≤ 29 → gprAt t i = gprAt s_entry i) ∧
        MemAgreeOn (fun q => Untagged q ∧ P q) s_entry t) := by
  intro s hAt hsEq; subst s
  have cCall := stepBlCall good det site
    (s₀ := s₀) (g := s_entry.regs.gpr) (sp := s_entry.regs.SP_EL0)
    (fl := none) (V := el0ReadByte? (seeReset s_entry))
    (Q := fun s_pre t =>
      (∃ out : Limbs4, FeMemAt t rPtr out ∧ FeCanonical out ∧ (out.val + b.val) % secpP = a.val % secpP) ∧
      CalleeSavedEq s_pre t ∧ MemAgreeOn (fun q => Untagged q ∧ P q) s_pre t)
    (fun s_pre hSt_pre => by
      have hsp_pre : s_pre.regs.SP_EL0 = s_entry.regs.SP_EL0 := hSt_pre.2.2.1
      have hagree : MemAgreeOn (fun q => Untagged q) s_entry s_pre := by
        intro q hu; rw [el0ReadByte_of_atState hSt_pre hu, el0ReadByte_seeReset]
      have hA' := feMemAt_of_memAgree_all hA hagree (fun va h => untagged_of_inRange hALow h)
      have hB' := feMemAt_of_memAgree_all hB hagree (fun va h => untagged_of_inRange hBLow h)
      have hc := hCallee s_pre (callPC + 4#64) rPtr aPtr bPtr a b (fun q => Untagged q ∧ P q) hCA hCB (fun _ h => h.1) (fun q h => hP_r q h.2) (fun va h => by rw [hsp_pre]; exact hP_scr va h.2)
      refine Contract.conseq (fun s' hs' => ?_) hc (fun _ hq => hq)
      subst s'
      refine ⟨rfl, hPre s_pre hSt_pre.1 (by rw [gprAt_of_atState hSt_pre (by decide), Vector.getElem_set_self]; exact site.resume) hsp_pre, ?_, ?_, ?_, ?_, hA', hB'⟩
      · rw [gprAt_of_atState hSt_pre (by decide), getElem_set_ne _ (by decide) (by decide) (by decide),
            ← gprAt_eq_getElem (by decide)]; exact h0
      · rw [gprAt_of_atState hSt_pre (by decide), getElem_set_ne _ (by decide) (by decide) (by decide),
            ← gprAt_eq_getElem (by decide)]; exact h1
      · rw [gprAt_of_atState hSt_pre (by decide), getElem_set_ne _ (by decide) (by decide) (by decide),
            ← gprAt_eq_getElem (by decide)]; exact h2
      · rw [gprAt_of_atState hSt_pre (by decide)]; simp)
  obtain ⟨nc, t, rc, hAt', s_pre, hSt_pre, ⟨hRes, hCS, hMem⟩, hWt⟩ := cCall s_entry hAt (atState_of_walk hW)
  refine ⟨nc, t, rc, hAt', hWt, hRes, hCS.2.trans hSt_pre.2.2.1, ?_, ?_⟩
  · intro i hlo hhi; have hi : i < 31 := by omega
    have hcs := hCS.1 i hlo (by omega)
    rw [gprAt_of_atState hSt_pre hi, getElem_set_ne _ (by decide) hi (by omega), ← gprAt_eq_getElem hi] at hcs
    exact hcs
  · intro q ⟨hu, hq⟩; rw [hMem q ⟨hu,hq⟩, el0ReadByte_of_atState hSt_pre hu, el0ReadByte_seeReset]

/-! ## Helper: Call `ct_fe_cmov` From Any Opaque Pre-Call State -/

theorem call_fe_cmov {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {callPC feCmovPC : BitVec 64} {feCmovStack : Nat}
    {feCmovPre : BitVec 64 → BitVec 64 → State → Prop}
    (site : BlSite E callPC feCmovPC)
    (hFeCmov : FeCmovCalleeContract E feCmovPC feCmovStack feCmovPre)
    (s₀ s_entry : State) (dstPtr srcPtr flag : BitVec 64) (dst src : Limbs4)
    (P : BitVec 64 → Prop)
    (hW : Walks (seeReset s₀) (seeReset s_entry))
    (hDstLow : dstPtr.toNat + 32 ≤ 2 ^ 55) (hSrcLow : srcPtr.toNat + 32 ≤ 2 ^ 55)
    (hP_dst : ∀ va, P va → ¬ InRange dstPtr 32 va)
    (hP_scr : ∀ va, P va → ¬ InStackScratch s_entry.regs.SP_EL0 feCmovStack va)
    (hFePre : ∀ s_pre, Walks (seeReset s₀) (seeReset s_pre) → (∃ w, E.code (gprAt s_pre 30) w) →
      s_pre.regs.SP_EL0 = s_entry.regs.SP_EL0 → feCmovPre dstPtr srcPtr s_pre)
    (h0 : gprAt s_entry 0 = dstPtr) (h1 : gprAt s_entry 1 = srcPtr) (h2 : gprAt s_entry 2 = flag)
    (hDst : FeMemAt s_entry dstPtr dst) (hSrc : FeMemAt s_entry srcPtr src) :
    Contract E callPC (callPC + 4#64) (fun s => s = s_entry)
      (fun t =>
        Walks (seeReset s₀) (seeReset t) ∧
        FeMemAt t dstPtr (feCmovVal dst src flag) ∧
        t.regs.SP_EL0 = s_entry.regs.SP_EL0 ∧
        (∀ i, 19 ≤ i → i ≤ 28 → gprAt t i = gprAt s_entry i) ∧
        MemAgreeOn (fun q => Untagged q ∧ P q) s_entry t) := by
  intro s hAt hsEq; subst s
  have cCall := stepBlCall good det site
    (s₀ := s₀) (g := s_entry.regs.gpr) (sp := s_entry.regs.SP_EL0)
    (fl := none) (V := el0ReadByte? (seeReset s_entry))
    (Q := fun s_pre t =>
      FeMemAt t dstPtr (feCmovVal dst src flag) ∧
      CalleeSavedEq s_pre t ∧
      MemAgreeOn (fun q => Untagged q ∧ P q) s_pre t)
    (fun s_pre hSt_pre => by
      have hsp_pre : s_pre.regs.SP_EL0 = s_entry.regs.SP_EL0 := hSt_pre.2.2.1
      have hagree : MemAgreeOn (fun q => Untagged q) s_entry s_pre := by
        intro q hu; rw [el0ReadByte_of_atState hSt_pre hu, el0ReadByte_seeReset]
      have hDst' : FeMemAt s_pre dstPtr dst :=
        feMemAt_of_memAgree_all hDst hagree (fun va h => untagged_of_inRange hDstLow h)
      have hSrc' : FeMemAt s_pre srcPtr src :=
        feMemAt_of_memAgree_all hSrc hagree (fun va h => untagged_of_inRange hSrcLow h)
      have hc := hFeCmov s_pre (callPC + 4#64) dstPtr srcPtr flag dst src (fun q => Untagged q ∧ P q) (fun _ h => h.1)
        (fun q h => hP_dst q h.2) (fun va h => by rw [hsp_pre]; exact hP_scr va h.2)
      refine Contract.conseq (fun s' hs' => ?_) hc (fun _ hq => hq)
      subst s'
      refine ⟨rfl, hFePre s_pre hSt_pre.1 (by rw [gprAt_of_atState hSt_pre (by decide), Vector.getElem_set_self]; exact site.resume) hsp_pre, ?_, ?_, ?_, ?_, hDst', hSrc'⟩
      · rw [gprAt_of_atState hSt_pre (by decide), getElem_set_ne _ (by decide) (by decide) (by decide),
            ← gprAt_eq_getElem (by decide)]; exact h0
      · rw [gprAt_of_atState hSt_pre (by decide), getElem_set_ne _ (by decide) (by decide) (by decide),
            ← gprAt_eq_getElem (by decide)]; exact h1
      · rw [gprAt_of_atState hSt_pre (by decide), getElem_set_ne _ (by decide) (by decide) (by decide),
            ← gprAt_eq_getElem (by decide)]; exact h2
      · rw [gprAt_of_atState hSt_pre (by decide)]; simp)
  obtain ⟨nc, t, rc, hAt', s_pre, hSt_pre, ⟨hFe, hCS, hMem⟩, hWt⟩ :=
    cCall s_entry hAt (atState_of_walk hW)
  refine ⟨nc, t, rc, hAt', hWt, hFe, hCS.2.trans hSt_pre.2.2.1, ?_, ?_⟩
  · intro i hlo hhi
    have hi : i < 31 := by omega
    have hcs := hCS.1 i hlo (by omega)
    rw [gprAt_of_atState hSt_pre hi, getElem_set_ne _ (by decide) hi (by omega),
        ← gprAt_eq_getElem hi] at hcs
    exact hcs
  · intro q ⟨hu, hq⟩
    rw [hMem q ⟨hu,hq⟩, el0ReadByte_of_atState hSt_pre hu, el0ReadByte_seeReset]

end CertiFFI.Programs.Signer.Function.CTKernel.EC
end
