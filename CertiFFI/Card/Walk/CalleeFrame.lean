/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunWalkCalleeFrame
public import CertiFFI.Card.Walk.OpStep

/-! Shared generic transitive stack-budget and per-call-site `BL`/`RET` composition helpers
(D2988) for CT kernel callee contracts (FE, EC, Scalar, ECDSA).

* `StackBudget E s spBot size` packages 16-byte-aligned read/write/normal/low/tag-closed
  permissions on a contiguous stack region `[spBot, spBot + size)` covering both a caller's
  own frame `[sp1, sp1 + ownFrame)` and its transitive callee scratch `[sp1 - calleeDepth, sp1)`.
* `BlSite` + `compose_bl_call` composes a relocated `BL` instruction directly with a callee
  `Region.Contract E targetPC (pc + 4#64) CalleePre CalleePost`, supplying `At E targetPC v`
  and `Walks (seeReset u) (seeReset v)` to the per-call-site precondition implication.
* `RetSite` + `compose_ret` closes a pre-`RET` contract `Contract E entry retSite Pre Mid`
  through `RET X30` (`0xd65f03c0#32`) to a full call-to-LR `Contract E entry retPC Pre Post`. -/

open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (btLocs)
open IsaWitness.Release.Export.Walk.CalleeFrame (retX30Fields)
open IsaWitness.Release.Export.KitMem (InFoot TagEq untag)
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.CalleeFrame
open CertiFFI.Card.Walk
open CertiFFI.Card.Walk.Region
open CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Walk.Site
open CertiFFI.Card.Rules.Release.Export
open KitMem S3Rebuild S3RebuildCfg SvebM1b CycleKeepsUser
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open Sail ArmFull
set_option autoImplicit false
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

/-! ### 1. Transitive stack-budget permissions (`StackBudget`) -/

/-- Contiguous 16-byte-aligned stack region `[spBot, spBot + size)` with full read/write,
normal-memory, low-VA, and `E.writes` permissions. For a function with post-prologue `sp1`,
own frame `ownFrame`, and transitive callee depth `calleeDepth`, instantiate at
`spBot := sp1 - BitVec.ofNat 64 calleeDepth`, `size := calleeDepth + ownFrame`. -/
structure StackBudget (E : Env) (s : State) (spBot : BitVec 64) (size : Nat) : Prop where
  alignBot : Mem.Store.isAligned spBot 16 = true
  alignBits : ∀ k, 16 * k ≤ size →
    (spBot + BitVec.ofNat 64 (16 * k) != ArmFull.Functions.Align_bits (spBot + BitVec.ofNat 64 (16 * k)) 16) = false
  normal : ∀ j < size, NormalLeaf (seeReset s) (spBot + BitVec.ofNat 64 j)
  w16 : ∀ k, 16 * k + 16 ≤ size → StoreAccess s (spBot + BitVec.ofNat 64 (16 * k)) 16
  low : spBot.toNat + size ≤ 2 ^ 55
  inW : ∀ q, InFoot spBot size q → TagClosed E.writes q

private theorem bv_add_ofNat_add (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem bv_sub_add_cancel (sp1 : BitVec 64) (d : Nat) :
    sp1 - BitVec.ofNat 64 d + BitVec.ofNat 64 d = sp1 := by
  bv_omega

private theorem bv_sub_add_sub (sp1 : BitVec 64) {d1 d2 : Nat} (hle : d2 ≤ d1) :
    sp1 - BitVec.ofNat 64 d1 + BitVec.ofNat 64 (d1 - d2) = sp1 - BitVec.ofNat 64 d2 := by
  have h1 : BitVec.ofNat 64 (d1 - d2) + BitVec.ofNat 64 d2 = BitVec.ofNat 64 d1 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : d1 - d2 + d2 = d1 := by omega
    rw [← Nat.add_mod, this]
  rw [← h1]
  bv_omega

theorem inFoot_sub_window {ptr : BitVec 64} {off m n : Nat} (hm : off + m ≤ n)
    {q : BitVec 64} (hq : InFoot (ptr + BitVec.ofNat 64 off) m q) :
    InFoot ptr n q := by
  obtain ⟨j, hj, heq⟩ := hq
  exact ⟨off + j, by omega, by rwa [bv_add_ofNat_add] at heq⟩

theorem StackBudget.carry {E : Env} {s t : State} {spBot : BitVec 64} {size : Nat}
    (h : StackBudget E s spBot size) (w : Walks (seeReset s) (seeReset t)) :
    StackBudget E t spBot size where
  alignBot := h.alignBot
  alignBits := h.alignBits
  normal := fun j hj => w.normal (h.normal j hj)
  w16 := fun k hk => (h.w16 k hk).carry w
  low := h.low
  inW := h.inW

theorem StackBudget.align16_at {E : Env} {s : State} {spBot : BitVec 64} {size : Nat}
    (h : StackBudget E s spBot size) (k : Nat) :
    Mem.Store.isAligned (spBot + BitVec.ofNat 64 (16 * k)) 16 = true := by
  have hal := h.alignBot
  unfold Mem.Store.isAligned at hal ⊢
  simp only [beq_iff_eq] at hal ⊢
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h1 : 16 ∣ 2 ^ 64 := ⟨2 ^ 60, by decide⟩
  rw [Nat.mod_mod_of_dvd _ h1]
  omega

theorem StackBudget.align8_at {E : Env} {s : State} {spBot : BitVec 64} {size : Nat}
    (h : StackBudget E s spBot size) (k : Nat) :
    Mem.Store.isAligned (spBot + BitVec.ofNat 64 (8 * k)) 8 = true := by
  have hal := h.alignBot
  unfold Mem.Store.isAligned at hal ⊢
  simp only [beq_iff_eq] at hal ⊢
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h1 : 8 ∣ 2 ^ 64 := ⟨2 ^ 61, by decide⟩
  rw [Nat.mod_mod_of_dvd _ h1]
  omega

theorem StackBudget.inW16 {E : Env} {s : State} {spBot : BitVec 64} {size : Nat}
    (h : StackBudget E s spBot size) {k : Nat} (hk : 16 * k + 16 ≤ size) :
    ∀ q, InFoot (spBot + BitVec.ofNat 64 (16 * k)) 16 q → TagClosed E.writes q :=
  fun q hq => h.inW q (inFoot_sub_window hk hq)

theorem StackBudget.write16 {E : Env} {s : State} {spBot : BitVec 64} {size : Nat}
    (h : StackBudget E s spBot size) {k : Nat} (hk : 16 * k + 16 ≤ size) :
    WriteOK E s (spBot + BitVec.ofNat 64 (16 * k)) 16 :=
  ⟨h.w16 k hk, h.inW16 hk⟩

theorem StackBudget.writeNormal16 {E : Env} {s : State} {spBot : BitVec 64} {size : Nat}
    (h : StackBudget E s spBot size) {k : Nat} (hk : 16 * k + 16 ≤ size) :
    WriteNormalOK E s (spBot + BitVec.ofNat 64 (16 * k)) 16 :=
  ⟨h.write16 hk, fun j hj => by rw [bv_add_ofNat_add]; exact h.normal (16 * k + j) (by omega)⟩

/-- Extract a 16-byte-aligned sub-budget `[spBot + 16*m, spBot + 16*m + subSize)`. -/
theorem StackBudget.sub {E : Env} {s : State} {spBot : BitVec 64} {size : Nat}
    (h : StackBudget E s spBot size) (m subSize : Nat) (hfit : 16 * m + subSize ≤ size) :
    StackBudget E s (spBot + BitVec.ofNat 64 (16 * m)) subSize where
  alignBot := h.align16_at m
  alignBits := fun k hk => by
    rw [bv_add_ofNat_add, show 16 * m + 16 * k = 16 * (m + k) by omega]
    exact h.alignBits (m + k) (by omega)
  normal := fun j hj => by
    rw [bv_add_ofNat_add]; exact h.normal (16 * m + j) (by omega)
  w16 := fun k hk => by
    rw [bv_add_ofNat_add, show 16 * m + 16 * k = 16 * (m + k) by omega]
    exact h.w16 (m + k) (by omega)
  low := by
    have hlow := h.low
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  inW := fun q hq => h.inW q (inFoot_sub_window hfit hq)

/-- Extract a callee's transitive stack budget `[sp1 - subDepth, sp1)` from the caller's
budget `[sp1 - calleeDepth, sp1 + ownFrame)` when `subDepth ≤ calleeDepth` and
`16 ∣ (calleeDepth - subDepth)`. -/
theorem StackBudget.callee {E : Env} {s : State} {sp1 : BitVec 64}
    {calleeDepth ownFrame subDepth : Nat}
    (h : StackBudget E s (sp1 - BitVec.ofNat 64 calleeDepth) (calleeDepth + ownFrame))
    (hle : subDepth ≤ calleeDepth) (hdvd : 16 ∣ (calleeDepth - subDepth)) :
    StackBudget E s (sp1 - BitVec.ofNat 64 subDepth) subDepth := by
  obtain ⟨m, hm⟩ := hdvd
  have hsub := h.sub m subDepth (by omega)
  have heq : sp1 - BitVec.ofNat 64 calleeDepth + BitVec.ofNat 64 (16 * m) =
      sp1 - BitVec.ofNat 64 subDepth := by
    rw [← hm]; exact bv_sub_add_sub sp1 hle
  rwa [heq] at hsub

/-- Extract the caller's own frame `[sp1, sp1 + ownFrame)` from the transitive budget
`[sp1 - calleeDepth, sp1 + ownFrame)` when `16 ∣ calleeDepth`. -/
theorem StackBudget.own {E : Env} {s : State} {sp1 : BitVec 64}
    {calleeDepth ownFrame : Nat}
    (h : StackBudget E s (sp1 - BitVec.ofNat 64 calleeDepth) (calleeDepth + ownFrame))
    (hdvd : 16 ∣ calleeDepth) :
    StackBudget E s sp1 ownFrame := by
  obtain ⟨m, hm⟩ := hdvd
  have hsub := h.sub m ownFrame (by omega)
  have heq : sp1 - BitVec.ofNat 64 calleeDepth + BitVec.ofNat 64 (16 * m) = sp1 := by
    rw [← hm]; exact bv_sub_add_cancel sp1 calleeDepth
  rwa [heq] at hsub

/-- Disjointness from the caller's transitive stack implies disjointness from any sub-window
(including any callee's stack `[sp1 - subDepth, sp1)` and the caller's own frame `[sp1, sp1 + ownFrame)`). -/
theorem disj_sub_window {spBot q : BitVec 64} {size off subSize : Nat}
    (hfit : off + subSize ≤ size) (hdisj : ¬ InFoot spBot size q) :
    ¬ InFoot (spBot + BitVec.ofNat 64 off) subSize q :=
  fun h => hdisj (inFoot_sub_window hfit h)

private theorem bv_untag_of_lt {a : BitVec 64} (ha : a.toNat < 2 ^ 55) :
    untag a = a := by
  unfold untag
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0x00ffffffffffffff#64 : BitVec 64).toNat = 2 ^ 56 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (by omega)

private theorem bv_tagEq_low_toNat {a b : BitVec 64}
    (ha : a.toNat < 2 ^ 55) (hb : b.toNat < 2 ^ 55) (h : TagEq a b) :
    a.toNat = b.toNat := by
  unfold TagEq at h
  rw [bv_untag_of_lt ha, bv_untag_of_lt hb] at h
  exact congrArg BitVec.toNat h

/-- Every byte in the caller's own frame `[sp1, sp1 + ownFrame)` is strictly above and
disjoint from any callee's stack scratch `[sp1 - subDepth, sp1)` (for `subDepth ≤ calleeDepth`). -/
theorem own_disj_callee {E : Env} {s : State} {sp1 : BitVec 64}
    {calleeDepth ownFrame subDepth j : Nat}
    (h : StackBudget E s (sp1 - BitVec.ofNat 64 calleeDepth) (calleeDepth + ownFrame))
    (hle : subDepth ≤ calleeDepth) (hj : j < ownFrame) :
    ¬ InFoot (sp1 - BitVec.ofNat 64 subDepth) subDepth (sp1 + BitVec.ofNat 64 j) := by
  intro ⟨i, hi, heq⟩
  have hlow := h.low
  have hbot : (sp1 - BitVec.ofNat 64 calleeDepth).toNat + (calleeDepth + ownFrame) ≤ 2 ^ 55 := hlow
  have hsp1 : sp1 = sp1 - BitVec.ofNat 64 calleeDepth + BitVec.ofNat 64 calleeDepth :=
    (bv_sub_add_cancel sp1 calleeDepth).symm
  have hsub : sp1 - BitVec.ofNat 64 subDepth =
      sp1 - BitVec.ofNat 64 calleeDepth + BitVec.ofNat 64 (calleeDepth - subDepth) :=
    (bv_sub_add_sub sp1 hle).symm
  generalize sp1 - BitVec.ofNat 64 calleeDepth = spBot at hbot hsp1 hsub
  have h1' : (sp1 + BitVec.ofNat 64 j).toNat = spBot.toNat + calleeDepth + j := by
    rw [hsp1, bv_add_ofNat_add]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h2' : (sp1 - BitVec.ofNat 64 subDepth + BitVec.ofNat 64 i).toNat =
      spBot.toNat + (calleeDepth - subDepth) + i := by
    rw [hsub, bv_add_ofNat_add]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hn := bv_tagEq_low_toNat (by omega) (by omega) heq
  omega

/-- Every byte outside the caller's transitive stack `[sp1 - calleeDepth, sp1 + ownFrame)` is
also outside any callee's stack `[sp1 - subDepth, sp1)` (for `subDepth ≤ calleeDepth`). -/
theorem outside_disj_callee {sp1 q : BitVec 64} {calleeDepth ownFrame subDepth : Nat}
    (hle : subDepth ≤ calleeDepth)
    (hnot : ¬ InFoot (sp1 - BitVec.ofNat 64 calleeDepth) (calleeDepth + ownFrame) q) :
    ¬ InFoot (sp1 - BitVec.ofNat 64 subDepth) subDepth q := by
  rw [← bv_sub_add_sub sp1 hle]
  exact disj_sub_window (by omega) hnot

/-! ### 2. Per-call-site `BL` composition (`BlSite` + `compose_bl_call`) -/

/-- A linked `BL` call site at `pc` jumping to `targetPC` (with `targetPC` backed in `E.code`,
so stepping `BL` produces `At E targetPC v`). -/
structure BlSite (E : Env) (pc targetPC : BitVec 64) (w : BitVec 32) (imm : BitVec 26) : Prop where
  mem : E.code pc w
  targetMem : ∃ tw, E.code targetPC tw
  cont : Continues w
  cf : classifyForm w = some Branch.BL.form
  enc : Branch.BL.encode imm = w
  nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true
  low : targetPC.toNat < 2 ^ 55
  tgt : Table.destination pc imm = targetPC

/-- Single-step `BL` lifting producing `At E targetPC v`, `BlPost u v imm`, and
`Walks (seeReset u) (seeReset v)`. -/
theorem step_bl_at {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc targetPC : BitVec 64} {w : BitVec 32} {imm : BitVec 26}
    (hbl : BlSite E pc targetPC w imm)
    {u : State} (hAt : At E pc u) :
    ∃ v : State, Run E 1 u v ∧ At E targetPC v ∧
      BlPost u v imm ∧ Walks (seeReset u) (seeReset v) := by
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = w := det pc w' w mem' hbl.mem
  subst heq
  have rg := regGuardOf cur' hbl.cont hbl.nr
  have ht : Branch.BL.target imm u.regs = targetPC := by
    simp only [Branch.BL.target, atPC]; exact hbl.tgt
  have bg : BlGuard u w' imm :=
    { cf := hbl.cf, enc := hbl.enc, nr := rg.nr, av := rg.av, bt := rg.bt, sep := rg.sep,
      low := by rw [ht]; exact hbl.low }
  obtain ⟨v, _, _, bp⟩ := bl cur'.ready bg
  have hp : v.regs._PC = targetPC := by
    rw [bp.pc]; exact ht
  obtain ⟨tw, htw⟩ := hbl.targetMem
  obtain ⟨run, hAt'⟩ := Region.stepNoWrite good hbl.mem htw atPC cur' hbl.cont
    bp.cycle hp bp.extra bp.vec (fun q _ => bp.frame q)
  exact ⟨v, run, hAt', bp, run.walk⟩

/-- Generic per-call-site `BL` composition lemma (D2988):
composes a linked `BL` site at `pc` directly with a callee `Region.Contract E targetPC (pc + 4#64)`.
* `hPre` proves that the caller state after stepping `BL` satisfies `CalleePre v` (with `At E targetPC v`).
* `hCallee` is the callee's own `Region.Contract` (from entry to `pc + 4#64`, i.e., through `RET`).
* `hPost` proves that the callee's postcondition implies the caller's continuation `CallerPost t`. -/
theorem compose_bl_call {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {pc targetPC : BitVec 64} {w : BitVec 32} {imm : BitVec 26}
    {CallerPre CallerPost CalleePre CalleePost : State → Prop}
    (hbl : BlSite E pc targetPC w imm)
    (hPre : ∀ u v : State, u.regs._PC = pc → CallerPre u →
      BlPost u v imm → Walks (seeReset u) (seeReset v) →
      At E targetPC v → CalleePre v)
    (hCallee : Contract E targetPC (pc + 4#64) CalleePre CalleePost)
    (hPost : ∀ t : State, CalleePost t → CallerPost t) :
    Contract E pc (pc + 4#64) CallerPre CallerPost := by
  intro u hAt hU
  obtain ⟨v, hRun1, hAtV, hbp, hw⟩ := step_bl_at good det hbl hAt
  have hCalPre := hPre u v hAt.1 hU hbp hw hAtV
  obtain ⟨n, t, hRun2, hAtT, hT⟩ := hCallee v hAtV hCalPre
  exact ⟨1 + n, t, hRun1.append hRun2, hAtT, hPost t hT⟩

/-! ### 3. Generic `RET X30` composition (`RetSite` + `compose_ret`) -/

abbrev retX30Word : BitVec 32 := 0xd65f03c0#32

private theorem retX30_av : wordRetAvoidsOk retX30Word = true := by decide +kernel
private theorem retX30_nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord retX30Word = true := by decide +kernel
private theorem retX30_cf : classifyForm retX30Word = some Branch.RET.form := by decide +kernel
private theorem retX30_enc : Branch.RET.encode retX30Fields = retX30Word := by decide +kernel
private theorem retX30_ne : retX30Word.extractLsb' 12 20 ≠ 0b11010110100111110000#20 := by decide

/-- A `RET X30` (`0xd65f03c0#32`) return site at `retSite` returning to `retPC`
(with `retPC` backed in `E.code` and low VA). -/
structure RetSite (E : Env) (retSite retPC : BitVec 64) : Prop where
  mem : E.code retSite retX30Word
  retMem : ∃ rw, E.code retPC rw
  low : retPC.toNat < 2 ^ 55

/-- Single-step `RET X30` lifting producing `At E retPC t`, `RetPost s t ⟨30#5⟩`, and
`Walks (seeReset s) (seeReset t)`. -/
theorem step_ret_at {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {retSite retPC : BitVec 64}
    (hret : RetSite E retSite retPC)
    {s : State} (hAt : At E retSite s) (hlr : s.regs.gpr[30] = retPC) :
    ∃ t : State, Run E 1 s t ∧ At E retPC t ∧
      RetPost s t retX30Fields ∧ Walks (seeReset s) (seeReset t) := by
  obtain ⟨atPC, w', mem', cur'⟩ := hAt
  have heq : w' = retX30Word := det retSite w' retX30Word mem' hret.mem
  subst heq
  have hav : FormAvoidsOkPL @IsaWitness.Release.Export.CycleKeepsUserSplitPT.scallPT IsaWitness.Release.Export.CycleKeepsUserSplitPL.userPcall
      IsaWitness.Release.Export.FormInventory.fullInventory rebuildAvoid retX30Word := by
    have h1 := retX30_av
    simp only [wordRetAvoidsOk, Bool.and_eq_true] at h1
    have hsub : ∀ l ∈ rebuildAvoid, l ∈ rebuildAvoid ++ fpLocs ++ btLocs := by decide +kernel
    exact ChecksFor.avoids ⟨h1.1, h1.2⟩ rfl hsub
  have rg : RetGuard s retX30Word retX30Fields :=
    { cf := retX30_cf, enc := retX30_enc, nr := retX30_nr, av := hav,
      bt := cur'.bt, sep := cur'.sep, lr := rfl, low := by rw [hlr]; exact hret.low }
  obtain ⟨t, _, _, rp⟩ := ret cur'.ready rg
  have hp : t.regs._PC = retPC := by rw [rp.pc, hlr]
  have hbt : t.regs.PSTATE.BTYPE = 0#2 := retClear cur'.ready rg retX30_ne rp.cycle
  obtain ⟨rw_, hrw⟩ := hret.retMem
  obtain ⟨run, hAt'⟩ := Region.stepNoWriteWithBti good hret.mem hrw atPC cur' hav
    rp.cycle hp hbt (fun _ => hbt) rp.extra rp.vec (fun q _ => rp.frame q)
  exact ⟨t, run, hAt', rp, run.walk⟩

/-- Compose a pre-`RET` function contract `Contract E entry retSite Pre Mid` with `RET X30`
at `retSite` to obtain a full call-to-LR `Contract E entry retPC Pre Post`. -/
theorem compose_ret {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {entry retSite retPC : BitVec 64}
    {Pre Mid Post : State → Prop}
    (hBody : Contract E entry retSite Pre Mid)
    (hret : RetSite E retSite retPC)
    (hLr : ∀ s : State, Mid s → s.regs.gpr[30] = retPC)
    (hStep : ∀ s t : State, Mid s → RetPost s t retX30Fields →
      Walks (seeReset s) (seeReset t) → Post t) :
    Contract E entry retPC Pre Post := by
  intro s₀ hAt₀ hPre
  obtain ⟨n, s, hRun1, hAtS, hMid⟩ := hBody s₀ hAt₀ hPre
  obtain ⟨t, hRun2, hAtT, hrp, hw⟩ := step_ret_at good det hret hAtS (hLr s hMid)
  exact ⟨n + 1, t, hRun1.append hRun2, hAtT, hStep s t hMid hrp hw⟩

end CertiFFI.Card.Walk.CalleeFrame
end
