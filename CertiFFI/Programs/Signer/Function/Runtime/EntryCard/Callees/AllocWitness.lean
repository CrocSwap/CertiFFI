/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Callees.Alloc
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Alloc.ViewMono
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Route.Finish
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Route.EndpointProof

/-! D2712. The generated route reaches the allocator's first instruction
at its place 548 with `W0 = 40`. That state inhabits `XA`. -/
public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
open Seal Seal.ProgramWitness Seal.ArchWitness Seal.Evidence Seal.Evidence.Join
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path.Places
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
local notation "L" => (layout p585.pc)

/-- The route's prefix to the call word before the allocator. -/
theorem toCall : ∃ n, Segment L state p0 p547 virtualByte m529 n :=
  ⟨_, (((((((((((((((((((((((((((((((((piece0.append piece16).append piece32).append piece48).append
    piece64).append piece80).append piece96).append piece112).append piece128).append
    piece144).append piece160).append piece176).append piece192).append piece208).append
    piece224).append piece240).append piece256).append piece272).append piece288).append
    piece304).append piece320).append piece336).append piece352).append piece368).append
    piece384).append piece400).append piece416).append piece432).append piece448).append
    piece464).append piece480).append piece496).append piece512).append piece528).append
    (((step544 (m := m529) edge544).append (step545 (m := m529) edge545)).append
      (step546 (m := m529) edge546))⟩

/-- The allocator's entry state on the route. -/
theorem allocPlace : ∃ s, Visit L state p548 m529 s ∧ s.regs.«__ThisInstrEnc» = .__A64 := by
  obtain ⟨_, run⟩ := toCall
  obtain ⟨_, s, _, _, _, mid⟩ := run state firstVisit
  have e : Ordinary L p547 p548 :=
    ⟨edge547, avoid6.cont (by decide +kernel) (by decide +kernel), (by decide +kernel), rfl,
      avoid6.keep (by decide +kernel)⟩
  obtain ⟨t, cyc, final⟩ := Visit.call (m := m529) e 66948470#26
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl rfl rfl s mid
  obtain ⟨_, _, _, B⟩ := mid.track.ready.start
  exact ⟨t, final, TwoRunCycleKeep.enc_a64 B (CertiFFI.Card.Rules.Release.Export.SvebM1b.formAvoidsOkPL_append_left e.cont.av) cyc⟩

/-- The route's bytes as a partial view. -/
def routeView (q : VA) : Option (BitVec 8) :=
  if (pageClass (page q)).isSome then some (m529 q) else none

/-- The entry values at the route place, over the route's own bytes. -/
def placeEnt : Alloc.Ent :=
  ⟨0x400000#64, p548.gpr, p548.sp, 0x50000800#64, 1#64, 0x20060000#64, 0x20040000#64,
    0x20050000#64, 0x20050050#64, 1#32, routeView⟩


instance footDec (e : Alloc.Ent) (x : BitVec 64) : Decidable (e.foot x) := by
  unfold Alloc.Ent.foot KitMem.InFootX; infer_instance

instance regionDec (e : Alloc.Ent) (x : BitVec 64) : Decidable (e.Region x) := by
  unfold Alloc.Ent.Region; infer_instance

private theorem cnt0 : ∀ j : Fin 8, (placeEnt.over routeView).viewAt 10 ((placeEnt.over routeView).tls + 32#64 + BitVec.ofNat 64 j.val) =
    some (Push.Ent.le (placeEnt.over routeView).cnt j.val) := by decide +kernel
private theorem heap0 : ∀ j : Fin 8, (placeEnt.over routeView).viewAt 10 ((placeEnt.over routeView).tls + 40#64 + BitVec.ofNat 64 j.val) =
    some (Push.Ent.le (placeEnt.over routeView).heap j.val) := by decide +kernel
private theorem slot0 : ∀ j : Fin 8, (placeEnt.over routeView).viewAt 13 ((placeEnt.over routeView).slot + BitVec.ofNat 64 j.val) =
    some (Push.Ent.le (placeEnt.over routeView).pg j.val) := by decide +kernel
private theorem blk0 : ∀ j : Fin 8, (placeEnt.over routeView).viewAt 15 ((placeEnt.over routeView).pg + 8#64 + BitVec.ofNat 64 j.val) =
    some (Push.Ent.le (placeEnt.over routeView).blk j.val) := by decide +kernel
private theorem nxt0 : ∀ j : Fin 8, (placeEnt.over routeView).viewAt 17 ((placeEnt.over routeView).blk + BitVec.ofNat 64 j.val) =
    some (Push.Ent.le (placeEnt.over routeView).nxt j.val) := by decide +kernel
private theorem used0 : ∀ j : Fin 4, (placeEnt.over routeView).viewAt 18 ((placeEnt.over routeView).pg + 16#64 + BitVec.ofNat 64 j.val) =
    some (Push.Ent.le (placeEnt.over routeView).used j.val) := by decide +kernel
private theorem x190 : ∀ j : Fin 8, (placeEnt.over routeView).viewAt 24 ((placeEnt.over routeView).fp + 16#64 + BitVec.ofNat 64 j.val) =
    some (Push.Ent.le (placeEnt.over routeView).g0[19] j.val) := by decide +kernel
private theorem fp0 : ∀ j : Fin 16, (placeEnt.over routeView).viewAt 25 ((placeEnt.over routeView).fp + BitVec.ofNat 64 j.val) =
    some (Push.Ent.le ((placeEnt.over routeView).g0[30] ++ (placeEnt.over routeView).g0[29]) j.val) := by decide +kernel

private theorem codeFree : ∀ i : Fin 108,
    ¬ placeEnt.foot (placeEnt.b + Alloc.entryV2 + BitVec.ofNat 64 i.val) := by decide +kernel
private theorem retFree : ∀ j : Fin 4,
    ¬ placeEnt.foot (placeEnt.g0[30] + BitVec.ofNat 64 j.val) := by decide +kernel
private theorem retOut : ¬ placeEnt.Region placeEnt.g0[30] := by decide +kernel

private theorem textPage : ∀ i : Fin 108,
    pageClass (page (placeEnt.b + Alloc.entryV2 + BitVec.ofNat 64 i.val)) = some (false, true) := by
  decide +kernel

private theorem word (k N : Nat) (f : Nat → BitVec 8)
    (v : ∀ i, i < 4 → virtualByte (BitVec.ofNat 64 (bias + N) + BitVec.ofNat 64 i) = f i)
    (a : ∀ j : Fin 4, placeEnt.b + Alloc.entryV2 + BitVec.ofNat 64 (4 * k + j.val) =
        BitVec.ofNat 64 (bias + N) + BitVec.ofNat 64 j.val ∧
      f j.val = Alloc.warmImg (4 * k + j.val)) :
    ∀ j, j < 4 → virtualByte (placeEnt.b + Alloc.entryV2 + BitVec.ofNat 64 (4 * k + j)) =
      Alloc.warmImg (4 * k + j) := by
  intro j h
  have b : placeEnt.b + Alloc.entryV2 + BitVec.ofNat 64 (4 * k + j) =
      BitVec.ofNat 64 (bias + N) + BitVec.ofNat 64 j ∧ f j = Alloc.warmImg (4 * k + j) :=
    a ⟨j, h⟩
  rw [b.1, ← b.2]
  exact v j h

private theorem textOrigin (i : Nat) (h : i < 108) :
    virtualByte (placeEnt.b + Alloc.entryV2 + BitVec.ofNat 64 i) = Alloc.warmImg i := by
  obtain ⟨k, j, hk, hj, rfl⟩ : ∃ k j, k < 27 ∧ j < 4 ∧ i = 4 * k + j :=
    ⟨i / 4, i % 4, by omega, by omega, by omega⟩
  match k, hk with
  | 0, _ => exact word 0 _ _ virtual_pathPC548 (by decide +kernel) j hj
  | 1, _ => exact word 1 _ _ virtual_pathPC549 (by decide +kernel) j hj
  | 2, _ => exact word 2 _ _ virtual_pathPC550 (by decide +kernel) j hj
  | 3, _ => exact word 3 _ _ virtual_pathPC551 (by decide +kernel) j hj
  | 4, _ => exact word 4 _ _ virtual_pathPC552 (by decide +kernel) j hj
  | 5, _ => exact word 5 _ _ virtual_pathPC553 (by decide +kernel) j hj
  | 6, _ => exact word 6 _ _ virtual_pathPC554 (by decide +kernel) j hj
  | 7, _ => exact word 7 _ _ virtual_pathPC555 (by decide +kernel) j hj
  | 8, _ => exact word 8 _ _ virtual_pathPC556 (by decide +kernel) j hj
  | 9, _ => exact word 9 _ _ virtual_pathPC557 (by decide +kernel) j hj
  | 10, _ => exact word 10 _ _ virtual_pathPC558 (by decide +kernel) j hj
  | 11, _ => exact word 11 _ _ virtual_pathPC559 (by decide +kernel) j hj
  | 12, _ => exact word 12 _ _ virtual_pathPC560 (by decide +kernel) j hj
  | 13, _ => exact word 13 _ _ virtual_pathPC561 (by decide +kernel) j hj
  | 14, _ => exact word 14 _ _ virtual_pathPC562 (by decide +kernel) j hj
  | 15, _ => exact word 15 _ _ virtual_pathPC563 (by decide +kernel) j hj
  | 16, _ => exact word 16 _ _ virtual_pathPC564 (by decide +kernel) j hj
  | 17, _ => exact word 17 _ _ virtual_pathPC565 (by decide +kernel) j hj
  | 18, _ => exact word 18 _ _ virtual_pathPC566 (by decide +kernel) j hj
  | 19, _ => exact word 19 _ _ virtual_pathPC567 (by decide +kernel) j hj
  | 20, _ => exact word 20 _ _ virtual_pathPC568 (by decide +kernel) j hj
  | 21, _ => exact word 21 _ _ virtual_pathPC569 (by decide +kernel) j hj
  | 22, _ => exact word 22 _ _ virtual_pathPC570 (by decide +kernel) j hj
  | 23, _ => exact word 23 _ _ virtual_pathPC571 (by decide +kernel) j hj
  | 24, _ => exact word 24 _ _ virtual_pathPC572 (by decide +kernel) j hj
  | 25, _ => exact word 25 _ _ virtual_pathPC573 (by decide +kernel) j hj
  | 26, _ => exact word 26 _ _ virtual_pathPC574 (by decide +kernel) j hj
  | k + 27, hk => omega

private theorem intact : ImageIntact m529 := by
  repeat' (first
    | exact ImageIntact.initial
    | refine ImageIntact.patchAbove ?_ (by decide +kernel))

private theorem textLow : ∀ i : Fin 108,
    (placeEnt.b + Alloc.entryV2 + BitVec.ofNat 64 i.val).toNat < 0x20000000 := by decide +kernel

private theorem storesWritable : ∀ r ∈ placeEnt.stores, ∀ i, i < r.2 →
    ((pageClass (page (r.1 + BitVec.ofNat 64 i))).isSome && wr (r.1 + BitVec.ofNat 64 i)) = true := by
  decide +kernel
private theorem loadsMapped : ∀ r ∈ placeEnt.loads, ∀ i, i < r.2 →
    (pageClass (page (r.1 + BitVec.ofNat 64 i))).isSome = true := by decide +kernel
private theorem stackMapped : ∀ i : Fin 32,
    (pageClass (page (p548.sp + 8 + BitVec.ofNat 64 i.val))).isSome = true := by decide +kernel
private theorem csZero : ∀ i : Fin 8,
    (pageClass (page (ProcessChecks.base + 8 + BitVec.ofNat 64 i.val))).isSome ∧
      m529 (ProcessChecks.base + 8 + BitVec.ofNat 64 i.val) = 0 := by decide +kernel
private theorem flagsZero : ∀ i : Fin 4,
    (pageClass (page (ProcessChecks.base + 16 + BitVec.ofNat 64 i.val))).isSome ∧
      m529 (ProcessChecks.base + 16 + BitVec.ofNat 64 i.val) = 0 := by decide +kernel
private theorem workWide : ∀ r ∈ ((placeEnt.b + Alloc.entryV2, Alloc.warmBytes) ::
      (placeEnt.loads ++ placeEnt.stores)), ∀ j, j < r.2 →
    ((r.1 + BitVec.ofNat 64 j).toNat < 0x50000840 ∨
      (0x60010000 ≤ (r.1 + BitVec.ofNat 64 j).toNat ∧
        (r.1 + BitVec.ofNat 64 j).toNat < 0x80000000)) := by decide +kernel

/-- Low addresses below the rseq area or above the vvar pages are in the signer footprint. -/
theorem inFootWide {v : VA}
    (h : v.toNat < 0x50000840 ∨ (0x60010000 ≤ v.toNat ∧ v.toNat < 0x80000000)) :
    SignerFootprint record v := by
  refine ⟨?_,?_,?_⟩
  · rw [← BitVec.testBit_toNat]; exact Nat.testBit_lt_two_pow (by omega)
  · rintro ⟨w,tag,j,hj,rfl⟩
    have small : vvarLen ≤ 0x10000 := by decide
    change (0x60000000#64 + BitVec.ofNat 64 j).toNat % 2^56 = _ at tag
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at tag
    omega
  · rintro ⟨w,tag,b,mem,j,hj,rfl⟩
    change b ∈ (linuxRseq 0x50000840#64).kernelFields at mem
    simp only [linuxRseq,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl <;> dsimp at hj <;>
      simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at tag <;> omega

private theorem fetchAlong {s t : State} (path : Walks s t) (v : VA)
    (h : (el0FetchPA? s v).isSome) : (el0FetchPA? t v).isSome := by
  induction path with
  | refl => exact h
  | snoc _ hop ih => exact hop.fetchable ih

private theorem backedAlong {s t : State} (path : Walks s t) (v : VA)
    (h : CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.FetchBacked s v) : CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.FetchBacked t v := by
  induction path with
  | refl => exact h
  | snoc _ hop ih =>
    intro c hc
    rw [hop.2] at hc
    exact hop.fetchReads hc (ih c hc)

section Place
variable {s : State} (visit : Visit L state p548 m529 s)
include visit

private theorem byteAt {v : VA} (h : (pageClass (page v)).isSome = true) :
    el0ReadByte? (seeReset s) v = some (m529 v) := visit.content v h

private theorem grows : ∀ q b, routeView q = some b → el0ReadByte? (seeReset s) q = some b := by
  intro q b hq
  unfold routeView at hq
  split at hq
  · cases hq; exact byteAt visit ‹_›
  · cases hq

theorem placeOk : (placeEnt.over (el0ReadByte? (seeReset s))).Ok where
  warm := show placeEnt.blk ≠ 0#64 by decide +kernel
  bAl := show placeEnt.b.toNat % 4096 = 0 by decide +kernel
  bLo := show placeEnt.b.toNat + Alloc.entryV2.toNat + Alloc.warmBytes ≤ 2 ^ 55 by decide +kernel
  spAl := show placeEnt.sp.toNat % 16 = 0 by decide +kernel
  spLo := show 32 ≤ placeEnt.sp.toNat ∧ placeEnt.sp.toNat ≤ 2 ^ 55 by decide +kernel
  tlsAl := show placeEnt.tls.toNat % 8 = 0 by decide +kernel
  tlsLo := show placeEnt.tls.toNat + 48 ≤ 2 ^ 55 by decide +kernel
  slotAl := show placeEnt.slot.toNat % 8 = 0 by decide +kernel
  slotLo := show placeEnt.slot.toNat + 8 ≤ 2 ^ 55 by decide +kernel
  pgAl := show placeEnt.pg.toNat % 8 = 0 by decide +kernel
  pgLo := show placeEnt.pg.toNat + 20 ≤ 2 ^ 55 by decide +kernel
  blkAl := show placeEnt.blk.toNat % 8 = 0 by decide +kernel
  blkLo := show placeEnt.blk.toNat + 8 ≤ 2 ^ 55 by decide +kernel
  code := fun i hi => codeFree ⟨i, hi⟩
  cntR := fun j hj => Alloc.Ent.viewAt_mono placeEnt (grows visit) 10 _ _ (cnt0 ⟨j, hj⟩)
  heapR := fun j hj => Alloc.Ent.viewAt_mono placeEnt (grows visit) 10 _ _ (heap0 ⟨j, hj⟩)
  slotR := fun j hj => Alloc.Ent.viewAt_mono placeEnt (grows visit) 13 _ _ (slot0 ⟨j, hj⟩)
  blkR := fun j hj => Alloc.Ent.viewAt_mono placeEnt (grows visit) 15 _ _ (blk0 ⟨j, hj⟩)
  nxtR := fun j hj => Alloc.Ent.viewAt_mono placeEnt (grows visit) 17 _ _ (nxt0 ⟨j, hj⟩)
  usedR := fun j hj => Alloc.Ent.viewAt_mono placeEnt (grows visit) 18 _ _ (used0 ⟨j, hj⟩)
  x19R := fun j hj => Alloc.Ent.viewAt_mono placeEnt (grows visit) 24 _ _ (x190 ⟨j, hj⟩)
  fpR := fun j hj => Alloc.Ent.viewAt_mono placeEnt (grows visit) 25 _ _ (fp0 ⟨j, hj⟩)

omit visit in
theorem placeLink : (placeEnt.over (el0ReadByte? (seeReset s))).RetOk :=
  ⟨show placeEnt.g0[30].toNat % 4 = 0 by decide +kernel,
    show placeEnt.g0[30].toNat + 4 ≤ 2 ^ 55 by decide +kernel, retOut,
    fun j hj => retFree ⟨j, hj⟩⟩

theorem placeEntry : Alloc.Entry (placeEnt.over (el0ReadByte? (seeReset s))) s where
  pc := visit.track.ready.atPC.trans (show p548.pc = placeEnt.b + Alloc.entryV2 by decide +kernel)
  gpr := visit.gpr
  sp := visit.sp
  tls := by
    have tp : Register.TPIDR_EL0.get s.regs = Register.TPIDR_EL0.get state.regs :=
      visit.extra.2.2.2.1
    have origin : Register.TPIDR_EL0.get state.regs = 0x50000800#64 := by decide +kernel
    exact tp.trans origin
  view := fun _ _ => rfl
  code := by
    intro i hi
    have pg := textPage ⟨i, hi⟩
    have old := codeImage (p := placeEnt.b + Alloc.entryV2) (n := 108)
      (fun j hj => textPage ⟨j, hj⟩) i hi
    exact ⟨(byteAt visit (mapped_of_page pg)).trans
        (congrArg some ((intact _ (textLow ⟨i, hi⟩)).trans (textOrigin i hi))),
      fetchAlong visit.track.walks _ old.2.1, backedAlong visit.track.walks _ (fetchBacked _)⟩
  rdd := visit.track.sep
  wna := fun r _ => visit.track.pages.alias r.1 r.2
  wr := fun r hr i hi => visit.track.pages.write _ (storesWritable r hr i hi)
  nl := fun r hr i hi => visit.track.pages.normal _ (loadsMapped r hr i hi)
  fgt := by
    have hc : Register.HCR_EL2.get (seeReset s).regs = Register.HCR_EL2.get state.regs :=
      (TwoRunRegAgree.agree_bank64 visit.track.controls (reg := .HCR_EL2) (by decide +kernel)).symm
    have host : (_get_HCR_EL2_Type_E2H (Register.HCR_EL2.get state.regs) +++
        _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get state.regs)) = 0b11#2 := by decide +kernel
    exact Or.inr (by rw [hc]; exact host)

omit visit in
theorem placeCovers : ∀ v, allocWork (placeEnt.over (el0ReadByte? (seeReset s))) v →
    SignerFootprint record v := by
  intro v hv
  apply inFootWide
  rcases hv with ⟨j, hj, rfl⟩ | ⟨r, hr, j, hj, rfl⟩ | ⟨r, hr, j, hj, rfl⟩
  · exact workWide _ List.mem_cons_self j hj
  · exact workWide r (List.mem_cons_of_mem _ (List.mem_append_left _ hr)) j hj
  · exact workWide r (List.mem_cons_of_mem _ (List.mem_append_right _ hr)) j hj

theorem placeSystem (enc : s.regs.«__ThisInstrEnc» = .__A64) : SysEntry s := by
  have tr := visit.track
  have sys := system (pa := p548.sp) (pb := p548.sp) tr.ready tr.sep
    (fun v h i hi => by
      have e : v = p548.sp := h.elim id id
      subst e
      exact tr.pages.normal _ (stackMapped ⟨i, hi⟩))
    tr.controls (by rw [enc]; intro h; cases h)
  have ls : featureAt (seeReset s).regs .FEAT_LS64 = false :=
    (IsaWitness.Std.Cycle.InstrFrame.featureAt_of_agree tr.controls
      (rLocs_sub (.field .FeatureImpl) (by decide +kernel)) .FEAT_LS64).symm.trans
      (by decide +kernel)
  exact ⟨sys.host, sys.chip, sys.os, sys.run, sys.cfgScope, sys.emu, sys.user, sys.cfg0,
    sys.btypeNext, visit.bt rfl, sys.feat, sys.featOff, ls, sys.tlb, sys.a64⟩

theorem placeEnv : Environment record (SignerFootprint record) kernel s := by
  have proc := joint.2.1
  have at8 : ∀ {v : VA}, (pageClass (page v)).isSome = true → userMem s v = some (m529 v) := by
    intro v h
    have b := byteAt visit h
    rw [SvebM1b.el0_seeReset] at b
    exact b
  have quiet := quietAt (s := s) (fun i hi =>
    (at8 (csZero ⟨i, hi⟩).1).trans (congrArg some (csZero ⟨i, hi⟩).2))
  have flags : readLE (userMem s) (record.rseqArea + 16) 4 = some 0 := by
    apply ProcessChecks.zeroRead
    intro i hi
    exact (at8 (flagsZero ⟨i, hi⟩).1).trans (congrArg some (flagsZero ⟨i, hi⟩).2)
  exact ⟨visit.track.ready.el, visit.track.ready.quiet, proc.policy.1, proc.policy.2.2.2.1,
    proc.filter, proc.policy.2.2.2.2, proc.mode, quiet, isolated, proc.registered, flags,
    proc.tagged⟩

end Place

/-- D2712. The warm allocation's entry predicate is inhabited, with `W0 = 40`. -/
theorem allocWitness : AllocWitness := by
  obtain ⟨s, visit, enc⟩ := allocPlace
  exact ⟨record, SignerFootprint record, placeEnt.over (el0ReadByte? (seeReset s)), kernel, s,
    placeEnv visit, placeCovers, placeSystem visit enc, rfl, placeOk visit,
    placeLink, placeEntry visit⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
end
