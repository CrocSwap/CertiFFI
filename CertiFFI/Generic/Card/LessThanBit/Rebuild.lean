module
public import CertiFFI.Generic.Card.LessThanBit.Defs
public import CertiFFI.Generic.Card.LessThanBit
public import IsaWitness.Release.Export.S3RebuildMem
public import IsaWitness.Release.Export.S3RebuildStart
public import IsaWitness.Release.Export.SvebBtypeEnd
public import IsaWitness.Release.Export.SvebCanon
public import CertiFFI.Generic.Card.LessThanBit.Words
public import IsaWitness.Release.Export.SvebNextCfg
public import IsaWitness.Release.Export.SvebLeafFlags
public import IsaWitness.Release.Export.SvebCycleTaken
public import IsaWitness.Release.Export.SvebEnvRebuild
public import IsaWitness.Release.Export.SvebViewKeep
public import IsaWitness.Release.Export.SvebSiteMem

/-!
# CertiFFI.Generic.Card.LessThanBit.Rebuild

Card v2: `hRebuild` from `S3RebuildMem.s3RebuildFull`. `Ready k` at `seeReset s` is an
`S3Rebuild.Start` at `s` (`start_of_ready`); one user cycle and the next word facts give a
`Start` at the next state, hence `Ready (k+1)` with the next `Site` (`rebuild_of_next`). What is
left per index: `hav` (the per-word rebuild obligation, over `rebuildAvoid ++ btLocs`),
non-ERET words, the next-word facts and the next site (given
the rebuilt `Start` and `BTYPE = 0` from `SvebBtypeEnd.next_btype`).
`card_init` gives the line invariant at index 0 from `S3RebuildStart.start_of_entry`'s entry
premises and view facts of the first word (code bytes, fetch scope, LDP view, BTYPE = 0).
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


section Main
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
  obtain ⟨c, acc, H, hcs, hWR, hRS, -, -, -, hRT, hK, hP, ⟨sF, hf⟩, -, -, -, -⟩ := h
  rw [canon_eq_full I hI] at H
  exact ⟨c, acc, sF, ⟨H, hcs, hWR, hRS, hRT, hf, hK, hP⟩⟩

/-- A rebuild `Start` at `t` fetching `words k`, with the next-word facts and the site, is
`Ready k` at `seeReset t`. -/
private theorem ready_of_start (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (k : Nat) (t : State)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State} {e0 e1 e2 e3 : BitVec 8}
    (B : Start real inv t c acc (codeWord e0 e1 e2 e3) sF) (hw : codeWord e0 e1 e2 e3 = words k)
    (N : NextWordFacts inv (seeReset t) e0 e1 e2 e3)
    (hsite : Site a0 a1 a2 a3 b0 b1 b2 b3 k (seeReset t))
    (hbn : Register.BTypeNext.get (seeReset t).regs = 0#2)
    (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Ready I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 k (seeReset t) := by
  have H := B.H
  rw [← canon_eq_full I hI] at H
  refine ⟨c, acc, H, B.hcs, B.hWR, B.hRS, ?_, B.H.ready.el0, hsite, B.hRT, B.hK, B.hP,
    ⟨sF, hw ▸ B.hfetch⟩, hw ▸ fetchWord_of_code N.hcode, N.hal, hbn, (fun c' hc' => by
      obtain ⟨c0, a0, ha0, hin, hoa⟩ := N.hcfg
      rw [hin.cfg] at hc'
      cases hc'
      exact hoa), hbt⟩
  intro w' sF' h
  rw [B.hfetch] at h
  cases h
  exact hw

/-- **`hRebuild` from `s3RebuildFull`.** Per index: the rebuild obligation of the word (over
`rebuildAvoid ++ btLocs`), a non-ERET word, the next word's facts, and the next site from the
rebuilt `Start` with `BTYPE = 0` (the BTYPE carry, `next_btype_s3`). -/
private theorem rebuild_of_next (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs)
    (Pre : Nat → State → Prop)
    (hPre : ∀ k s, Pre k s → Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k s)
    (hav : ∀ k : Nat, k + 1 < 35 →
      FormAvoidsOkPL @scallPT userPcall inv (rebuildAvoid ++ btLocs) (words k))
    (hw : ∀ k : Nat, k + 1 < 35 → (words k).extractLsb' 12 20 ≠ eretTop)
    (hN : ∀ (k : Nat) (s t : State), k + 1 < 35 →
      Pre k s → UserCycle real inv s t →
      ∃ e0 e1 e2 e3 : BitVec 8, codeWord e0 e1 e2 e3 = words (k + 1) ∧
        NextWordFacts inv (seeReset t) e0 e1 e2 e3)
    (hS : ∀ (k : Nat) (s t : State) (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State),
      k + 1 < 35 → Pre k s →
      UserCycle real inv s t → Start real inv t c acc (words (k + 1)) sF →
      (seeReset t).regs.PSTATE.BTYPE = 0#2 → Site a0 a1 a2 a3 b0 b1 b2 b3 (k + 1) (seeReset t)) :
    ∀ (k : Nat) (s t : State), k + 1 < 35 →
      Pre k s → UserCycle real inv s t →
      Ready I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 (k + 1) (seeReset t) := by
  intro k s t hk hpre hc
  have hI' := hPre k s hpre
  obtain ⟨c, acc, sF, B⟩ := start_of_ready I hI inv a0 a1 a2 a3 b0 b1 b2 b3 k s hI'.2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hbn0, -⟩ := hI'.2
  have hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2 :=
    (next_btype_s3 B (hav k hk) (hw k hk) hc).trans hbn0
  obtain ⟨e0, e1, e2, e3, hw', N⟩ := hN k s t hk hpre hc
  obtain ⟨c', acc', sF', B'⟩ := IsaWitness.Release.Export.S3RebuildMem.s3RebuildFull B
    (formAvoidsOkPL_append_left (hav k hk)) hc N
  exact ready_of_start I hI inv a0 a1 a2 a3 b0 b1 b2 b3 (k + 1) t B' hw' N
    (hS k s t c' acc' sF' hk hpre hc (hw' ▸ B') hbt) (next_btypeNext hc) hbt

/-- **A register-form site from `BTYPE = 0`**: no BTI fault at any SEE-set reach state of word
`w` (`SvebSiteMem.site_bti`; `btiFault` reads only the registers). -/
theorem site_reg (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt) {canon : InventoryWitnesses}
    {u : State} {c : Translate.Cfg} {acc : AccessDescriptor} (w : BitVec 32)
    (H : S3HypFullG canon inv u c acc) (hbt : u.regs.PSTATE.BTYPE = 0#2) :
    ∀ (see : Int) (s0 : State), (∃ sF drawn, ReachExec u sF s0 drawn w) →
      ∀ s' : State, s'.regs = Register.SEE.set see s0.regs → btiFault s' = false := by
  rintro see s0 ⟨sF, drawn, reach⟩ s' hs'
  have h := IsaWitness.Release.Export.SvebM1b.site_bti hS4 see H reach hbt
  have e : btiFault s' = btiFault { s0 with regs := Register.SEE.set see s0.regs } := by
    simp only [btiFault, hs']
  rw [e]
  exact h

/-- **`hS` for `rebuild_of_next`.** Every register-form site (all but the LDPs at 1, 12, 15 and the
X30 bound of RET at 34) from the rebuilt `Start` and `BTYPE = 0` by `site_reg`. -/
private theorem hS_of (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs)
    (Pre : Nat → State → Prop)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (hldp : ∀ (k : Nat) (s t : State) (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State),
      (k + 1 = 1 ∨ k + 1 = 12 ∨ k + 1 = 15) → k + 1 < 35 →
      Pre k s → UserCycle real inv s t →
      Start real inv t c acc (words (k + 1)) sF → (seeReset t).regs.PSTATE.BTYPE = 0#2 →
      Site a0 a1 a2 a3 b0 b1 b2 b3 (k + 1) (seeReset t))
    (h34 : ∀ (s t : State) (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State),
      Pre 33 s → UserCycle real inv s t →
      Start real inv t c acc (words 34) sF → ((seeReset t).regs.gpr[30]).toNat < 2 ^ 55) :
    ∀ (k : Nat) (s t : State) (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State),
      k + 1 < 35 → Pre k s →
      UserCycle real inv s t → Start real inv t c acc (words (k + 1)) sF →
      (seeReset t).regs.PSTATE.BTYPE = 0#2 → Site a0 a1 a2 a3 b0 b1 b2 b3 (k + 1) (seeReset t) := by
  intro k s t c acc sF hk hI' hc B hbt
  match k, hk with
  | 0, _ => exact hldp 0 s t c acc sF (by decide) (by decide) hI' hc B hbt
  | 1, _ => exact site_reg inv hS4 _ B.H hbt
  | 2, _ => exact site_reg inv hS4 _ B.H hbt
  | 3, _ => exact site_reg inv hS4 _ B.H hbt
  | 4, _ => exact site_reg inv hS4 _ B.H hbt
  | 5, _ => exact site_reg inv hS4 _ B.H hbt
  | 6, _ => exact site_reg inv hS4 _ B.H hbt
  | 7, _ => exact site_reg inv hS4 _ B.H hbt
  | 8, _ => exact site_reg inv hS4 _ B.H hbt
  | 9, _ => exact site_reg inv hS4 _ B.H hbt
  | 10, _ => exact site_reg inv hS4 _ B.H hbt
  | 11, _ => exact hldp 11 s t c acc sF (by decide) (by decide) hI' hc B hbt
  | 12, _ => exact site_reg inv hS4 _ B.H hbt
  | 13, _ => exact site_reg inv hS4 _ B.H hbt
  | 14, _ => exact hldp 14 s t c acc sF (by decide) (by decide) hI' hc B hbt
  | 15, _ => exact site_reg inv hS4 _ B.H hbt
  | 16, _ => exact site_reg inv hS4 _ B.H hbt
  | 17, _ => exact site_reg inv hS4 _ B.H hbt
  | 18, _ => exact site_reg inv hS4 _ B.H hbt
  | 19, _ => exact site_reg inv hS4 _ B.H hbt
  | 20, _ => exact site_reg inv hS4 _ B.H hbt
  | 21, _ => exact site_reg inv hS4 _ B.H hbt
  | 22, _ => exact site_reg inv hS4 _ B.H hbt
  | 23, _ => exact site_reg inv hS4 _ B.H hbt
  | 24, _ => exact site_reg inv hS4 _ B.H hbt
  | 25, _ => exact site_reg inv hS4 _ B.H hbt
  | 26, _ => exact site_reg inv hS4 _ B.H hbt
  | 27, _ => exact site_reg inv hS4 _ B.H hbt
  | 28, _ => exact site_reg inv hS4 _ B.H hbt
  | 29, _ => exact site_reg inv hS4 _ B.H hbt
  | 30, _ => exact site_reg inv hS4 _ B.H hbt
  | 31, _ => exact site_reg inv hS4 _ B.H hbt
  | 32, _ => exact site_reg inv hS4 _ B.H hbt
  | 33, _ => exact ⟨fun s0 h => site_reg inv hS4 _ B.H hbt _ s0 h, h34 s t c acc sF hI' hc B⟩
  | _ + 34, hk => omega

end Main

/-- The LDP view of the low pair `[p + 8, p + 24)` of a limb object. -/
private theorem ldpView_lo {u : State} {p w0 w1 w2 w3 : BitVec 64}
    (sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint u)
    (hb : ∀ i, i < 32 → Translate.el0ReadByte? u (p + 8 + BitVec.ofNat 64 i) =
        some (limbByte w0 w1 w2 w3 i) ∧
      IsaWitness.Release.Export.ReadReadyView.NormalLeaf u (p + 8 + BitVec.ofNat 64 i))
    (hp : p.toNat + 40 ≤ 2 ^ 55) : LdpView (p + 8) w0 w1 u := by
  refine ⟨sep, fun i hi => ?_, fun i hi => (hb i (by omega)).2, ?_⟩
  · rw [(hb i (by omega)).1, pair16_lo w0 w1 w2 w3 i hi]
  · rw [BitVec.toNat_add, show (8 : BitVec 64).toNat = 8 from rfl]
    omega

/-- The LDP view of the high pair `[p + 24, p + 40)` of a limb object. -/
private theorem ldpView_hi {u : State} {p w0 w1 w2 w3 : BitVec 64}
    (sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint u)
    (hb : ∀ i, i < 32 → Translate.el0ReadByte? u (p + 8 + BitVec.ofNat 64 i) =
        some (limbByte w0 w1 w2 w3 i) ∧
      IsaWitness.Release.Export.ReadReadyView.NormalLeaf u (p + 8 + BitVec.ofNat 64 i))
    (hp : p.toNat + 40 ≤ 2 ^ 55) : LdpView (p + 24) w2 w3 u := by
  have e : ∀ i, p + 24 + BitVec.ofNat 64 i = p + 8 + BitVec.ofNat 64 (16 + i) := fun i => by
    rw [BitVec.ofNat_add]
    ac_nf
  refine ⟨sep, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · rw [e, (hb (16 + i) (by omega)).1, pair16_hi w0 w1 w2 w3 i hi]
  · rw [e]
    exact (hb (16 + i) (by omega)).2
  · rw [BitVec.toNat_add, show (24 : BitVec 64).toNat = 24 from rfl]
    omega

/-- **F1: the LDP sites from the image.** With `XView` at `t`, the tracked registers at word `j`
and the entry `x0 = pa`, `x1 = pb`, the LDP word `j` (0, 1, 12, 15) has its view facts: words 0
and 15 read `x1` (`pb`), words 1 and 12 read `x0` (`pa`), and no word before 33 writes either
(`run_x01`). -/
private theorem ldp_of_xview (base pa pb a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (t : State)
    (j : Nat) (hX : XView base pa pb a0 a1 a2 a3 b0 b1 b2 b3 t)
    (htr : track t.regs.gpr = run a0 a1 a2 a3 b0 b1 b2 b3 g0 j)
    (hj : j = 0 ∨ j = 1 ∨ j = 12 ∨ j = 15) (hpa : g0.x0 = pa) (hpb : g0.x1 = pb) :
    LdpSite a0 a1 a2 a3 b0 b1 b2 b3 j (seeReset t) := by
  obtain ⟨-, sep, hA, hB, hpa', hpb', -, -⟩ := hX
  have hx := run_x01 a0 a1 a2 a3 b0 b1 b2 b3 g0 j (by omega)
  have h0 : (track (seeReset t).regs.gpr).x0 = pa := by
    show (track t.regs.gpr).x0 = pa
    rw [htr, hx.1, hpa]
  have h1 : (track (seeReset t).regs.gpr).x1 = pb := by
    show (track t.regs.gpr).x1 = pb
    rw [htr, hx.2, hpb]
  rcases hj with rfl | rfl | rfl | rfl
  · show LdpView (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64
      (⟨1#1, 1#7, 11#5, 1#5, 8#5⟩ : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields).Rn
        (seeReset t).regs + IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset
        ⟨1#1, 1#7, 11#5, 1#5, 8#5⟩) b0 b1 (seeReset t)
    have e : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64
        (⟨1#1, 1#7, 11#5, 1#5, 8#5⟩ : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields).Rn
        (seeReset t).regs = (track (seeReset t).regs.gpr).x1 := by
      simp [IsaWitness.Forms.Impl.Forms.AddSubShift.rd64, track]
    rw [e, h1, show IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset
      (⟨1#1, 1#7, 11#5, 1#5, 8#5⟩ : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields) = 8
      by decide]
    exact ldpView_lo sep (fun i hi => hB i hi) hpb'
  · show LdpView (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64
      (⟨1#1, 1#7, 10#5, 0#5, 9#5⟩ : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields).Rn
        (seeReset t).regs + IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset
        ⟨1#1, 1#7, 10#5, 0#5, 9#5⟩) a0 a1 (seeReset t)
    have e : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64
        (⟨1#1, 1#7, 10#5, 0#5, 9#5⟩ : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields).Rn
        (seeReset t).regs = (track (seeReset t).regs.gpr).x0 := by
      simp [IsaWitness.Forms.Impl.Forms.AddSubShift.rd64, track]
    rw [e, h0, show IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset
      (⟨1#1, 1#7, 10#5, 0#5, 9#5⟩ : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields) = 8
      by decide]
    exact ldpView_lo sep (fun i hi => hA i hi) hpa'
  · show LdpView (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64
      (⟨1#1, 3#7, 14#5, 0#5, 13#5⟩ : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields).Rn
        (seeReset t).regs + IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset
        ⟨1#1, 3#7, 14#5, 0#5, 13#5⟩) a2 a3 (seeReset t)
    have e : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64
        (⟨1#1, 3#7, 14#5, 0#5, 13#5⟩ : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields).Rn
        (seeReset t).regs = (track (seeReset t).regs.gpr).x0 := by
      simp [IsaWitness.Forms.Impl.Forms.AddSubShift.rd64, track]
    rw [e, h0, show IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset
      (⟨1#1, 3#7, 14#5, 0#5, 13#5⟩ : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields) =
        24 by decide]
    exact ldpView_hi sep (fun i hi => hA i hi) hpa'
  · show LdpView (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64
      (⟨1#1, 3#7, 9#5, 1#5, 12#5⟩ : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields).Rn
        (seeReset t).regs + IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset
        ⟨1#1, 3#7, 9#5, 1#5, 12#5⟩) b2 b3 (seeReset t)
    have e : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64
        (⟨1#1, 3#7, 9#5, 1#5, 12#5⟩ : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields).Rn
        (seeReset t).regs = (track (seeReset t).regs.gpr).x1 := by
      simp [IsaWitness.Forms.Impl.Forms.AddSubShift.rd64, track]
    rw [e, h1, show IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset
      (⟨1#1, 3#7, 9#5, 1#5, 12#5⟩ : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields) =
        24 by decide]
    exact ldpView_hi sep (fun i hi => hB i hi) hpb'

/-- Below 2^55, bit 55 is clear. -/
private theorem lo55_of {v : BitVec 64} (h : v.toNat < 2 ^ 55) : v.getLsbD 55 = false := by
  unfold BitVec.getLsbD; exact Nat.testBit_lt_two_pow h

/-- The card's code bytes are below bit 55. -/
private theorem code_lo55 {base : BitVec 64} (hb : base.toNat + 140 ≤ 2 ^ 55) {j : Nat}
    (hj : j < 35) :
    (base + BitVec.ofNat 64 (4 * j)).getLsbD 55 = false ∧
    (base + BitVec.ofNat 64 (4 * j) + 1).getLsbD 55 = false ∧
    (base + BitVec.ofNat 64 (4 * j) + 2).getLsbD 55 = false ∧
    (base + BitVec.ofNat 64 (4 * j) + 3).getLsbD 55 = false := by
  have e1 : (1 : BitVec 64).toNat = 1 := rfl
  have e2 : (2 : BitVec 64).toNat = 2 := rfl
  have e3 : (3 : BitVec 64).toNat = 3 := rfl
  refine ⟨lo55_of ?_, lo55_of ?_, lo55_of ?_, lo55_of ?_⟩ <;>
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, e1, e2, e3] at hb ⊢ <;> omega

/-- The card's object bytes are below bit 55. -/
private theorem obj_lo55 {p : BitVec 64} (hp : p.toNat + 40 ≤ 2 ^ 55) {i : Nat} (hi : i < 32) :
    (p + 8 + BitVec.ofNat 64 i).getLsbD 55 = false := by
  have e8 : (8 : BitVec 64).toNat = 8 := rfl
  apply lo55_of
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, e8] at hp ⊢; omega

/-- Each word is the `codeWord` of its four `cb` bytes. -/
private theorem codeWord_cb : ∀ j, j < 35 → codeWord (cb j 0) (cb j 1) (cb j 2) (cb j 3) = words j := by
  decide +kernel

section Close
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
  [IsaWitness.ModelIface.Step.S3Undef.Facts] [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
  [IsaWitness.ModelIface.Arch.S3Interrupt.Facts] [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  {real : Type} [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)

variable (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
  (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
  (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
  (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
include hCL hS4 hP hClean hDraws

/-- The next word's facts from its view: the code bytes at the next PC, its fetch walk backed, the
PC in the same VA half; the configuration by `SvebM1b.hcfg_next`, the static word facts by
`Words.words_static`, and the alignment from the body step. -/
private theorem next_of_view (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs)
    (hinv : ∀ f, f ∉ ls64Forms →
      (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome → (inv f).isSome)
    (hav : ∀ k : Nat, k + 1 < 35 →
      FormAvoidsOkPL @scallPT userPcall inv (rebuildAvoid ++ btLocs) (words k))
    (k : Nat) (s t : State) (hk : k + 1 < 35) (hI' : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k s)
    (hc : UserCycle real inv s t) {e0 e1 e2 e3 : BitVec 8}
    (hw : codeWord e0 e1 e2 e3 = words (k + 1))
    (hrange : (seeReset t).regs._PC.getLsbD 55 = (seeReset s).regs._PC.getLsbD 55)
    (hcode : IsaWitness.Release.Export.CodeFetchView.CodeAtPC (seeReset t) (seeReset t).regs._PC
      e0 e1 e2 e3)
    (hdesc : ∀ c, Translate.cfgAt (seeReset s) (seeReset s).regs._PC = some c →
        ∀ a ∈ (Translate.translate c (Translate.memOf (seeReset t)) fetchAccess
          (seeReset t).regs._PC).reads, ∀ i < 8,
          ((seeReset t).mem.get? (a + i)).isSome ∧ Translate.isMMIO (a + i) = false) :
    NextWordFacts inv (seeReset t) e0 e1 e2 e3 := by
  obtain ⟨c, acc, sF, B⟩ := start_of_ready I hI inv a0 a1 a2 a3 b0 b1 b2 b3 k s hI'.2
  have hIn : Translate.InScope (seeReset s) (seeReset s).regs._PC acc c := by
    cases B.H.tr <;> assumption
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hal0, -, hoaR, -⟩ := hI'.2
  have hp := (bodyAll I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 k hk s t hI'
    hc).1
  obtain ⟨hcls, hl, hi, he, h3, hr⟩ := Words.words_static (k + 1) (by omega) hk
  rw [← hw] at hcls hl hi he h3 hr
  have hcfg := hcfg_next B (formAvoidsOkPL_append_left (hav k hk)) hc (hoaR c hIn.cfg) hrange
    (hdesc c hIn.cfg)
  obtain ⟨f, h1, h2⟩ := hcls
  refine ⟨hcfg, ?_, hcode, ⟨f, h1, hinv f (Words.form_noLs64 hk (hw ▸ h1)) h2⟩, hl, hi, he,
    h3,
    fun f0 g a b => hinv g (Words.formAbove_noLs64 hk (hw ▸ b)) (hr f0 g a b)⟩
  have e1 : (seeReset t).regs._PC = t.regs._PC := rfl
  have e2 : (seeReset s).regs._PC = s.regs._PC := rfl
  rw [e2] at hal0
  rw [e1, hp, BitVec.toNat_add]
  have : (4#64).toNat = 4 := rfl
  rw [this]
  omega

/-- **An LDP site from its view facts.** At every reach state of word `w`: no BTI fault
(`site_bti`), FEAT_LSE2 and little-endian data (`site_mem`), the 16-byte read returns `lo`, `hi`
(`ldp_value_of_view`) and is ready (`ldp_readReady`). NormalLeaf moves from the cycle start to
the read state by `normalLeaf_site`; the base register is the cycle start's (`site_view`). -/
private theorem ldp_site {canon : InventoryWitnesses} {u : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (F : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields) (lo hi : BitVec 64) (w : BitVec 32)
    (H : S3HypFullG canon inv u c acc) (hbt : u.regs.PSTATE.BTYPE = 0#2)
    (hv : LdpView (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 F.Rn u.regs + IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset F) lo hi u) :
    ∀ s0 : State, (∃ sF drawn, ReachExec u sF s0 drawn w) →
      btiFault { s0 with regs := (Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex s0.regs) } = false ∧
      featureAt s0.regs .FEAT_LSE2 = true ∧
      IsaWitness.Forms.Impl.LdstKit.bigEnd (Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex s0.regs) = false ∧
      (∀ (st t1 : State) (v : BitVec (IsaWitness.Forms.Impl.LdstKit.pbytes2 64 * 8)),
        st.regs = Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex s0.regs → st.mem = s0.mem →
        PlannedReadPost st (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 F.Rn s0.regs + IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset F) (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) v t1 →
        v.extractLsb' 0 64 = lo ∧ v.extractLsb' 64 64 = hi) ∧
      ∀ (st : State) (D : AccessDescriptor),
        st.regs = Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex s0.regs → st.mem = s0.mem →
        IsaWitness.Std.Leak.ReadReady st (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 F.Rn s0.regs + IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset F)
          (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D
            (Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex s0.regs)) (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) true := by
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  rintro s0 ⟨sF, drawn, reach⟩
  obtain ⟨sep, hb, hn, hlow⟩ := hv
  obtain ⟨-, -, hg⟩ := site_view hCL hS4 H reach sep
    (st := { s0 with regs := Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex s0.regs }) rfl rfl
  have hrd : IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 F.Rn s0.regs = IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 F.Rn u.regs := by
    unfold IsaWitness.Forms.Impl.Forms.AddSubShift.rd64
    rw [show s0.regs.gpr = u.regs.gpr from hg]
  obtain ⟨-, -, -, hbe, hlse⟩ := site_mem IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.form.seeIndex H reach
  refine ⟨site_bti hS4 _ H reach hbt, hlse, hbe, ?_, ?_⟩
  · intro st t1 v hr hm hp
    rw [hrd] at hp
    exact ldp_value_of_view hCL hS4 H reach sep hb hr hm
      (fun i hi => IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_site hCL hS4 H reach hr hm
        (hn i hi)) hp
  · intro st D hr hm
    rw [hrd]
    exact ldp_readReady hCL hS4 H reach sep hr hm (fun i hi => by rw [hb i hi]; rfl)
      (fun i hi => IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_site hCL hS4 H reach hr hm
        (hn i hi)) hlow D

/-- **The LDP sites at 1, 12, 15 from their view facts.** -/
private theorem site_of_ldp (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) {canon : InventoryWitnesses}
    {u : State} {c : Translate.Cfg} {acc : AccessDescriptor} (k : Nat)
    (hk : k = 1 ∨ k = 12 ∨ k = 15) (H : S3HypFullG canon inv u c acc)
    (hbt : u.regs.PSTATE.BTYPE = 0#2) (hv : LdpSite a0 a1 a2 a3 b0 b1 b2 b3 k u) :
    Site a0 a1 a2 a3 b0 b1 b2 b3 k u := by
  rcases hk with rfl | rfl | rfl
  · exact ldp_site I hI inv hCL hS4 hP hClean hDraws ⟨1#1, 1#7, 10#5, 0#5, 9#5⟩ a0 a1 _ H hbt hv
  · exact ldp_site I hI inv hCL hS4 hP hClean hDraws ⟨1#1, 3#7, 14#5, 0#5, 13#5⟩ a2 a3 _ H hbt hv
  · exact ldp_site I hI inv hCL hS4 hP hClean hDraws ⟨1#1, 3#7, 9#5, 1#5, 12#5⟩ b2 b3 _ H hbt hv

/-- **Step safety of the body from per-word inputs** (C-claim: the rebuild helpers above are
private; this is their public composition). With an extra kept predicate `X` (the join's
code/data image), the body's `hRebuild` is discharged by `rebuild_of_next` + `hS_of`, the RET
bound by `x30_bound` from the entry premise `hx`, and what is left per index is: the avoid
obligation `hav`, non-ERET words `hw`, the next word's VIEW `hNv` (its code bytes, its fetch walk
backed, the same VA half: `next_of_view` derives `NextWordFacts`), the inventory inclusion
`hinv`, the LDP sites from their view facts `hldpv`, and `X` kept `hX`. -/
theorem card_stepSafeR (X : State → Prop) (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    (base : BitVec 64) (g0 : Rs) (hout : ¬ InLine base 35 g0.x30) (hx : g0.x30.toNat < 2 ^ 55)
    (hav : ∀ k : Nat, k + 1 < 35 →
      FormAvoidsOkPL @scallPT userPcall inv (rebuildAvoid ++ btLocs) (words k))
    (hw : ∀ k : Nat, k + 1 < 35 → (words k).extractLsb' 12 20 ≠ eretTop)
    (hinv : ∀ f, f ∉ ls64Forms →
      (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome → (inv f).isSome)
    (hNv : ∀ (k : Nat) (s t : State), k + 1 < 35 →
      Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k s → X s → UserCycle real inv s t →
      (seeReset t).regs._PC.getLsbD 55 = (seeReset s).regs._PC.getLsbD 55 ∧
      (∃ e0 e1 e2 e3 : BitVec 8, codeWord e0 e1 e2 e3 = words (k + 1) ∧
        IsaWitness.Release.Export.CodeFetchView.CodeAtPC (seeReset t) (seeReset t).regs._PC
          e0 e1 e2 e3) ∧
      (∀ c, Translate.cfgAt (seeReset s) (seeReset s).regs._PC = some c →
        ∀ a ∈ (Translate.translate c (Translate.memOf (seeReset t)) fetchAccess
          (seeReset t).regs._PC).reads, ∀ i < 8,
          ((seeReset t).mem.get? (a + i)).isSome ∧ Translate.isMMIO (a + i) = false))
    (hldpv : ∀ (k : Nat) (s t : State), (k + 1 = 1 ∨ k + 1 = 12 ∨ k + 1 = 15) → k + 1 < 35 →
      Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k s → X s → UserCycle real inv s t →
      LdpSite a0 a1 a2 a3 b0 b1 b2 b3 (k + 1) (seeReset t))
    (hX : ∀ (k : Nat) (s t : State), k + 1 < 35 →
      Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k s → X s → UserCycle real inv s t → X t) :
    StepSafeG (UserCycle real inv)
      (LineI base 35 g0.x30
        (fun k s => Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k s ∧ X s)
        (Final a0 a1 a2 a3 b0 b1 b2 b3 g0)) (InLine base 35) (lineRank base 35) g0.x30 :=
  card_stepSafeX I hI inv hCL hS4 hP hClean hDraws X a0 a1 a2 a3 b0 b1 b2 b3 base g0 hout
    (fun k s' t' hk _ hI' hx' hc =>
      ⟨rebuild_of_next I hI inv a0 a1 a2 a3 b0 b1 b2 b3 g0
        (fun k s => Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k s ∧ X s) (fun _ _ h => h.1) hav hw
        (fun k s t hk h hc =>
          let ⟨hr, ⟨e0, e1, e2, e3, hw, hcode⟩, hd⟩ := hNv k s t hk h.1 h.2 hc
          ⟨e0, e1, e2, e3, hw, next_of_view I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3
            g0 hinv hav k s t hk h.1 hc hw hr hcode hd⟩)
        (hS_of inv a0 a1 a2 a3 b0 b1 b2 b3 g0
          (fun k s => Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k s ∧ X s) hS4
          (fun k s t c acc sF hl hk h hc B hb => site_of_ldp I hI inv hCL hS4 hP hClean hDraws
            a0 a1 a2 a3 b0 b1 b2 b3 (k + 1) hl B.H hb (hldpv k s t hl hk h.1 h.2 hc))
          (fun s t _ _ _ h hc _ => x30_bound I hI inv hCL hS4 hP hClean hDraws
            a0 a1 a2 a3 b0 b1 b2 b3 g0 hx s t h.1 hc))
        k s' t' hk ⟨hI', hx'⟩ hc,
       hX k s' t' hk hI' hx' hc⟩)


/-- **The card's start from the entry premises and view facts.** At the entry state `s` (PC at
`base`) the line invariant holds at index 0: `Inv 0 s` (with `g0 = track s.regs.gpr`) and `X s`.
The first word's facts come from the view: the fetch configuration in scope with output size below
56 bits (`hcfg0`), PC alignment, the code bytes at the PC (`hcode0`), the LDP view of word 0
(`hldp0`) and `BTYPE = 0` (D-LTBTYPE); its static word facts are `Words.word0_static`. The
chip, OS, entry-run, scope, emulator, user-state, LS64 and inventory premises are
`S3RebuildStart.start_of_entry`'s. -/
theorem card_init (X : State → Prop) (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (base : BitVec 64)
    (s : State) (hpc : s.regs._PC = base)
    (chip : ChipPremises (seeReset s)) (os : OsMaintainedPremises (seeReset s))
    (run : EntryRun (seeReset s)) (hcs : CfgScope (seeReset s))
    (hemu : ModelEmulatorOff (seeReset s))
    (hU : IsaWitness.Release.Export.CycleKeepsUserOk.userP (seeReset s))
    (hls : featureAt (seeReset s).regs .FEAT_LS64 = true → ∀ f ∈ ls64Forms, inv f = none)
    (hcanon : ∀ (f : Form) (w : FormWitness f), inv f = some w →
      IsaWitness.Release.Export.L6Retry.fullInventory f = some w)
    (hinv : ∀ f, f ∉ ls64Forms →
      (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome → (inv f).isSome)
    (hcfg0 : ∃ (c : Translate.Cfg) (acc : AccessDescriptor), ifetchAcc (seeReset s) = some acc ∧
      Translate.InScope (seeReset s) (seeReset s).regs._PC acc c ∧ c.oaBits < 56)
    (hal0 : (seeReset s).regs._PC.toNat % 4 = 0)
    (hcode0 : ∃ e0 e1 e2 e3 : BitVec 8, codeWord e0 e1 e2 e3 = words 0 ∧
      IsaWitness.Release.Export.CodeFetchView.CodeAtPC (seeReset s) (seeReset s).regs._PC
        e0 e1 e2 e3)
    (hldp0 : LdpSite a0 a1 a2 a3 b0 b1 b2 b3 0 (seeReset s))
    (hbt : (seeReset s).regs.PSTATE.BTYPE = 0#2)
    (hbn : Register.BTypeNext.get (seeReset s).regs = 0#2) (hX : X s) :
    LineI base 35 (track s.regs.gpr).x30
      (fun k s' => Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 (track s.regs.gpr) k s' ∧
        X s')
      (Final a0 a1 a2 a3 b0 b1 b2 b3 (track s.regs.gpr)) s.regs._PC s := by
  obtain ⟨e0, e1, e2, e3, hw, hcode⟩ := hcode0
  have hst := Words.word0_static
  rw [← hw] at hst
  obtain ⟨⟨f, h1, h2⟩, hl, hi, he, h3, hr⟩ := hst
  have N : NextWordFacts inv (seeReset s) e0 e1 e2 e3 :=
    ⟨hcfg0, hal0, hcode, ⟨f, h1, hinv f (Words.form_noLs64 (by decide) (hw ▸ h1)) h2⟩, hl, hi,
      he, h3, fun f0 g a b => hinv g (Words.formAbove_noLs64 (by decide) (hw ▸ b)) (hr f0 g a b)⟩
  obtain ⟨c, acc, sF, B⟩ := start_of_entry (real := real) chip os run hcs hemu hU N hls hcanon
  have hsite : Site a0 a1 a2 a3 b0 b1 b2 b3 0 (seeReset s) :=
    ldp_site I hI inv hCL hS4 hP hClean hDraws ⟨1#1, 1#7, 11#5, 1#5, 8#5⟩ b0 b1 _ B.H hbt hldp0
  have h0 := ready_of_start I hI inv a0 a1 a2 a3 b0 b1 b2 b3 0 s B hw N hsite hbn hbt
  refine Or.inl ⟨0, by decide, ?_, ⟨rfl, h0⟩, hX⟩
  rw [hpc]
  simp

/-- **The card's step over the view `XView`.** `card_stepSafeR` at `X := XView base g0.x0 g0.x1 …`,
with the LDP site facts (`hldpv`) discharged inside the card by `ldp_of_xview` and `bodyAll`. -/
theorem card_stepSafeV (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    (base : BitVec 64) (g0 : Rs) (hout : ¬ InLine base 35 g0.x30) (hx : g0.x30.toNat < 2 ^ 55)
    (hav : ∀ k : Nat, k + 1 < 35 →
      FormAvoidsOkPL @scallPT userPcall inv (rebuildAvoid ++ btLocs) (words k))
    (hw : ∀ k : Nat, k + 1 < 35 → (words k).extractLsb' 12 20 ≠ eretTop)
    (hinv : ∀ f, f ∉ ls64Forms →
      (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome → (inv f).isSome)
    (hNv : ∀ (k : Nat) (s t : State), k + 1 < 35 →
      Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k s →
      XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3 s → UserCycle real inv s t →
      (seeReset t).regs._PC.getLsbD 55 = (seeReset s).regs._PC.getLsbD 55 ∧
      (∃ e0 e1 e2 e3 : BitVec 8, codeWord e0 e1 e2 e3 = words (k + 1) ∧
        IsaWitness.Release.Export.CodeFetchView.CodeAtPC (seeReset t) (seeReset t).regs._PC
          e0 e1 e2 e3) ∧
      (∀ c, Translate.cfgAt (seeReset s) (seeReset s).regs._PC = some c →
        ∀ a ∈ (Translate.translate c (Translate.memOf (seeReset t)) fetchAccess
          (seeReset t).regs._PC).reads, ∀ i < 8,
          ((seeReset t).mem.get? (a + i)).isSome ∧ Translate.isMMIO (a + i) = false))
    (hX : ∀ (k : Nat) (s t : State), k + 1 < 35 →
      Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k s →
      XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3 s → UserCycle real inv s t →
      XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3 t) :
    StepSafeG (UserCycle real inv)
      (LineI base 35 g0.x30
        (fun k s => Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k s ∧
          XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3 s)
        (Final a0 a1 a2 a3 b0 b1 b2 b3 g0)) (InLine base 35) (lineRank base 35) g0.x30 :=
  card_stepSafeR I hI inv hCL hS4 hP hClean hDraws (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3)
    a0 a1 a2 a3 b0 b1 b2 b3 base g0 hout hx hav hw hinv hNv
    (fun k s t hj hk hI' hXs hc =>
      ldp_of_xview base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3 g0 t (k + 1) (hX k s t hk hI' hXs hc)
        (bodyAll I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 k hk s t hI' hc).2
        (by omega) rfl rfl)
    hX

/-- **The card's start over the view `XView`.** `card_init` at `X := XView base x0 x1 …` (the
entry `x0`, `x1`), with word 0's LDP site fact (`hldp0`) from `ldp_of_xview`. -/
theorem card_initV (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (base : BitVec 64)
    (s : State) (hpc : s.regs._PC = base)
    (chip : ChipPremises (seeReset s)) (os : OsMaintainedPremises (seeReset s))
    (run : EntryRun (seeReset s)) (hcs : CfgScope (seeReset s))
    (hemu : ModelEmulatorOff (seeReset s))
    (hU : IsaWitness.Release.Export.CycleKeepsUserOk.userP (seeReset s))
    (hls : featureAt (seeReset s).regs .FEAT_LS64 = true → ∀ f ∈ ls64Forms, inv f = none)
    (hcanon : ∀ (f : Form) (w : FormWitness f), inv f = some w →
      IsaWitness.Release.Export.L6Retry.fullInventory f = some w)
    (hinv : ∀ f, f ∉ ls64Forms →
      (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome → (inv f).isSome)
    (hcfg0 : ∃ (c : Translate.Cfg) (acc : AccessDescriptor), ifetchAcc (seeReset s) = some acc ∧
      Translate.InScope (seeReset s) (seeReset s).regs._PC acc c ∧ c.oaBits < 56)
    (hal0 : (seeReset s).regs._PC.toNat % 4 = 0)
    (hcode0 : ∃ e0 e1 e2 e3 : BitVec 8, codeWord e0 e1 e2 e3 = words 0 ∧
      IsaWitness.Release.Export.CodeFetchView.CodeAtPC (seeReset s) (seeReset s).regs._PC
        e0 e1 e2 e3)
    (hbt : (seeReset s).regs.PSTATE.BTYPE = 0#2)
    (hbn : Register.BTypeNext.get (seeReset s).regs = 0#2)
    (hX : XView base (track s.regs.gpr).x0 (track s.regs.gpr).x1 a0 a1 a2 a3 b0 b1 b2 b3 s) :
    LineI base 35 (track s.regs.gpr).x30
      (fun k s' => Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 (track s.regs.gpr) k s' ∧
        XView base (track s.regs.gpr).x0 (track s.regs.gpr).x1 a0 a1 a2 a3 b0 b1 b2 b3 s')
      (Final a0 a1 a2 a3 b0 b1 b2 b3 (track s.regs.gpr)) s.regs._PC s :=
  card_init I hI inv hCL hS4 hP hClean hDraws (XView base (track s.regs.gpr).x0 (track s.regs.gpr).x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3 base s hpc
    chip os run hcs hemu hU hls hcanon hinv hcfg0 hal0 hcode0
    (ldp_of_xview base (track s.regs.gpr).x0 (track s.regs.gpr).x1 a0 a1 a2 a3 b0 b1 b2 b3
      (track s.regs.gpr) s 0 hX rfl (by omega) rfl rfl) hbt hbn hX

/-- Word 0's low-half EL0 read frame. -/
private theorem frame0 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 0 s)
    (hcyc : UserCycle real inv s t)
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q)
    (sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s)) :
    ∀ x : BitVec 64, x.getLsbD 55 = false →
      Translate.el0ReadByte? t x = Translate.el0ReadByte? (seeReset s) x := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 0) H hcs hWR hRS hcyc.1
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨_, _, _, _, _, _, _, hfr⟩ := ldp_gprR I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf (by decide +kernel) ⟨1#1, 1#7, 11#5, 1#5, 8#5⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor (by decide +kernel) (by decide +kernel) b0 b1 hsite hend sep hcfg
  exact hfr

/-- Word 1's low-half EL0 read frame. -/
private theorem frame1 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 1 s)
    (hcyc : UserCycle real inv s t)
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q)
    (sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s)) :
    ∀ x : BitVec 64, x.getLsbD 55 = false →
      Translate.el0ReadByte? t x = Translate.el0ReadByte? (seeReset s) x := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 1) H hcs hWR hRS hcyc.1
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨_, _, _, _, _, _, _, hfr⟩ := ldp_gprR I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf (by decide +kernel) ⟨1#1, 1#7, 10#5, 0#5, 9#5⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor (by decide +kernel) (by decide +kernel) a0 a1 hsite hend sep hcfg
  exact hfr

/-- Word 2's low-half EL0 read frame. -/
private theorem frame2 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 2 s)
    (hcyc : UserCycle real inv s t)
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q)
    (sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s)) :
    ∀ x : BitVec 64, x.getLsbD 55 = false →
      Translate.el0ReadByte? t x = Translate.el0ReadByte? (seeReset s) x := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 2) H hcs hWR hRS hcyc.1
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨sExec, ⟨sF, drawn, reach⟩, _, _, hm, _⟩ := Steps.step2 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact fun x _ => cycle_el0ReadByte hCL hS4 H reach hm hcfg sep x

/-- Word 3's low-half EL0 read frame. -/
private theorem frame3 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 3 s)
    (hcyc : UserCycle real inv s t)
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q)
    (sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s)) :
    ∀ x : BitVec 64, x.getLsbD 55 = false →
      Translate.el0ReadByte? t x = Translate.el0ReadByte? (seeReset s) x := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 3) H hcs hWR hRS hcyc.1
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨sExec, ⟨sF, drawn, reach⟩, _, _, hm, _⟩ := Steps.step3 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact fun x _ => cycle_el0ReadByte hCL hS4 H reach hm hcfg sep x

/-- Word 4's low-half EL0 read frame. -/
private theorem frame4 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 4 s)
    (hcyc : UserCycle real inv s t)
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q)
    (sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s)) :
    ∀ x : BitVec 64, x.getLsbD 55 = false →
      Translate.el0ReadByte? t x = Translate.el0ReadByte? (seeReset s) x := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 4) H hcs hWR hRS hcyc.1
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨sExec, ⟨sF, drawn, reach⟩, _, _, hm, _⟩ := Steps.step4 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact fun x _ => cycle_el0ReadByte hCL hS4 H reach hm hcfg sep x

/-- Word 5's low-half EL0 read frame. -/
private theorem frame5 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 5 s)
    (hcyc : UserCycle real inv s t)
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q)
    (sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s)) :
    ∀ x : BitVec 64, x.getLsbD 55 = false →
      Translate.el0ReadByte? t x = Translate.el0ReadByte? (seeReset s) x := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 5) H hcs hWR hRS hcyc.1
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨sExec, ⟨sF, drawn, reach⟩, _, _, hm, _⟩ := Steps.step5 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact fun x _ => cycle_el0ReadByte hCL hS4 H reach hm hcfg sep x

/-- Word 6's low-half EL0 read frame. -/
private theorem frame6 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 6 s)
    (hcyc : UserCycle real inv s t)
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q)
    (sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s)) :
    ∀ x : BitVec 64, x.getLsbD 55 = false →
      Translate.el0ReadByte? t x = Translate.el0ReadByte? (seeReset s) x := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 6) H hcs hWR hRS hcyc.1
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨sExec, ⟨sF, drawn, reach⟩, _, _, hm, _⟩ := Steps.step6 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact fun x _ => cycle_el0ReadByte hCL hS4 H reach hm hcfg sep x

/-- Word 7's low-half EL0 read frame. -/
private theorem frame7 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 7 s)
    (hcyc : UserCycle real inv s t)
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q)
    (sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s)) :
    ∀ x : BitVec 64, x.getLsbD 55 = false →
      Translate.el0ReadByte? t x = Translate.el0ReadByte? (seeReset s) x := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 7) H hcs hWR hRS hcyc.1
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨sExec, ⟨sF, drawn, reach⟩, _, _, hm, _⟩ := Steps.step7 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact fun x _ => cycle_el0ReadByte hCL hS4 H reach hm hcfg sep x

/-- Word 8's low-half EL0 read frame. -/
private theorem frame8 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 8 s)
    (hcyc : UserCycle real inv s t)
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q)
    (sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s)) :
    ∀ x : BitVec 64, x.getLsbD 55 = false →
      Translate.el0ReadByte? t x = Translate.el0ReadByte? (seeReset s) x := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 8) H hcs hWR hRS hcyc.1
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨sExec, ⟨sF, drawn, reach⟩, _, _, hm, _⟩ := Steps.step8 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact fun x _ => cycle_el0ReadByte hCL hS4 H reach hm hcfg sep x

/-- Word 9's low-half EL0 read frame. -/
private theorem frame9 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 9 s)
    (hcyc : UserCycle real inv s t)
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q)
    (sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s)) :
    ∀ x : BitVec 64, x.getLsbD 55 = false →
      Translate.el0ReadByte? t x = Translate.el0ReadByte? (seeReset s) x := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 9) H hcs hWR hRS hcyc.1
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨sExec, ⟨sF, drawn, reach⟩, _, _, hm, _⟩ := Steps.step9 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact fun x _ => cycle_el0ReadByte hCL hS4 H reach hm hcfg sep x

/-- Word 10's low-half EL0 read frame. -/
private theorem frame10 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 10 s)
    (hcyc : UserCycle real inv s t)
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q)
    (sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s)) :
    ∀ x : BitVec 64, x.getLsbD 55 = false →
      Translate.el0ReadByte? t x = Translate.el0ReadByte? (seeReset s) x := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 10) H hcs hWR hRS hcyc.1
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨sExec, ⟨sF, drawn, reach⟩, _, _, hm, _⟩ := Steps.step10 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact fun x _ => cycle_el0ReadByte hCL hS4 H reach hm hcfg sep x

/-- Word 11's low-half EL0 read frame. -/
private theorem frame11 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 11 s)
    (hcyc : UserCycle real inv s t)
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q)
    (sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s)) :
    ∀ x : BitVec 64, x.getLsbD 55 = false →
      Translate.el0ReadByte? t x = Translate.el0ReadByte? (seeReset s) x := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 11) H hcs hWR hRS hcyc.1
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨sExec, ⟨sF, drawn, reach⟩, _, _, hm, _⟩ := Steps.step11 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact fun x _ => cycle_el0ReadByte hCL hS4 H reach hm hcfg sep x

/-- Word 12's low-half EL0 read frame. -/
private theorem frame12 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 12 s)
    (hcyc : UserCycle real inv s t)
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q)
    (sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s)) :
    ∀ x : BitVec 64, x.getLsbD 55 = false →
      Translate.el0ReadByte? t x = Translate.el0ReadByte? (seeReset s) x := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 12) H hcs hWR hRS hcyc.1
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨_, _, _, _, _, _, _, hfr⟩ := ldp_gprR I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf (by decide +kernel) ⟨1#1, 3#7, 14#5, 0#5, 13#5⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor (by decide +kernel) (by decide +kernel) a2 a3 hsite hend sep hcfg
  exact hfr

/-- Word 13's low-half EL0 read frame. -/
private theorem frame13 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 13 s)
    (hcyc : UserCycle real inv s t)
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q)
    (sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s)) :
    ∀ x : BitVec 64, x.getLsbD 55 = false →
      Translate.el0ReadByte? t x = Translate.el0ReadByte? (seeReset s) x := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 13) H hcs hWR hRS hcyc.1
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨sExec, ⟨sF, drawn, reach⟩, _, _, hm, _⟩ := Steps.step13 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact fun x _ => cycle_el0ReadByte hCL hS4 H reach hm hcfg sep x

/-- Word 14's low-half EL0 read frame. -/
private theorem frame14 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 14 s)
    (hcyc : UserCycle real inv s t)
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q)
    (sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s)) :
    ∀ x : BitVec 64, x.getLsbD 55 = false →
      Translate.el0ReadByte? t x = Translate.el0ReadByte? (seeReset s) x := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 14) H hcs hWR hRS hcyc.1
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨sExec, ⟨sF, drawn, reach⟩, _, _, hm, _⟩ := Steps.step14 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact fun x _ => cycle_el0ReadByte hCL hS4 H reach hm hcfg sep x

/-- Word 15's low-half EL0 read frame. -/
private theorem frame15 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 15 s)
    (hcyc : UserCycle real inv s t)
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q)
    (sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s)) :
    ∀ x : BitVec 64, x.getLsbD 55 = false →
      Translate.el0ReadByte? t x = Translate.el0ReadByte? (seeReset s) x := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 15) H hcs hWR hRS hcyc.1
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨_, _, _, _, _, _, _, hfr⟩ := ldp_gprR I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf (by decide +kernel) ⟨1#1, 3#7, 9#5, 1#5, 12#5⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor (by decide +kernel) (by decide +kernel) b2 b3 hsite hend sep hcfg
  exact hfr

/-- Word 16's low-half EL0 read frame. -/
private theorem frame16 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 16 s)
    (hcyc : UserCycle real inv s t)
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q)
    (sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s)) :
    ∀ x : BitVec 64, x.getLsbD 55 = false →
      Translate.el0ReadByte? t x = Translate.el0ReadByte? (seeReset s) x := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 16) H hcs hWR hRS hcyc.1
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨sExec, ⟨sF, drawn, reach⟩, _, _, hm, _⟩ := Steps.step16 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact fun x _ => cycle_el0ReadByte hCL hS4 H reach hm hcfg sep x

/-- Word 17's low-half EL0 read frame. -/
private theorem frame17 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 17 s)
    (hcyc : UserCycle real inv s t)
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q)
    (sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s)) :
    ∀ x : BitVec 64, x.getLsbD 55 = false →
      Translate.el0ReadByte? t x = Translate.el0ReadByte? (seeReset s) x := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 17) H hcs hWR hRS hcyc.1
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨sExec, ⟨sF, drawn, reach⟩, _, _, hm, _⟩ := Steps.step17 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact fun x _ => cycle_el0ReadByte hCL hS4 H reach hm hcfg sep x

/-- Word 18's low-half EL0 read frame. -/
private theorem frame18 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 18 s)
    (hcyc : UserCycle real inv s t)
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q)
    (sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s)) :
    ∀ x : BitVec 64, x.getLsbD 55 = false →
      Translate.el0ReadByte? t x = Translate.el0ReadByte? (seeReset s) x := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 18) H hcs hWR hRS hcyc.1
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨sExec, ⟨sF, drawn, reach⟩, _, _, hm, _⟩ := Steps.step18 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact fun x _ => cycle_el0ReadByte hCL hS4 H reach hm hcfg sep x

/-- Word 19's low-half EL0 read frame. -/
private theorem frame19 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 19 s)
    (hcyc : UserCycle real inv s t)
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q)
    (sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s)) :
    ∀ x : BitVec 64, x.getLsbD 55 = false →
      Translate.el0ReadByte? t x = Translate.el0ReadByte? (seeReset s) x := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 19) H hcs hWR hRS hcyc.1
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨sExec, ⟨sF, drawn, reach⟩, _, _, hm, _⟩ := Steps.step19 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact fun x _ => cycle_el0ReadByte hCL hS4 H reach hm hcfg sep x

/-- Word 20's low-half EL0 read frame. -/
private theorem frame20 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 20 s)
    (hcyc : UserCycle real inv s t)
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q)
    (sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s)) :
    ∀ x : BitVec 64, x.getLsbD 55 = false →
      Translate.el0ReadByte? t x = Translate.el0ReadByte? (seeReset s) x := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 20) H hcs hWR hRS hcyc.1
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨sExec, ⟨sF, drawn, reach⟩, _, _, hm, _⟩ := Steps.step20 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact fun x _ => cycle_el0ReadByte hCL hS4 H reach hm hcfg sep x

/-- Word 21's low-half EL0 read frame. -/
private theorem frame21 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 21 s)
    (hcyc : UserCycle real inv s t)
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q)
    (sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s)) :
    ∀ x : BitVec 64, x.getLsbD 55 = false →
      Translate.el0ReadByte? t x = Translate.el0ReadByte? (seeReset s) x := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 21) H hcs hWR hRS hcyc.1
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨sExec, ⟨sF, drawn, reach⟩, _, _, hm, _⟩ := Steps.step21 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact fun x _ => cycle_el0ReadByte hCL hS4 H reach hm hcfg sep x

/-- Word 22's low-half EL0 read frame. -/
private theorem frame22 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 22 s)
    (hcyc : UserCycle real inv s t)
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q)
    (sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s)) :
    ∀ x : BitVec 64, x.getLsbD 55 = false →
      Translate.el0ReadByte? t x = Translate.el0ReadByte? (seeReset s) x := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 22) H hcs hWR hRS hcyc.1
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨sExec, ⟨sF, drawn, reach⟩, _, _, hm, _⟩ := Steps.step22 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact fun x _ => cycle_el0ReadByte hCL hS4 H reach hm hcfg sep x

/-- Word 23's low-half EL0 read frame. -/
private theorem frame23 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 23 s)
    (hcyc : UserCycle real inv s t)
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q)
    (sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s)) :
    ∀ x : BitVec 64, x.getLsbD 55 = false →
      Translate.el0ReadByte? t x = Translate.el0ReadByte? (seeReset s) x := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 23) H hcs hWR hRS hcyc.1
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨sExec, ⟨sF, drawn, reach⟩, _, _, hm, _⟩ := Steps.step23 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact fun x _ => cycle_el0ReadByte hCL hS4 H reach hm hcfg sep x

/-- Word 24's low-half EL0 read frame. -/
private theorem frame24 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 24 s)
    (hcyc : UserCycle real inv s t)
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q)
    (sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s)) :
    ∀ x : BitVec 64, x.getLsbD 55 = false →
      Translate.el0ReadByte? t x = Translate.el0ReadByte? (seeReset s) x := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 24) H hcs hWR hRS hcyc.1
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨sExec, ⟨sF, drawn, reach⟩, _, _, hm, _⟩ := Steps.step24 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact fun x _ => cycle_el0ReadByte hCL hS4 H reach hm hcfg sep x

/-- Word 25's low-half EL0 read frame. -/
private theorem frame25 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 25 s)
    (hcyc : UserCycle real inv s t)
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q)
    (sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s)) :
    ∀ x : BitVec 64, x.getLsbD 55 = false →
      Translate.el0ReadByte? t x = Translate.el0ReadByte? (seeReset s) x := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 25) H hcs hWR hRS hcyc.1
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨sExec, ⟨sF, drawn, reach⟩, _, _, hm, _⟩ := Steps.step25 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact fun x _ => cycle_el0ReadByte hCL hS4 H reach hm hcfg sep x

/-- Word 26's low-half EL0 read frame. -/
private theorem frame26 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 26 s)
    (hcyc : UserCycle real inv s t)
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q)
    (sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s)) :
    ∀ x : BitVec 64, x.getLsbD 55 = false →
      Translate.el0ReadByte? t x = Translate.el0ReadByte? (seeReset s) x := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 26) H hcs hWR hRS hcyc.1
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨sExec, ⟨sF, drawn, reach⟩, _, _, hm, _⟩ := Steps.step26 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact fun x _ => cycle_el0ReadByte hCL hS4 H reach hm hcfg sep x

/-- Word 27's low-half EL0 read frame. -/
private theorem frame27 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 27 s)
    (hcyc : UserCycle real inv s t)
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q)
    (sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s)) :
    ∀ x : BitVec 64, x.getLsbD 55 = false →
      Translate.el0ReadByte? t x = Translate.el0ReadByte? (seeReset s) x := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 27) H hcs hWR hRS hcyc.1
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨sExec, ⟨sF, drawn, reach⟩, _, _, hm, _⟩ := Steps.step27 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact fun x _ => cycle_el0ReadByte hCL hS4 H reach hm hcfg sep x

/-- Word 28's low-half EL0 read frame. -/
private theorem frame28 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 28 s)
    (hcyc : UserCycle real inv s t)
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q)
    (sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s)) :
    ∀ x : BitVec 64, x.getLsbD 55 = false →
      Translate.el0ReadByte? t x = Translate.el0ReadByte? (seeReset s) x := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 28) H hcs hWR hRS hcyc.1
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨sExec, ⟨sF, drawn, reach⟩, _, _, hm, _⟩ := Steps.step28 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact fun x _ => cycle_el0ReadByte hCL hS4 H reach hm hcfg sep x

/-- Word 29's low-half EL0 read frame. -/
private theorem frame29 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 29 s)
    (hcyc : UserCycle real inv s t)
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q)
    (sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s)) :
    ∀ x : BitVec 64, x.getLsbD 55 = false →
      Translate.el0ReadByte? t x = Translate.el0ReadByte? (seeReset s) x := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 29) H hcs hWR hRS hcyc.1
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨sExec, ⟨sF, drawn, reach⟩, _, _, hm, _⟩ := Steps.step29 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact fun x _ => cycle_el0ReadByte hCL hS4 H reach hm hcfg sep x

/-- Word 30's low-half EL0 read frame. -/
private theorem frame30 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 30 s)
    (hcyc : UserCycle real inv s t)
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q)
    (sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s)) :
    ∀ x : BitVec 64, x.getLsbD 55 = false →
      Translate.el0ReadByte? t x = Translate.el0ReadByte? (seeReset s) x := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 30) H hcs hWR hRS hcyc.1
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨sExec, ⟨sF, drawn, reach⟩, _, _, hm, _⟩ := Steps.step30 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact fun x _ => cycle_el0ReadByte hCL hS4 H reach hm hcfg sep x

/-- Word 31's low-half EL0 read frame. -/
private theorem frame31 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 31 s)
    (hcyc : UserCycle real inv s t)
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q)
    (sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s)) :
    ∀ x : BitVec 64, x.getLsbD 55 = false →
      Translate.el0ReadByte? t x = Translate.el0ReadByte? (seeReset s) x := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 31) H hcs hWR hRS hcyc.1
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨sExec, ⟨sF, drawn, reach⟩, _, _, hm, _⟩ := Steps.step31 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact fun x _ => cycle_el0ReadByte hCL hS4 H reach hm hcfg sep x

/-- Word 32's low-half EL0 read frame. -/
private theorem frame32 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 32 s)
    (hcyc : UserCycle real inv s t)
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q)
    (sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s)) :
    ∀ x : BitVec 64, x.getLsbD 55 = false →
      Translate.el0ReadByte? t x = Translate.el0ReadByte? (seeReset s) x := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 32) H hcs hWR hRS hcyc.1
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨sExec, ⟨sF, drawn, reach⟩, _, _, hm, _⟩ := Steps.step32 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact fun x _ => cycle_el0ReadByte hCL hS4 H reach hm hcfg sep x

/-- Word 33's low-half EL0 read frame. -/
private theorem frame33 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 33 s)
    (hcyc : UserCycle real inv s t)
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q)
    (sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s)) :
    ∀ x : BitVec 64, x.getLsbD 55 = false →
      Translate.el0ReadByte? t x = Translate.el0ReadByte? (seeReset s) x := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, hsite, -⟩ := hI0
  have hend := kit_hend_of (w := words 33) H hcs hWR hRS hcyc.1
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨sExec, ⟨sF, drawn, reach⟩, _, _, hm, _⟩ := Steps.step33 I hI hCL hS4 hP hClean hDraws H hcyc hel _
    hf hsite hend rfl
  exact fun x _ => cycle_el0ReadByte hCL hS4 H reach hm hcfg sep x

/-- Word 34's (RET) EL0 read frame. -/
private theorem frame34 (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) (s t : State)
    (hI0 : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 34 s)
    (hcyc : UserCycle real inv s t)
    (hcfg : ∀ q, Translate.cfgAt t q = Translate.cfgAt (seeReset s) q)
    (sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint (seeReset s)) :
    ∀ x : BitVec 64, x.getLsbD 55 = false →
      Translate.el0ReadByte? t x = Translate.el0ReadByte? (seeReset s) x := by
  obtain ⟨htr, c0, acc, H, hcs, hWR, hRS, hf, hel, ⟨hreach, hlow⟩, -⟩ := hI0
  have hend := kit_hend_of (w := words 34) H hcs hWR hRS hcyc.1
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  obtain ⟨_, _, sExec, ⟨sF, drawn, reach⟩, hm⟩ := ret_gpr_KR I hI hCL hS4 hP hClean hDraws H hcyc _
    hf (by decide +kernel) ⟨30#5⟩ (by decide +kernel) hreach rfl hlow hend
  exact fun x _ => cycle_el0ReadByte hCL hS4 H reach hm hcfg sep x

/-- **V3: the body's read frame (low half).** A body cycle from a state with the line invariant and
the view `XView` keeps every low-half EL0 byte read: the fetch prefix sets descriptor flags only
(`ReadDescDisjoint` from `XView`), register words and RET write no memory, the LDP words' planned
reads update flags only (`SvebCycleFrame`); the configuration is kept by `S3Rebuild.next_agree`
under `hav`. The LDP read frame is low-half only (`PlannedReadPost`). -/
theorem body_read_frame (base pa pb a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) :
    ∀ (k : Nat) (s t : State), k < 35 →
      FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid (words k) →
      Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k s →
      XView base pa pb a0 a1 a2 a3 b0 b1 b2 b3 s → UserCycle real inv s t →
      ∀ x : BitVec 64, x.getLsbD 55 = false →
        Translate.el0ReadByte? t x = Translate.el0ReadByte? s x := by
  intro k s t hk havk hI' hX hc x hx
  obtain ⟨c, acc, sF, B⟩ := start_of_ready I hI inv a0 a1 a2 a3 b0 b1 b2 b3 k s hI'.2
  have hcfg := IsaWitness.Release.Export.SvebM1b.cfg_of_seeAgree
    (IsaWitness.Release.Export.S3Rebuild.next_agree B havk hc)
  have sep := hX.2.1
  rw [← IsaWitness.Release.Export.SvebM1b.el0_seeReset s x]
  exact match k, hk, hI' with
  | 0, _, h => frame0 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 s t h hc hcfg sep x hx
  | 1, _, h => frame1 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 s t h hc hcfg sep x hx
  | 2, _, h => frame2 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 s t h hc hcfg sep x hx
  | 3, _, h => frame3 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 s t h hc hcfg sep x hx
  | 4, _, h => frame4 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 s t h hc hcfg sep x hx
  | 5, _, h => frame5 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 s t h hc hcfg sep x hx
  | 6, _, h => frame6 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 s t h hc hcfg sep x hx
  | 7, _, h => frame7 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 s t h hc hcfg sep x hx
  | 8, _, h => frame8 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 s t h hc hcfg sep x hx
  | 9, _, h => frame9 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 s t h hc hcfg sep x hx
  | 10, _, h => frame10 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 s t h hc hcfg sep x hx
  | 11, _, h => frame11 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 s t h hc hcfg sep x hx
  | 12, _, h => frame12 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 s t h hc hcfg sep x hx
  | 13, _, h => frame13 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 s t h hc hcfg sep x hx
  | 14, _, h => frame14 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 s t h hc hcfg sep x hx
  | 15, _, h => frame15 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 s t h hc hcfg sep x hx
  | 16, _, h => frame16 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 s t h hc hcfg sep x hx
  | 17, _, h => frame17 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 s t h hc hcfg sep x hx
  | 18, _, h => frame18 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 s t h hc hcfg sep x hx
  | 19, _, h => frame19 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 s t h hc hcfg sep x hx
  | 20, _, h => frame20 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 s t h hc hcfg sep x hx
  | 21, _, h => frame21 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 s t h hc hcfg sep x hx
  | 22, _, h => frame22 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 s t h hc hcfg sep x hx
  | 23, _, h => frame23 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 s t h hc hcfg sep x hx
  | 24, _, h => frame24 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 s t h hc hcfg sep x hx
  | 25, _, h => frame25 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 s t h hc hcfg sep x hx
  | 26, _, h => frame26 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 s t h hc hcfg sep x hx
  | 27, _, h => frame27 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 s t h hc hcfg sep x hx
  | 28, _, h => frame28 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 s t h hc hcfg sep x hx
  | 29, _, h => frame29 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 s t h hc hcfg sep x hx
  | 30, _, h => frame30 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 s t h hc hcfg sep x hx
  | 31, _, h => frame31 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 s t h hc hcfg sep x hx
  | 32, _, h => frame32 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 s t h hc hcfg sep x hx
  | 33, _, h => frame33 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 s t h hc hcfg sep x hx
  | 34, _, h => frame34 I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 s t h hc hcfg sep x hx
  | _ + 35, h, _ => absurd h (by omega)

/-- **The card's view at the next cycle start** (lessThanBit V3, P2): one body cycle keeps
`XView`. Bytes: `body_read_frame` (all view bytes are below bit 55). Read/descriptor separation,
Normal leaves, fetch backing and fetchability: the two flag-only hops of the cycle
(`SvebCycleTaken.cycle_taken`) with the configuration kept. -/
private theorem body_xview (base pa pb a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs) :
    ∀ (k : Nat) (s t : State), k < 35 →
      FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid (words k) →
      Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k s →
      XView base pa pb a0 a1 a2 a3 b0 b1 b2 b3 s → UserCycle real inv s t →
      XView base pa pb a0 a1 a2 a3 b0 b1 b2 b3 t := by
  intro k s t hk havk hI' hX hc
  have hR := body_read_frame I hI inv hCL hS4 hP hClean hDraws base pa pb a0 a1 a2 a3 b0 b1 b2 b3
    g0 k s t hk havk hI' hX hc
  obtain ⟨c, acc, sF, B⟩ := start_of_ready I hI inv a0 a1 a2 a3 b0 b1 b2 b3 k s hI'.2
  obtain ⟨sX, t1, c1, t2, c2⟩ :=
    IsaWitness.Release.Export.SvebCycleTaken.cycle_taken B havk hc
  have c2' : ∀ va, Translate.cfgAt (seeReset t) va = Translate.cfgAt sX va := fun va => (c2 va).trans (c1 va).symm
  have rd : ∀ x : BitVec 64, x.getLsbD 55 = false →
      Translate.el0ReadByte? (seeReset t) x = Translate.el0ReadByte? (seeReset s) x := by
    intro x hx
    rw [IsaWitness.Release.Export.SvebM1b.el0_seeReset,
      IsaWitness.Release.Export.SvebM1b.el0_seeReset]
    exact hR x hx
  have nl : ∀ x, IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) x →
      IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset t) x := fun x h =>
    IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_of_taken t2 c2'
      (IsaWitness.Release.Export.SvebLeafFlags.normalLeaf_of_taken t1 c1 h)
  have fp : ∀ x, (Translate.el0FetchPA? (seeReset s) x).isSome →
      (Translate.el0FetchPA? (seeReset t) x).isSome := fun x h =>
    IsaWitness.Release.Export.SvebCycleTaken.fetchPA_of_taken t2 c2'
      (IsaWitness.Release.Export.SvebCycleTaken.fetchPA_of_taken t1 c1 h)
  obtain ⟨hC, hD, hA, hB, ha, hb, hF, hbase⟩ := hX
  refine ⟨fun j hj => ?_, ?_, fun i hi => ?_, fun i hi => ?_, ha, hb, ?_, hbase⟩
  · obtain ⟨r0, r1, r2, r3, f0, f1, f2, f3⟩ := hC j hj
    obtain ⟨l0, l1, l2, l3⟩ := code_lo55 hbase hj
    exact ⟨(rd _ l0).trans r0, (rd _ l1).trans r1, (rd _ l2).trans r2, (rd _ l3).trans r3,
      fp _ f0, fp _ f1, fp _ f2, fp _ f3⟩
  · exact IsaWitness.Release.Export.SvebViewKeep.readDesc_of_taken t2 c2'
      (IsaWitness.Release.Export.SvebViewKeep.readDesc_of_taken t1 c1 hD)
  · exact ⟨(rd _ (obj_lo55 ha hi)).trans (hA i hi).1, nl _ (hA i hi).2⟩
  · exact ⟨(rd _ (obj_lo55 hb hi)).trans (hB i hi).1, nl _ (hB i hi).2⟩
  · intro j hj c' hc' a' ha' i hi
    have hcs : Translate.cfgAt (seeReset s) (base + BitVec.ofNat 64 (4 * j)) = some c' :=
      (c2 _).symm.trans hc'
    have hcx : Translate.cfgAt sX (base + BitVec.ofNat 64 (4 * j)) = some c' := (c1 _).trans hcs
    rw [IsaWitness.Release.Export.SvebCycleTaken.reads_of_taken t2 hcx,
      IsaWitness.Release.Export.SvebCycleTaken.reads_of_taken t1 hcs] at ha'
    obtain ⟨h1, h2⟩ := hF j hj c' hcs a' ha' i hi
    exact ⟨IsaWitness.Release.Export.SvebViewKeep.dom_of_taken t2 _
      (IsaWitness.Release.Export.SvebViewKeep.dom_of_taken t1 _ h1), h2⟩

/-- **The next word's view facts** (`card_stepSafeR`'s `hNv`) from the line's PC fact and the
view: the next PC is `base + 4 (k+1)` (`bodyAll`, `pc_next`), in the low half like the current
one (the base bound), with the code bytes of `XView` at the next state (`body_xview`) and its
fetch walk backed (`FetchBacked` at the next state, the configuration kept by `cycle_taken` and
the same VA half, `cfgAt_sameVARange`). -/
private theorem body_next (base pa pb a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (g0 : Rs)
    (k : Nat) (s t : State) (hk : k + 1 < 35)
    (havk : FormAvoidsOkPL @scallPT userPcall inv rebuildAvoid (words k))
    (hI' : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k s)
    (hXs : XView base pa pb a0 a1 a2 a3 b0 b1 b2 b3 s)
    (hpc : s.regs._PC = base + BitVec.ofNat 64 (4 * k)) (hc : UserCycle real inv s t) :
    (seeReset t).regs._PC.getLsbD 55 = (seeReset s).regs._PC.getLsbD 55 ∧
      (∃ e0 e1 e2 e3 : BitVec 8, codeWord e0 e1 e2 e3 = words (k + 1) ∧
        IsaWitness.Release.Export.CodeFetchView.CodeAtPC (seeReset t) (seeReset t).regs._PC
          e0 e1 e2 e3) ∧
      (∀ c, Translate.cfgAt (seeReset s) (seeReset s).regs._PC = some c →
        ∀ a ∈ (Translate.translate c (Translate.memOf (seeReset t)) fetchAccess
          (seeReset t).regs._PC).reads, ∀ i < 8,
          ((seeReset t).mem.get? (a + i)).isSome ∧ Translate.isMMIO (a + i) = false) := by
  have hXt := body_xview I hI inv hCL hS4 hP hClean hDraws base pa pb a0 a1 a2 a3 b0 b1 b2 b3 g0
    k s t (by omega) havk hI' hXs hc
  have hp := (bodyAll I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 k hk s t hI'
    hc).1
  have hpt : (seeReset t).regs._PC = base + BitVec.ofNat 64 (4 * (k + 1)) := by
    show t.regs._PC = _
    rw [hp]; exact pc_next base _ k hpc
  have hps : (seeReset s).regs._PC = base + BitVec.ofNat 64 (4 * k) := hpc
  have hbase := hXs.2.2.2.2.2.2.2
  have l1 := (code_lo55 hbase hk).1
  have l0 := (code_lo55 hbase (by omega : k < 35)).1
  have hr : (seeReset t).regs._PC.getLsbD 55 = (seeReset s).regs._PC.getLsbD 55 := by
    rw [hpt, hps, l1, l0]
  obtain ⟨c, acc, sF, B⟩ := start_of_ready I hI inv a0 a1 a2 a3 b0 b1 b2 b3 k s hI'.2
  obtain ⟨_, _, _, _, c2⟩ := IsaWitness.Release.Export.SvebCycleTaken.cycle_taken B havk hc
  refine ⟨hr, ⟨cb (k + 1) 0, cb (k + 1) 1, cb (k + 1) 2, cb (k + 1) 3, codeWord_cb (k + 1) hk,
    by rw [hpt]; exact hXt.1 (k + 1) hk⟩, ?_⟩
  intro c' hc' a ha i hi
  have hct : Translate.cfgAt (seeReset t) (seeReset t).regs._PC = some c' := by
    rw [c2, IsaWitness.Release.Export.SvebViewKeep.cfgAt_sameHalf (seeReset s) _ (seeReset s).regs._PC hr]
    exact hc'
  rw [hpt] at hct ha
  exact hXt.2.2.2.2.2.2.1 (k + 1) hk c' hct a ha i hi

/-- **Step safety over the view, with no view hypotheses** (lessThanBit V3): `card_stepSafeX` at
`X := XView base x0 x1 …`, the line's PC fact carried in the rebuild's precondition. The next
word's view facts (`body_next`), the LDP sites (`ldp_of_xview`) and `XView` kept (`body_xview`)
are proved in the card; what remains is the per-word avoid obligation `hav`, the non-ERET words
`hw`, the inventory inclusion `hinv`, and the return address off the line and below bit 55. -/
theorem card_stepSafeW (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (base : BitVec 64) (g0 : Rs)
    (hout : ¬ InLine base 35 g0.x30) (hx : g0.x30.toNat < 2 ^ 55)
    (hav : ∀ k : Nat, k + 1 < 35 →
      FormAvoidsOkPL @scallPT userPcall inv (rebuildAvoid ++ btLocs) (words k))
    (hw : ∀ k : Nat, k + 1 < 35 → (words k).extractLsb' 12 20 ≠ eretTop)
    (hinv : ∀ f, f ∉ ls64Forms →
      (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome → (inv f).isSome) :
    StepSafeG (UserCycle real inv)
      (LineI base 35 g0.x30
        (fun k s => Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k s ∧
          XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3 s)
        (Final a0 a1 a2 a3 b0 b1 b2 b3 g0)) (InLine base 35) (lineRank base 35) g0.x30 :=
  card_stepSafeX I hI inv hCL hS4 hP hClean hDraws
    (XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3) a0 a1 a2 a3 b0 b1 b2 b3 base g0 hout
    (fun k s' t' hk hpc hI' hx' hc =>
      ⟨rebuild_of_next I hI inv a0 a1 a2 a3 b0 b1 b2 b3 g0
        (fun k s => Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k s ∧
          XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3 s ∧
          s.regs._PC = base + BitVec.ofNat 64 (4 * k)) (fun _ _ h => h.1) hav hw
        (fun k s t hk h hc =>
          let ⟨hr, ⟨e0, e1, e2, e3, hw, hcode⟩, hd⟩ := body_next I hI inv hCL hS4 hP hClean hDraws
            base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3 g0 k s t hk
            (formAvoidsOkPL_append_left (hav k hk)) h.1 h.2.1 h.2.2 hc
          ⟨e0, e1, e2, e3, hw, next_of_view I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3
            g0 hinv hav k s t hk h.1 hc hw hr hcode hd⟩)
        (hS_of inv a0 a1 a2 a3 b0 b1 b2 b3 g0
          (fun k s => Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k s ∧
            XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3 s ∧
            s.regs._PC = base + BitVec.ofNat 64 (4 * k)) hS4
          (fun k s t c acc sF hl hk h hc B hb => site_of_ldp I hI inv hCL hS4 hP hClean hDraws
            a0 a1 a2 a3 b0 b1 b2 b3 (k + 1) hl B.H hb
            (ldp_of_xview base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3 g0 t (k + 1)
              (body_xview I hI inv hCL hS4 hP hClean hDraws base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3
                g0 k s t (by omega) (formAvoidsOkPL_append_left (hav k hk)) h.1 h.2.1 hc)
              (bodyAll I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 g0 k hk s t h.1
                hc).2
              (by omega) rfl rfl))
          (fun s t _ _ _ h hc _ => x30_bound I hI inv hCL hS4 hP hClean hDraws
            a0 a1 a2 a3 b0 b1 b2 b3 g0 hx s t h.1 hc))
        k s' t' hk ⟨hI', hx', hpc⟩ hc,
       body_xview I hI inv hCL hS4 hP hClean hDraws base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3 g0
         k s' t' (by omega) (formAvoidsOkPL_append_left (hav k hk)) hI' hx' hc⟩)



/-- The site facts at word `k < 35` from the S3 hypotheses and `BTYPE = 0`: the LDP view at the
four LDP words (0, 1, 12, 15) and the `x30` bound at the RET (34); the rest need only `BTYPE`. -/
private theorem site_env (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) {canon : InventoryWitnesses}
    {u : State} {c : Translate.Cfg} {acc : AccessDescriptor} (k : Nat) (hk : k < 35)
    (H : S3HypFullG canon inv u c acc) (hbt : u.regs.PSTATE.BTYPE = 0#2)
    (hldp : k = 0 ∨ k = 1 ∨ k = 12 ∨ k = 15 → LdpSite a0 a1 a2 a3 b0 b1 b2 b3 k u)
    (h34 : k = 34 → (u.regs.gpr[30]).toNat < 2 ^ 55) :
    Site a0 a1 a2 a3 b0 b1 b2 b3 k u := by
  match k, hk with
  | 0, _ => exact ldp_site I hI inv hCL hS4 hP hClean hDraws ⟨1#1, 1#7, 11#5, 1#5, 8#5⟩ b0 b1 _
              H hbt (hldp (by decide))
  | 1, _ => exact site_of_ldp I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 1
              (by decide) H hbt (hldp (by decide))
  | 2, _ => exact site_reg inv hS4 _ H hbt
  | 3, _ => exact site_reg inv hS4 _ H hbt
  | 4, _ => exact site_reg inv hS4 _ H hbt
  | 5, _ => exact site_reg inv hS4 _ H hbt
  | 6, _ => exact site_reg inv hS4 _ H hbt
  | 7, _ => exact site_reg inv hS4 _ H hbt
  | 8, _ => exact site_reg inv hS4 _ H hbt
  | 9, _ => exact site_reg inv hS4 _ H hbt
  | 10, _ => exact site_reg inv hS4 _ H hbt
  | 11, _ => exact site_reg inv hS4 _ H hbt
  | 12, _ => exact site_of_ldp I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 12
              (by decide) H hbt (hldp (by decide))
  | 13, _ => exact site_reg inv hS4 _ H hbt
  | 14, _ => exact site_reg inv hS4 _ H hbt
  | 15, _ => exact site_of_ldp I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 15
              (by decide) H hbt (hldp (by decide))
  | 16, _ => exact site_reg inv hS4 _ H hbt
  | 17, _ => exact site_reg inv hS4 _ H hbt
  | 18, _ => exact site_reg inv hS4 _ H hbt
  | 19, _ => exact site_reg inv hS4 _ H hbt
  | 20, _ => exact site_reg inv hS4 _ H hbt
  | 21, _ => exact site_reg inv hS4 _ H hbt
  | 22, _ => exact site_reg inv hS4 _ H hbt
  | 23, _ => exact site_reg inv hS4 _ H hbt
  | 24, _ => exact site_reg inv hS4 _ H hbt
  | 25, _ => exact site_reg inv hS4 _ H hbt
  | 26, _ => exact site_reg inv hS4 _ H hbt
  | 27, _ => exact site_reg inv hS4 _ H hbt
  | 28, _ => exact site_reg inv hS4 _ H hbt
  | 29, _ => exact site_reg inv hS4 _ H hbt
  | 30, _ => exact site_reg inv hS4 _ H hbt
  | 31, _ => exact site_reg inv hS4 _ H hbt
  | 32, _ => exact site_reg inv hS4 _ H hbt
  | 33, _ => exact site_reg inv hS4 _ H hbt
  | 34, _ => exact ⟨fun s0 h => site_reg inv hS4 _ H hbt _ s0 h, h34 rfl⟩
  | _ + 35, hk => omega

/-- **B2, `hEnv`'s body half.** An environment step from a body state `s` to `p` keeps the
registers (`EnvChain`); with `p`'s own view facts (`XView p`: code/object bytes, residency, walks),
and its data-memory backing and fetch configuration (TrustV's `OwnStepW` endpoint clause), the
body invariant holds at `p` at the same index. The register part of
`Ready` is carried by the equality (`SvebEnvRebuild.env_start`); every memory part is rebuilt at `p`. -/
theorem card_envInv (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (base : BitVec 64) (g0 : Rs)
    (hinv : ∀ f, f ∉ ls64Forms →
      (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome → (inv f).isSome)
    (k : Nat) (hk : k < 35) (s p : State)
    (hI' : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k s)
    (hpc : s.regs._PC = base + BitVec.ofNat 64 (4 * k))
    (hreg : p.regs = s.regs)
    (hXp : XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3 p)
    (hdb : DataMemoryBacked (seeReset p))
    (hcfg : ∃ (c : Translate.Cfg) (acc : AccessDescriptor), ifetchAcc (seeReset p) = some acc ∧
      Translate.InScope (seeReset p) (seeReset p).regs._PC acc c ∧ c.oaBits < 56) :
    Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k p := by
  have hreg' : (seeReset p).regs = (seeReset s).regs :=
    IsaWitness.Release.Export.SvebEnvRebuild.seeReset_regs hreg
  obtain ⟨c, acc, sF, B⟩ := start_of_ready I hI inv a0 a1 a2 a3 b0 b1 b2 b3 k s hI'.2
  obtain ⟨-, -, -, -, -, -, -, -, hsite, -, -, -, -, -, hal0, hbn0, -, hbt⟩ := hI'.2
  have htrp : track p.regs.gpr = run a0 a1 a2 a3 b0 b1 b2 b3 g0 k := by rw [hreg]; exact hI'.1
  have hpcp : (seeReset p).regs._PC = base + BitVec.ofNat 64 (4 * k) := by
    show p.regs._PC = _; rw [hreg]; exact hpc
  have hbtp : (seeReset p).regs.PSTATE.BTYPE = 0#2 := by rw [hreg']; exact hbt
  have hst : (∃ f, classifyForm (codeWord (cb k 0) (cb k 1) (cb k 2) (cb k 3)) = some f ∧
        (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome) ∧
      LdxpOverlap128Word (codeWord (cb k 0) (cb k 1) (cb k 2) (cb k 3)) = false ∧
      ImpDefSysWord (codeWord (cb k 0) (cb k 1) (cb k 2) (cb k 3)) = false ∧
      EsbWord (codeWord (cb k 0) (cb k 1) (cb k 2) (cb k 3)) = false ∧
      WordOK357S (codeWord (cb k 0) (cb k 1) (cb k 2) (cb k 3)) ∧
      (∀ f0 f, classifyForm (codeWord (cb k 0) (cb k 1) (cb k 2) (cb k 3)) = some f0 →
        classifyFormAbove f0.seeIndex (codeWord (cb k 0) (cb k 1) (cb k 2) (cb k 3)) = some f →
        (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome = true) := by
    rw [codeWord_cb k hk]
    rcases Nat.eq_zero_or_pos k with rfl | h1
    · exact Words.word0_static
    · exact Words.words_static k h1 hk
  obtain ⟨⟨f, h1, h2⟩, hl, hi, he, h3, hr⟩ := hst
  have N : NextWordFacts inv (seeReset p) (cb k 0) (cb k 1) (cb k 2) (cb k 3) :=
    ⟨hcfg, by rw [hreg']; exact hal0, by rw [hpcp]; exact hXp.1 k hk,
      ⟨f, h1, hinv f (Words.form_noLs64 hk (codeWord_cb k hk ▸ h1)) h2⟩, hl, hi, he, h3,
      fun f0 g a b => hinv g (Words.formAbove_noLs64 hk (codeWord_cb k hk ▸ b)) (hr f0 g a b)⟩
  obtain ⟨c', acc', sF', B'⟩ := IsaWitness.Release.Export.SvebEnvRebuild.env_start B hreg hdb N
  have hsp : Site a0 a1 a2 a3 b0 b1 b2 b3 k (seeReset p) :=
    site_env I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 k hk B'.H hbtp
      (fun hj => ldp_of_xview base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3 g0 p k hXp htrp hj rfl rfl)
      (fun h => by subst h; rw [hreg']; exact hsite.2)
  exact ⟨htrp, ready_of_start I hI inv a0 a1 a2 a3 b0 b1 b2 b3 k p B' (codeWord_cb k hk) N hsp
    (by rw [hreg']; exact hbn0) hbtp⟩


/-- **B1, `hInvK`'s body half.** The body invariant at word `k` carried from `p` to an EL0 state
`s` with `p`'s PC, GPRs and `BTYPE` (a resume target): the register-level parts (`track gpr`,
`BTYPE`, alignment, the RET's `x30` bound) by the equalities, the system half fresh at `s` from the
entry facts (as `card_init` does at word 0, over `start_of_entry`), the code and LDP bytes from
`XView s`. -/
theorem card_resumeInv (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (base : BitVec 64) (g0 : Rs)
    (hcanon : ∀ (f : Form) (w : FormWitness f), inv f = some w →
      IsaWitness.Release.Export.L6Retry.fullInventory f = some w)
    (hinv : ∀ f, f ∉ ls64Forms →
      (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome → (inv f).isSome)
    (k : Nat) (hk : k < 35) (p s : State)
    (hI' : Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k p)
    (hpc : p.regs._PC = base + BitVec.ofNat 64 (4 * k))
    (hpcs : s.regs._PC = p.regs._PC) (hgpr : s.regs.gpr = p.regs.gpr)
    (hbt : s.regs.PSTATE.BTYPE = p.regs.PSTATE.BTYPE)
    (hXs : XView base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3 s)
    (chip : ChipPremises (seeReset s)) (os : OsMaintainedPremises (seeReset s))
    (hrun : EntryRun (seeReset s)) (hcs : CfgScope (seeReset s))
    (hemu : ModelEmulatorOff (seeReset s))
    (hU : IsaWitness.Release.Export.CycleKeepsUserOk.userP (seeReset s))
    (hls : featureAt (seeReset s).regs .FEAT_LS64 = true → ∀ f ∈ ls64Forms, inv f = none)
    (hcfg0 : ∃ (c : Translate.Cfg) (acc : AccessDescriptor), ifetchAcc (seeReset s) = some acc ∧
      Translate.InScope (seeReset s) (seeReset s).regs._PC acc c ∧ c.oaBits < 56)
    (hbn : Register.BTypeNext.get (seeReset s).regs = 0#2) :
    Inv I hI (real := real) inv a0 a1 a2 a3 b0 b1 b2 b3 g0 k s := by
  obtain ⟨-, -, -, -, -, -, -, -, hsite, -, -, -, -, -, hal0, -, -, hbt0⟩ := hI'.2
  have htrs : track s.regs.gpr = run a0 a1 a2 a3 b0 b1 b2 b3 g0 k := by rw [hgpr]; exact hI'.1
  have hpcR : (seeReset s).regs._PC = base + BitVec.ofNat 64 (4 * k) := by
    show s.regs._PC = _; rw [hpcs]; exact hpc
  have hbtR : (seeReset s).regs.PSTATE.BTYPE = 0#2 := by
    show s.regs.PSTATE.BTYPE = _; rw [hbt]; exact hbt0
  have hal : (seeReset s).regs._PC.toNat % 4 = 0 := by
    show s.regs._PC.toNat % 4 = 0; rw [hpcs]; exact hal0
  have hst : (∃ f, classifyForm (codeWord (cb k 0) (cb k 1) (cb k 2) (cb k 3)) = some f ∧
        (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome) ∧
      LdxpOverlap128Word (codeWord (cb k 0) (cb k 1) (cb k 2) (cb k 3)) = false ∧
      ImpDefSysWord (codeWord (cb k 0) (cb k 1) (cb k 2) (cb k 3)) = false ∧
      EsbWord (codeWord (cb k 0) (cb k 1) (cb k 2) (cb k 3)) = false ∧
      WordOK357S (codeWord (cb k 0) (cb k 1) (cb k 2) (cb k 3)) ∧
      (∀ f0 f, classifyForm (codeWord (cb k 0) (cb k 1) (cb k 2) (cb k 3)) = some f0 →
        classifyFormAbove f0.seeIndex (codeWord (cb k 0) (cb k 1) (cb k 2) (cb k 3)) = some f →
        (IsaWitness.Release.Export.L6Retry.fullInventory f).isSome = true) := by
    rw [codeWord_cb k hk]
    rcases Nat.eq_zero_or_pos k with rfl | h1
    · exact Words.word0_static
    · exact Words.words_static k h1 hk
  obtain ⟨⟨f, h1, h2⟩, hl, hi, he, h3, hr⟩ := hst
  have N : NextWordFacts inv (seeReset s) (cb k 0) (cb k 1) (cb k 2) (cb k 3) :=
    ⟨hcfg0, hal, by rw [hpcR]; exact hXs.1 k hk,
      ⟨f, h1, hinv f (Words.form_noLs64 hk (codeWord_cb k hk ▸ h1)) h2⟩, hl, hi, he, h3,
      fun f0 g a b => hinv g (Words.formAbove_noLs64 hk (codeWord_cb k hk ▸ b)) (hr f0 g a b)⟩
  obtain ⟨c, acc, sF, B⟩ := start_of_entry (real := real) chip os hrun hcs hemu hU N hls hcanon
  have hsp : Site a0 a1 a2 a3 b0 b1 b2 b3 k (seeReset s) :=
    site_env I hI inv hCL hS4 hP hClean hDraws a0 a1 a2 a3 b0 b1 b2 b3 k hk B.H hbtR
      (fun hj => ldp_of_xview base g0.x0 g0.x1 a0 a1 a2 a3 b0 b1 b2 b3 g0 s k hXs htrs hj rfl rfl)
      (fun h => by subst h; show (s.regs.gpr[30]).toNat < _; rw [hgpr]; exact hsite.2)
  exact ⟨htrs, ready_of_start I hI inv a0 a1 a2 a3 b0 b1 b2 b3 k s B (codeWord_cb k hk) N hsp hbn
    hbtR⟩

end Close

end CertiFFI.Generic.Card.LessThanBit
