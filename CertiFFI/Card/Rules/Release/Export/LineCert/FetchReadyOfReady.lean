/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.CodeFetchView
public import CertiFFI.Card.Rules.Release.Export.S3Rebuild
public import CertiFFI.Card.Rules.Release.Export.SvebCardKit
public import CertiFFI.Card.Rules.Release.Export.SvebSiteFrame
public import CertiFFI.Card.Rules.Release.TwoRun.SecKeep
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed
public import CertiFFI.Card.Rules.Release.Export.LineCert.Defs

/-!
# `Release.Export.LineCert.FetchReadyOfReady`: the two-run fetch premise from a line's `Ready` (P3a)

`fetchReady_of_ready`: at a state with LineCert's `Ready k` (the cycle-start bundle for word `k`),
`TwoRun.FetchReady pubMem` holds, given the three facts `Ready` does not carry:
* `htab`: the walk reads are public (`TablesPublic`, a labelling fact);
* `hpub`: the fetched word's four bytes are public (likewise);
* `hreg`: the PC's translation regime is EL2&0. `Ready` admits an EL1&0 regime (`cfgAt` allows it
  when EL2 is disabled), and `FetchReady.inScope` names `Regime_EL20`.

Every other field comes from `S3HypFullG` (`fetchReady_of_s3`): the registers from its
`UserReadyCycle`, `nonSecure`, `memCfg` and `hnoIllegal`; `EDSCR.HDE` from the kernel-maintained
atoms; the TLB bit from `cfgAt`; the fetch's translation from `StartX`'s `fetchWord?` (the single
`fetchAccess` result) and `tr`'s mapped outcome (bytes outside MMIO and present); the scope at the
fetch-register update by `WalkRegsEq` (`fetchInstrRegs _ none` changes no walk register).
-/

@[expose] public section
open CertiFFI.Card.Rules.Release.Export.LineCert
open CertiFFI.Card.Rules.Release.Export.SveV1Closed
open CertiFFI.Card.Rules.Release.TwoRun
namespace CertiFFI.Card.Rules.Release.Export.LineCert.FetchReadyOfReady
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.UserView
open IsaWitness.Std.TwoRun IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.TwoRun.WalkCongr
set_option autoImplicit false

private theorem walkRegsEq_fetchInstrRegs_none (r : Regs) :
    WalkRegsEq r (IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs r none) := by
  refine ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, ?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  intro reg hreg
  have hne : reg ≠ .__InstructionStep := by
    intro h; subst h; exact absurd hreg (by decide)
  simp [IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs, Register.__InstructionStep,
    Register.BTypeCompatible, Regs.ref_Bool, hne]

/-- The fetch-register update (`fetchInstrRegs _ none`) does not change the translation
configuration. -/
theorem cfgAt_fetchInstrRegs_none (u : State) (va : BitVec 64) :
    Translate.cfgAt
      { u with regs := IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs u.regs none } va =
      Translate.cfgAt u va := by
  haveI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_StepFacts
  exact (CertiFFI.Card.Rules.Release.TwoRun.cfgAt_eq_of_walkRegsEqHDE_closed
    (walkRegsEqHDE_of_walkRegsEq (walkRegsEq_fetchInstrRegs_none u.regs)) va).symm

/-- The fetch scope at a state holds at its fetch-register update. -/
private theorem inScope_fetchInstrRegs_none [IsaWitness.ModelIface.Step.StepFacts]
    {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Translate.Cfg}
    (hI : Translate.InScope s va acc c) :
    Translate.InScope
      { s with regs := IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs s.regs none } va acc c := by
  have hw := walkRegsEq_fetchInstrRegs_none s.regs
  have hs : SamePub (fun _ => True) s
      { s with regs := IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs s.regs none } :=
    samePub_of_sameNonReg ⟨hw, rfl⟩
  have hcfg : Translate.cfgAt s va =
      Translate.cfgAt
        { s with regs := IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs s.regs none } va :=
    CertiFFI.Card.Rules.Release.TwoRun.cfgAt_eq_of_walkRegsEqHDE_closed (walkRegsEqHDE_of_walkRegsEq hw) va
  have hrv := fun {α : Type} {m : SailM α} (hm : WalkCongr m) => runVal_eq_of_walkCongr hm hs
  refine {
    cfg := hcfg.symm.trans hI.cfg
    el0 := hI.el0
    nonsecure := hI.nonsecure
    kind := hI.kind
    plain := hI.plain
    s1on := (hrv (WalkCongrLeaf.ArmFull.Functions.AArch64_S1Enabled c.regime
      acc.acctype)).symm.trans hI.s1on
    execEL0 := hI.execEL0
    aarch64 := hI.aarch64
    aa64el0 := hI.aa64el0
    noA32 := hI.noA32
    curSS := (hrv (WalkCongrLeaf.ArmFull.Functions.CurrentSecurityState ())).symm.trans hI.curSS
    noSPE := hI.noSPE
    debugQuiet := by
      have hg := hrv (WalkCongrLeaf.ArmFull.Functions.AArch64_GenerateDebugExceptions ())
      have hh := hrv (WalkCongrLeaf.ArmFull.Functions.HaltOnBreakpointOrWatchpoint ())
      rw [← hg, ← hh]; exact hI.debugQuiet
    descMem := hI.descMem
  }

private theorem okResult_some {r : Translate.Result} {pa : Nat}
    {upd : Option Translate.LeafUpdate} (h : Translate.okResult r = some (pa, upd)) :
    ∃ alt ∈ r.alts, ∃ a g p, alt.outcome = .ok pa a g p ∧ alt.update = upd := by
  unfold Translate.okResult at h
  rcases e : r.alts with _ | ⟨⟨o, up⟩, _ | ⟨b, l⟩⟩ <;> rw [e] at h
  · cases h
  · cases o with
    | ok pa' a g p =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨_, List.Mem.head _, a, g, p, rfl, rfl⟩
    | _ => cases h
  · cases o <;> cases h

private theorem tlb_of_cfgAt {s : State} {va : BitVec 64} {c : Translate.Cfg}
    (h : Translate.cfgAt s va = some c) : Register.__tlb_enabled.get s.regs = false := by
  cases e : Register.__tlb_enabled.get s.regs
  · rfl
  · exfalso
    have e' : s.regs.bank_Bool Bank_Bool.__tlb_enabled = true := e
    unfold Translate.cfgAt at h
    simp [e', Translate.need] at h

private theorem hde_of_cfg {s : State} (h : Cfg s) :
    _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1 := by
  have hat := h.software.atoms (.sys32 ._EDSCR 14 1 0#1) (List.Mem.head _)
  simp only [Atom.holds, beq_iff_eq] at hat
  exact hat

/-- **`FetchReady` from the S3 cycle-start hypotheses** at a state whose PC fetches a word, given
public tables and code bytes and the EL2&0 regime at the PC. -/
theorem fetchReady_of_s3 {canon inv : InventoryWitnesses} {u : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {w : BitVec 32} (pubMem : Nat → Prop)
    (H : S3HypFullG canon inv u c acc) (hw : fetchWord? u u.regs._PC = some w)
    (hal : u.regs._PC.toNat % 4 = 0)
    (htab : IsaWitness.Release.TwoRun.TablesPublic pubMem
      { u with regs := IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs u.regs none })
    (hpub : ∀ (c' : Translate.Cfg) pa upd, Translate.cfgAt u u.regs._PC = some c' →
      Translate.okResult (Translate.translate c' (Translate.memOf u) fetchAccess u.regs._PC) =
        some (pa, upd) → ∀ i < 4, pubMem (pa + i))
    (hreg : ∀ c' : Translate.Cfg, Translate.cfgAt u u.regs._PC = some c' →
      c'.regime = .Regime_EL20) :
    IsaWitness.Release.TwoRun.FetchReady pubMem u := by
  haveI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.step_StepFacts
  haveI := CertiFFI.Card.Rules.Release.Export.SveV1Closed.arch_S3Fetch
  have hscope : Translate.InScope u u.regs._PC acc c := by
    cases H.tr with
    | mapped hI _ _ => exact hI
    | fault _ _ hI _ _ => exact hI
  have hfa : Translate.accessOf acc true = fetchAccess :=
    IsaWitness.ModelIface.Arch.S3Fetch.Facts.ifetchAcc_access H.hacc
  obtain ⟨pa, upd, hok⟩ : ∃ pa upd, Translate.okResult
      (Translate.translate c (Translate.memOf u) fetchAccess u.regs._PC) = some (pa, upd) := by
    cases h : Translate.okResult (Translate.translate c (Translate.memOf u) fetchAccess
      u.regs._PC) with
    | none =>
      unfold fetchWord? el0FetchByte? at hw
      simp [hscope.cfg, h] at hw
    | some p => exact ⟨p.1, p.2, rfl⟩
  obtain ⟨alt, halt, a, g, p, hout, hupd⟩ := okResult_some hok
  have hkind : acc.acctype = .AccessType_IFETCH := by
    have h1 := congrArg Translate.Access.fetch hfa
    have h2 : (acc.acctype == .AccessType_IFETCH) = true := by
      simpa [Translate.accessOf, fetchAccess] using h1
    cases e : acc.acctype <;> rw [e] at h2 <;> first | rfl | cases h2
  have hbytes : ∀ i < 4, Translate.isMMIO (pa + i) = false ∧ pubMem (pa + i) ∧
      ((Translate.applyUpdate c.ee u.mem upd).get? (pa + i)).isSome := by
    intro i hi
    cases H.tr with
    | mapped _ _ allOk =>
      rw [hfa] at allOk
      obtain ⟨pa', a', g', p', ho, hm, -, hp⟩ := allOk alt halt
      rw [hout] at ho
      cases ho
      exact ⟨hm i hi, hpub c pa upd hscope.cfg hok i hi, hupd ▸ hp i hi⟩
    | fault k lvl _ _ allFault =>
      rw [hfa] at allFault
      have := allFault alt halt
      rw [hout] at this
      cases this
  obtain ⟨hrme, hel3, hns⟩ := H.nonSecure
  refine ⟨hal, H.ready.aarch64, H.hnoIllegal, H.ready.el0, H.ready.noAArch32Above,
    H.ready.securityEncoding, ?_, H.ready.cfg.debugOff.mdscr.1, H.ready.cfg.debugOff.mdscr.2,
    hde_of_cfg H.ready.cfg, tlb_of_cfgAt hscope.cfg, hrme, H.memCfg.lse2, htab,
    acc, c, pa, upd, H.hacc, hkind, hreg c hscope.cfg, inScope_fetchInstrRegs_none hscope, hok,
    hbytes⟩
  simp only [IsaWitness.Std.Mem.security0, hrme, hel3]
  simp only [Bool.false_eq_true, ite_false, Bool.not_true]
  rw [if_pos (by simpa using hns)]

section Line
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
  {real : Type} [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)
  (words : Nat → BitVec 32)

/-- **`FetchReady` from a line's `Ready k`** (P3a), given public tables and code bytes and the
EL2&0 regime at the PC. -/
theorem fetchReady_of_ready (Site : Nat → State → Prop) (k : Nat) (u : State)
    (pubMem : Nat → Prop)
    (htab : IsaWitness.Release.TwoRun.TablesPublic pubMem
      { u with regs := IsaWitness.ModelIface.Step.TwoRun.fetchInstrRegs u.regs none })
    (hpub : ∀ (c' : Translate.Cfg) pa upd, Translate.cfgAt u u.regs._PC = some c' →
      Translate.okResult (Translate.translate c' (Translate.memOf u) fetchAccess u.regs._PC) =
        some (pa, upd) → ∀ i < 4, pubMem (pa + i))
    (hreg : ∀ c' : Translate.Cfg, Translate.cfgAt u u.regs._PC = some c' →
      c'.regime = .Regime_EL20)
    (hR : CertiFFI.Card.Rules.Release.Export.LineCert.Ready I hI (real := real) inv words Site k u) :
    IsaWitness.Release.TwoRun.FetchReady pubMem u := by
  obtain ⟨c0, acc, H, -, -, -, -, -, -, hX⟩ := hR
  obtain ⟨-, -, -, -, hw, hal, -⟩ := hX
  exact fetchReady_of_s3 pubMem H hw hal htab hpub hreg

end Line
end CertiFFI.Card.Rules.Release.Export.LineCert.FetchReadyOfReady
