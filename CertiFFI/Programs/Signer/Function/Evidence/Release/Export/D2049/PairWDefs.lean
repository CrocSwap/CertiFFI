/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdstU
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.LineCertS3
public import CertiFFI.Card.Rules.Release.Export.LineCert.Pair
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit16Defs

open IsaWitness.Release.Export.CardCycle (FormRunOkAt)
open IsaWitness.Release.Export.CardNoRetry (NonRaiserWord)
open IsaWitness.Release.Export.S3Rebuild (NextWordFacts)
open IsaWitness.Release.Export.S3RebuildCfg (rebuildAvoid)
open IsaWitness.Release.Export.SvebM1b (btLocs eretTop)
open IsaWitness.Release.Export.CycleKeepsUserSplitPL (userPcall)
open IsaWitness.Release.Export.CycleKeepsUserSplitPT (scallPT)
open IsaWitness.Release.Export.S3Rebuild (Start)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.PairW
set_option autoImplicit false
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Release CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.S3RebuildStart
open IsaWitness.Release.Export.SveV1Closed
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.LineCertS3 (WithS3Facts s4F cclF pnsF)
open CertiFFI.Card.Rules.Release.Export.LineCert ( Ready)
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open IsaWitness.Release.Export.Assumptions
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open CertiFFI.Card.Rules.Release.Export.SvebM1b CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPL
  CertiFFI.Card.Rules.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CodeFetchView
  IsaWitness.Release CertiFFI.Card.Rules.Release.Export.S3RebuildCfg IsaWitness.Release.Export.CardCycle
  IsaWitness.Release.Export.CardNoRetry
open IsaWitness.Std.TwoRun (Lab SLab SLow Low)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.LineCertS3 (LineRunHyps w_line_run cb word0 static0 x0F)
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness (stK regsK regs_stK seeReset_stK)

section Hyps
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
  [IsaWitness.ModelIface.ModelFacts.ForArch]
  (real : Type) [SailReal real]

/-- `ready_pair`'s hypotheses, as the D2189 generator nests them. -/
abbrev ReadyPairHyps : Prop :=
  ∃ (inv : InventoryWitnesses) (words : Nat → BitVec 32) (Site : Nat → State → Prop)
    (Regs : Nat → Vector (BitVec 64) 31 → Prop) (n : Nat) (base ret : BitVec 64)
    (Fin : State → Prop) (lab : Nat → Lab) (k : Nat), k < n ∧
  ∃ (s s' : State),
    SLow (LineCert.lineLab I hI (real := real) inv words Site Regs n base ret Fin lab k) s s'

/-- `hprog_of_line`'s hypotheses. -/
abbrev HprogHyps : Prop :=
  ∃ (inv : InventoryWitnesses) (words : Nat → BitVec 32) (Site : Nat → State → Prop)
    (Regs : Nat → Vector (BitVec 64) 31 → Prop) (n : Nat) (base ret : BitVec 64)
    (Fin : State → Prop), ¬ InLine base n ret ∧
    (∀ k, k < n → ∀ (u : State) (c0 : Translate.Cfg) (acc : AccessDescriptor),
      S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) inv u c0 acc → Site k u →
      FormRunOkAt real inv u (words k)) ∧
    (∀ k, k < n → NonRaiserWord (words k) = true) ∧
  ∃ (k : Nat), k < n ∧ ∃ (s : State),
    LineCert.lineSInv I hI (real := real) inv words Site Regs n base ret Fin k s

/-- `hup_of_line`'s hypotheses. -/
abbrev HupHyps : Prop :=
  ∃ (inv : InventoryWitnesses) (words : Nat → BitVec 32) (Site : Nat → State → Prop)
    (Regs : Nat → Vector (BitVec 64) 31 → Prop) (n : Nat) (base ret : BitVec 64)
    (Fin : State → Prop), 0 < n ∧
    (∀ k : Nat, k + 1 < n →
      FormAvoidsOkPL @scallPT userPcall inv (rebuildAvoid ++ btLocs) (words k)) ∧
    (∀ k : Nat, k + 1 < n → (words k).extractLsb' 12 20 ≠ eretTop) ∧
    (∀ (k : Nat) (s t : State), k + 1 < n →
      LineCert.Inv I hI (real := real) inv words Site Regs k s → UserCycle real inv s t →
      ∃ e0 e1 e2 e3 : BitVec 8, IsaWitness.Release.Export.CodeFetchView.codeWord e0 e1 e2 e3 = words (k + 1) ∧
        NextWordFacts inv (seeReset t) e0 e1 e2 e3) ∧
    (∀ (k : Nat) (s t : State) (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State),
      k + 1 < n → LineCert.Inv I hI (real := real) inv words Site Regs k s →
      UserCycle real inv s t → Start real inv t c acc (words (k + 1)) sF →
      (seeReset t).regs.PSTATE.BTYPE = 0#2 → Site (k + 1) (seeReset t)) ∧
    (∀ k s t, k + 1 < n → s.regs._PC = base + BitVec.ofNat 64 (4 * k) →
      LineCert.Inv I hI (real := real) inv words Site Regs k s → UserCycle real inv s t →
      t.regs._PC = base + BitVec.ofNat 64 (4 * (k + 1)) ∧ Regs (k + 1) t.regs.gpr) ∧
    (∀ s t, s.regs._PC = base + BitVec.ofNat 64 (4 * (n - 1)) →
      LineCert.Inv I hI (real := real) inv words Site Regs (n - 1) s → UserCycle real inv s t →
      t.regs._PC = ret ∧ Fin t) ∧
    (∀ k u t, k < n → u.regs._PC = base + BitVec.ofNat 64 (4 * k) →
      LineCert.Inv I hI (real := real) inv words Site Regs k u → UserCycle real inv u t →
      QuietPend u.regs → QuietPend t.regs) ∧
  ∃ (k : Nat), k < n ∧ ∃ (s t : State),
    LineCert.lineSInv I hI (real := real) inv words Site Regs n base ret Fin k s ∧
      UserCycle real inv s t

end Hyps

/-- The low limb word 0 (`LDP x8, x11, [x1, #8]`, VA `0x48`) really loads at `stK b`: the secret
byte at `0x48` (`LtbCt0Witness.secByte`), `0` at `true`, `1` at `false`. -/
abbrev loK (b : Bool) : BitVec 64 := if b then 0#64 else 1#64

/-- The pair's line site: word 0's LDP site, at the pair the run's memory holds. -/
abbrev siteK : Nat → State → Prop := fun _ u =>
  ∃ lo : BitVec 64, LineCert.siteLdp (CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbWitness.cardWord 0) x0F lo 0 u

/-- The pair's line exit: X8 loaded with the run's low limb, X11 with zero, the rest kept. -/
abbrev finK : State → Prop := fun t =>
  ∃ lo : BitVec 64, t.regs.gpr = (regsK.gpr.setIfInBounds 8 lo).setIfInBounds 11 0

/-- The pair's labelling at every index: `SvebKit16.labK` (public registers: the rebuild
locations; public memory `pubK`: all but the two secret limbs). -/
abbrev labP : Nat → Lab := fun _ => CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.SvebKit16.labK

/-- D2305 witness kind of `w_ready_pair`. -/
def w_ready_pair_kind : String := "synthesized"

/-- D2305 witness kind of `w_hprog_of_line`. -/
def w_hprog_of_line_kind : String := "synthesized"

/-- D2305 witness kind of `w_hup_of_line`. -/
def w_hup_of_line_kind : String := "synthesized"

/-- D2305 witness kind of `w_readyInit`. -/
def w_readyInit_kind : String := "synthesized"

/-- D2305 witness kind of `w_lineInit`. -/
def w_lineInit_kind : String := "synthesized"

/-- D2305 witness kind of `w_ready_of_start`. -/
def w_ready_of_start_kind : String := "synthesized"

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.PairW
