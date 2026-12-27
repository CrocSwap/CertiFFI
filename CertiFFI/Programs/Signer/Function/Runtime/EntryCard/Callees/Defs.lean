/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Defs
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.TrustVSystem
public import CertiFFI.Card.Rules.Release.Export.CalleeSummary.Defs
public import CertiFFI.Card.Bridge.Release.Export.FormInventory
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.Cursor

/-! D2712. Shared shape of the function-entry contracts of IsCanonical's
callees. The cut is the callee's first instruction. Nothing here mentions
a later state in an entry predicate. -/
open IsaWitness.Release.Export.Assumptions (ChipPremises)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
open CertiFFI.Card.Interrupt.Entry
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine OSWitness.Deploy
open OSWitness.Standard.SealStep
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open CertiFFI.Card.Rules.Release.Export.CalleeSummary (AbiFrame SysFrame Resumes)
abbrev invF := CertiFFI.Card.Bridge.Release.Export.FormInventory.fullInventory
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open CertiFFI.Card.Execution.Assumptions
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path (Walks)
set_option autoImplicit false

/-- System-side entry facts that name no address range: `CardEntryS` without its payload leaves
and line walk, plus `BTYPE = 0`. -/
structure SysEntry (s : State) : Prop where
  host : HostCfg (seeReset s)
  chip : ChipPremises (seeReset s)
  os : IsaWitness.Std.Release.OsMaintainedPremises (seeReset s)
  run : IsaWitness.Release.Export.S3RebuildStart.EntryRun (seeReset s)
  cfgScope : IsaWitness.Std.Cycle.Proof.CfgScope (seeReset s)
  emu : ModelEmulatorOff (seeReset s)
  user : IsaWitness.Release.Export.CycleKeepsUserOk.userP (seeReset s)
  cfg0 : ∃ (c : Translate.Cfg) (acc : AccessDescriptor), ifetchAcc (seeReset s) = some acc ∧
    Translate.InScope (seeReset s) (seeReset s).regs._PC acc c ∧ c.oaBits < 56
  btypeNext : Register.BTypeNext.get (seeReset s).regs = 0#2
  btype : s.regs.PSTATE.BTYPE = 0#2
  feat : featureAt s.regs .FEAT_DIT = true ∧ featureAt s.regs .FEAT_SSBS = true
  featOff : featureAt s.regs .FEAT_NV2 = false ∧ featureAt s.regs .FEAT_GCS = false ∧
    featureAt s.regs .FEAT_PMUv3_ICNTR = false
  /-- FEAT_LS64 is not implemented, so the full inventory starts at the entry word. -/
  ls64 : featureAt (seeReset s).regs .FEAT_LS64 = false
  tlb : Register.__tlb_enabled.get s.regs = false
  a64 : s.regs.«__ThisInstrEnc» ≠ .__T16

/-- `progress` on the same path, with every pre-state PC inside the callee's `region`. -/
def confined (main N : Nat) (ret : VA) (region : VA → Prop) (W : List RunStep → VA → Prop)
    (post : State → Prop) (k : LinuxK) (s : State) : Prop :=
  ∃ xs ks os t, PathOf (user main) k s xs ks os k t ∧ xs.length ≤ N ∧
    CardReturned ret t ∧ (∀ st ∈ xs, ¬ CardReturned ret st.pre ∧ region st.pre.regs._PC) ∧
    post t ∧ boundedWrites W xs

theorem confined.progress {main N : Nat} {ret : VA} {region : VA → Prop}
    {W : List RunStep → VA → Prop} {post : State → Prop} {k : LinuxK} {s : State}
    (h : confined main N ret region W post k s) : progress main N ret W post k s :=
  let ⟨xs, ks, os, t, path, len, ret, each, post, writes⟩ := h
  ⟨xs, ks, os, t, path, len, ret, fun st mem => (each st mem).1, post, writes⟩

/-- What the caller needs to continue at the return state `t` of a call entered at `s`: the ABI
and system frames, the cycle-start bundle for its next word (`Resumes`, at the full inventory),
the vector low halves, the extra user registers (FPCR, DIT, SSBS, thread pointers), the chain of translation-preserving hops from entry to return (`Walks`:
configuration, descriptor separation, no-alias, writability and fetchability transport along it),
and every low byte outside the tag-closed write set `F`. -/
structure Continues (F : VA → Prop) (s t : State) : Prop where
  abi : AbiFrame s t
  sys : SysFrame s t
  btype : t.regs.PSTATE.BTYPE = 0#2
  quiet : IsaWitness.ModelIface.Arch.Export.QuietPoll.QuietPend t.regs
  resumes : Resumes Rat invF s t
  vectors : ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128
  extra : CertiFFI.Card.Rules.Release.Export.SvebM1b.ExtraKept s.regs t.regs
  walks : Walks (seeReset s) (seeReset t)
  frame : ∀ q : VA, q.getLsbD 55 = false → ¬ TagClosed F q →
    Translate.el0ReadByte? (seeReset t) q = Translate.el0ReadByte? (seeReset s) q

/-- Every low-half address. -/
def Low (v : VA) : Prop := v.getLsbD 55 = false

end CertiFFI.Programs.Signer.Runtime.EntryCard.Callees
end
