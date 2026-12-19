/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.FreeObj.Mem
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Site
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Mrs
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Branch
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.LoadR
/-! Per-step site predicates of the free path (as `DecRef.Site`). The tail branch (8) is `siteB`.
The TLS read (19) requires the fine-grained trap off. Steps 15 and 16 (`ldr` register offset,
`UXTX`) are `siteLdR`. -/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl CertiFFI.Card.Rules.Release.Export.LineCert
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.FreeObj
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export
open Push (rdv rdv_eq ldVal)
set_option autoImplicit false

/-- The word at trace step `k`. -/
abbrev words (k : Nat) : BitVec 32 := word (idx k)

def siteLd (k : Nat) (see : Int) (dsz : Nat) (Rn : BitVec 5) (off : BitVec 64) (u : State) :
    Prop :=
  siteLoadUB (words k) see dsz Rn off u ∧
    loadBindsB (words k) see dsz dsz false Rn off (ldVal (dsz / 8) Rn off u) u

/-- The 8-byte value at `X[Rn] + regOff Rm UXTX sh`. -/
def ldValR (Rn Rm : BitVec 5) (sh : Nat) (u : State) : BitVec 64 :=
  (rdv 8 u (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 Rn u.regs +
    Step.KitLoadReg.regOff Rm (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind 3#3) sh
      u.regs)).setWidth 64

/-- A register-offset `ldr Xt, [Xn, Xm{, lsl #sh}]` site and its value binding. -/
def siteLdR (k : Nat) (Rn Rm : BitVec 5) (sh : Nat) (u : State) : Prop :=
  Step.siteLoadR (words k) Forms.LoadStore.LdrReg.form.seeIndex 64 Rn Rm
      (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind 3#3) sh u ∧
    Step.loadBindsR (words k) Forms.LoadStore.LdrReg.form.seeIndex 64 64 false Rn Rm
      (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind 3#3) sh (ldValR Rn Rm sh u) u

def Site : Nat → State → Prop
  | 0 => siteLd 0 Forms.LoadStore.LdrImmU.form.seeIndex 32 0#5 4#64
  | 3 => Step.siteBcond (words 3)
  | 5 => Step.siteBcond (words 5)
  | 7 => Step.siteBcond (words 7)
  | 8 => Step.siteB (words 8)
  | 12 => siteLd 12 Forms.LoadStore.LdrImmU.form.seeIndex 64 8#5 3520#64
  | 15 => siteLdR 15 8#5 9#5 0
  | 16 => siteLdR 16 8#5 10#5 3
  | 17 => Step.siteCbz (words 17)
  | 18 => siteLd 18 Forms.LoadStore.LdrImmU.form.seeIndex 64 0#5 0#64
  | 19 => fun u => siteReg (words 19) u ∧ Step.FgtTpidrOff u.regs
  | 21 => Step.siteBcond (words 21)
  | 22 => siteLd 22 Forms.LoadStore.LdrImmU.form.seeIndex 64 0#5 24#64
  | 23 => siteLd 23 Forms.LoadStore.LdrImmU.form.seeIndex 32 0#5 16#64
  | 24 => siteStoreUB (words 24) Forms.LoadStore.StrImmU.form.seeIndex 64 0#5 24#64
  | 25 => siteStoreUB (words 25) Forms.LoadStore.StrImmU.form.seeIndex 64 1#5 0#64
  | 27 => siteStoreUB (words 27) Forms.LoadStore.StrImmU.form.seeIndex 32 0#5 16#64
  | 28 => Step.siteBcond (words 28)
  | 29 => siteRet (words 29)
  | k => siteReg (words k)

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.FreeObj
