/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef.Mem
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Site
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Mrs
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Branch
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step.LoadR
/-! Per-step site predicates of the Local trace (as `Alloc.Site`). The TLS read (28) requires
the fine-grained trap off. Steps 24 and 25 (`ldr` register offset, `UXTX`) are `siteLdR`
(`Step.siteLoadR` and `Step.loadBindsR` of the 8 bytes at `X[Rn] + regOff`). -/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl CertiFFI.Card.Rules.Release.Export.LineCert
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef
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

/-- An `ldp` at offset `off` from `SP`. -/
def siteLdpSp (k : Nat) (x : Forms.LoadStore.LdpOffset.Fields) (off : BitVec 64) (u : State) :
    Prop :=
  siteLdpB (words k) x (rdv 8 u (KitLdpPost.baseVal 31#5 u.regs + off))
    (rdv 8 u (KitLdpPost.baseVal 31#5 u.regs + off + 8#64)) u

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
  | 0 => siteStpPre (words 0) x0
  | 1 => siteStpOff (words 1) x1
  | 2 => siteStpOff (words 2) x2
  | 3 => siteStpOff (words 3) x3
  | 5 => siteLd 5 Forms.LoadStore.LdrImmU.form.seeIndex 32 0#5 0#64
  | 7 => Step.siteBcond (words 7)
  | 10 => siteLd 10 Forms.LoadStore.LdrImmU.form.seeIndex 32 0#5 4#64
  | 13 => Step.siteBcond (words 13)
  | 16 => Step.siteCbz (words 16)
  | 17 => siteBl (words 17)
  | 21 => siteLd 21 Forms.LoadStore.LdrImmU.form.seeIndex 64 8#5 3584#64
  | 24 => siteLdR 24 8#5 9#5 0
  | 25 => siteLdR 25 8#5 10#5 3
  | 26 => Step.siteCbz (words 26)
  | 27 => siteLd 27 Forms.LoadStore.LdrImmU.form.seeIndex 64 0#5 0#64
  | 28 => fun u => siteReg (words 28) u ∧ Step.FgtTpidrOff u.regs
  | 30 => Step.siteBcond (words 30)
  | 31 => siteLd 31 Forms.LoadStore.LdrImmU.form.seeIndex 64 0#5 24#64
  | 32 => siteLd 32 Forms.LoadStore.LdrImmU.form.seeIndex 32 0#5 16#64
  | 33 => siteStoreUB (words 33) Forms.LoadStore.StrImmU.form.seeIndex 64 0#5 24#64
  | 34 => siteStoreUB (words 34) Forms.LoadStore.StrImmU.form.seeIndex 64 1#5 0#64
  | 36 => siteStoreUB (words 36) Forms.LoadStore.StrImmU.form.seeIndex 32 0#5 16#64
  | 37 => Step.siteBcond (words 37)
  | 38 => siteRet (words 38)
  | 40 => Step.siteCbz (words 40)
  | 41 => siteLdpSp 41 x41 48#64
  | 42 => siteLdpSp 42 x42 32#64
  | 43 => siteLdpSp 43 x43 16#64
  | 44 => fun u => siteLdpPost (words 44) x44
      (rdv 8 u (KitLdpPost.baseVal 31#5 u.regs))
      (rdv 8 u (KitLdpPost.baseVal 31#5 u.regs + 8#64)) u
  | 45 => siteRet (words 45)
  | k => siteReg (words k)

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef
