/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Mem
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Step.Branch
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdstUB
public import CertiFFI.Card.Rules.Release.Export.LineCert.LdpStp
public import CertiFFI.Card.Rules.Release.Export.SvebSiteFrame
/-!
# `Release.TwoRun.CalleeSummary.Push.Site`: the push fast path's words and sites (D2309 C1)

`words k`: the word at trace step `k` (`word (idx k)`). `Site k u` is the per-step site fact the
step lemma consumes:
- the STP pre-index, single store, LDP, single load, LDP post-index, `B.cond` and `RET` site
  facts at the memory and branch steps;
- `siteReg` at the register steps.

A load's value is a function of the site state (`Summary.Site` is fixed per callee). `rdv n u va`
is the `n`-byte little-endian value at `va` in `u`'s EL0 view, when the view has one, and `rdv_eq`
pins it from the bytes.
-/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl CertiFFI.Card.Rules.Release.Export.LineCert
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release.Export
set_option autoImplicit false

/-- The `n`-byte little-endian value at `va` in `u`'s EL0 view (`0` if the view has none). -/
def rdv (n : Nat) (u : State) (va : BitVec 64) : BitVec (n * 8) :=
  if h : ∃ v : BitVec (n * 8), ∀ j < n,
      el0ReadByte? u (va + BitVec.ofNat 64 j) = some (v.extractLsb' (8 * j) 8) then
    Classical.choose h
  else 0

/-- **`rdv` from the bytes.** -/
theorem rdv_eq {n : Nat} {u : State} {va : BitVec 64} {v : BitVec (n * 8)}
    (h : ∀ j < n, el0ReadByte? u (va + BitVec.ofNat 64 j) = some (v.extractLsb' (8 * j) 8)) :
    rdv n u va = v := by
  have hex : ∃ v : BitVec (n * 8), ∀ j < n,
      el0ReadByte? u (va + BitVec.ofNat 64 j) = some (v.extractLsb' (8 * j) 8) := ⟨v, h⟩
  unfold rdv
  rw [dif_pos hex]
  apply SvebM1b.eq_of_bytes
  intro i hi
  exact Option.some.inj ((Classical.choose_spec hex i hi).symm.trans (h i hi))

/-- The word at trace step `k`. -/
def words (k : Nat) : BitVec 32 := word (idx k)

/-- A single load's value at the site: `n` bytes at `X[Rn] + off`, zero-extended. -/
def ldVal (n : Nat) (Rn : BitVec 5) (off : BitVec 64) (u : State) : BitVec 64 :=
  (rdv n u (KitLdpPost.baseVal Rn u.regs + off)).setWidth 64

/-- The single-load site facts: the load site and its value binding. -/
def siteLd (k : Nat) (see : Int) (dsz : Nat) (Rn : BitVec 5) (off : BitVec 64) (u : State) :
    Prop :=
  siteLoadUB (words k) see dsz Rn off u ∧
    loadBindsB (words k) see dsz dsz false Rn off (ldVal (dsz / 8) Rn off u) u

/-- **The push fast path's sites**, per trace step. -/
def Site : Nat → State → Prop
  | 0 => siteStpPre (words 0) xStp
  | 1 => siteStoreUB (words 1) Forms.LoadStore.StrImmU.form.seeIndex 64 31#5 16#64
  | 3 => fun u => siteLdpB (words 3) xLdp
      (rdv 8 u (KitLdpPost.baseVal 0#5 u.regs + 8#64))
      (rdv 8 u (KitLdpPost.baseVal 0#5 u.regs + 16#64)) u
  | 7 => Step.siteBcond (words 7)
  | 8 => siteLd 8 Forms.LoadStore.LdrImmU.form.seeIndex 32 0#5 0#64
  | 10 => Step.siteBcond (words 10)
  | 11 => siteLd 11 Forms.LoadStore.LdrImmU.form.seeIndex 64 0#5 8#64
  | 14 => siteStoreUB (words 14) Forms.LoadStore.StrbImmU.form.seeIndex 8 9#5 24#64
  | 15 => siteStoreUB (words 15) Forms.LoadStore.StrImmU.form.seeIndex 64 0#5 8#64
  | 16 => siteLd 16 Forms.LoadStore.LdrImmU.form.seeIndex 64 31#5 16#64
  | 17 => fun u => siteLdpPost (words 17) xLdpPost
      (rdv 8 u (KitLdpPost.baseVal 31#5 u.regs))
      (rdv 8 u (KitLdpPost.baseVal 31#5 u.regs + 8#64)) u
  | 18 => siteRet (words 18)
  | k => siteReg (words k)

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
