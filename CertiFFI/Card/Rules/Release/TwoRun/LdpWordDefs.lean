/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.SecKeepDefs
public import IsaWitness.Release.Export.InstructionData.TwoRun.LoadInputs
public import IsaWitness.Base.Interface.TwoRun
public import IsaWitness.Forms.Export.InstructionData.PairAccess

@[expose] public section
namespace CertiFFI.Card.Rules.Release.TwoRun.LdpWord
open IsaWitness.Forms IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Release.TwoRun
set_option autoImplicit false

/-- The word-independent closure record of an `LDP` word's invariant `I`. All fields are about
one state (or `I` kept by one update); the walk registers' two-run agreement follows from
`debugOff`, `walkBase` and the public set (`walk_of_inv`). -/
structure LdpStepInv (pubMem : Nat → Prop) (r₀ : Regs) (I : State → Prop) : Prop where
  loadReady : ∀ s, I s → LoadReady pubMem s
  accRegs : ∀ s, I s → AccRegsOk s.regs
  noSPE : ∀ s, I s → Register.SPESampleInFlight.get s.regs = false
  debugOff : ∀ s, I s → Debug.Off s
  walkBase : ∀ s, I s → CertiFFI.Card.Rules.Release.TwoRun.WalkNonPubEq r₀ s.regs
  sameRegs : ∀ s t : State, t.regs = s.regs → t.mem = s.mem → I s → I t
  leafUpdate : ∀ (s : State) (va : BitVec 64) (c : Translate.Cfg) (acc : Translate.Access)
    (alt : Translate.Alt), I s → Translate.cfgAt s va = some c →
    acc.write = false → alt ∈ (Translate.translate c (Translate.memOf s) acc va).alts →
    I { s with mem := Translate.applyUpdate c.ee s.mem alt.update }
  occ : SInvOccIndep I
  see : ∀ s, I s →
    I { s with regs := Register.SEE.set Impl.Forms.LoadStore.LdpOffset.form.seeIndex s.regs }

end CertiFFI.Card.Rules.Release.TwoRun.LdpWord
