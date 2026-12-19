/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.LineCert.FetchReadyOfReady
public import CertiFFI.Card.Rules.Release.Export.LineCert.FetchReadyPair
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.LineCertS3
public import CertiFFI.Card.Rules.Release.Export.D2049.RatCarrier
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Ready
public import CertiFFI.Card.Rules.Release.Export.TwoRunRegAgree

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.FetchReadyW
set_option autoImplicit false
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Release CertiFFI.Card.Rules.Release.Export.S3Rebuild
open CertiFFI.Card.Rules.Release.Export.SveV1Closed
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.LineCertS3
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness (stK)
open IsaWitness.Std.TwoRun (Lab SLab SLow Low)
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export

/-- CT0's public memory: everything off the two secret limbs (`LtbCt0Scope.secK`). -/
abbrev pubK : Nat → Prop := fun p => ¬ CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.secK p

/-- The line's site at index `k`: the PC at word `k` of the one-word line at `0x80` (lint: no
literal `True` instantiation). -/
abbrev siteK : Nat → State → Prop := fun k u => u.regs._PC = 0x80#64 + BitVec.ofNat 64 (4 * k)

/-- The line's register predicate: the entry GPR file (`x1` = the card's object base). -/
abbrev regsP : Nat → Vector (BitVec 64) 31 → Prop :=
  fun _ g => g = CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LtbCt0Witness.regsK.gpr

/-- The line's exit predicate: the PC at the exit `ret = 0`. -/
abbrev finK : State → Prop := fun s => s.regs._PC = 0#64

/-- `fetchReady_pair`'s hypotheses, as the D2189 generator nests them. -/
abbrev FetchPairHyps {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
    [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
    [IsaWitness.ModelIface.ModelFacts.ForArch] (real : Type) [SailReal real] : Prop :=
  ∃ (inv : InventoryWitnesses) (words : Nat → BitVec 32) (Site : Nat → State → Prop)
    (Regs : Nat → Vector (BitVec 64) 31 → Prop) (n : Nat) (base ret : BitVec 64)
    (Fin : State → Prop) (lab : Nat → Lab) (k : Nat), k < n ∧
  ∃ (s s' : State),
    SLow (LineCert.lineLab I hI (real := real) inv words Site Regs n base ret Fin lab k) s s' ∧
    LineCert.FetchSide (lab k).pubMem (seeReset s) ∧
    LineCert.FetchSide (lab k).pubMem (seeReset s')

/-- The pair's labelling: the PC and `x1` (the card's object base) public, CT0's public memory
`pubK`, no register invariant. -/
abbrev labK : Lab :=
  { pub := [Loc.field ._PC, Loc.gpr ⟨1, by decide⟩], pubMem := pubK }

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.D2049.FetchReadyW
