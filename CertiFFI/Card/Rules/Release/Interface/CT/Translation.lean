/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Interface.CT.Placement

@[expose] public noncomputable section
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Translate
namespace CertiFFI.Card.Rules.Release.CT
set_option autoImplicit false

/-- A concrete call with a traced specification alternative and its exact hardware
memory update. Returning an address descriptor still permits an architectural fault. -/
structure Translation (l : Layout) (s t : State) (va : BitVec 64) (acc : AccessDescriptor)
    (aligned : Bool) (n : Int) (c : Cfg) (ad : AddressDescriptor) (es : List Event) : Prop where
  call : AArch64_TranslateAddress va acc aligned n s = .ok ad t
  append : t.events.toList = s.events.toList ++ es
  ram : PublicWalk l s es
  effect :
    let r := translate c (memOf s) (accessOf acc aligned) va
    ∃ alt ∈ r.alts, Agrees s va acc c alt.outcome ad ∧
      t.mem = applyUpdate c.ee s.mem alt.update ∧ memAccesses es = accessesOf r alt.update

end CertiFFI.Card.Rules.Release.CT
