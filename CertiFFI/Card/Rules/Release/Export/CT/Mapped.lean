/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.CT.Translation
public import CertiFFI.Card.Rules.Release.Export.CT.Scope
import CertiFFI.Card.Execution.Cycle.Export.MemFetch

public noncomputable section
open CertiFFI.Card.Rules.Release.CT.Installed
open CertiFFI.Card.Rules.Release.CT.Layout
open CertiFFI.Card.Rules.Release.CT.Related
open CertiFFI.Card.Rules.Release.CT.Translation
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.CT IsaWitness.Std.Leak
namespace CertiFFI.Card.Rules.Release.CT
set_option autoImplicit false

variable {l : Layout} {s t : State} {c d : Cfg} {va : BitVec 64} {acc : AccessDescriptor}
variable {ad : AddressDescriptor} {n : Int} {es : List Event} {pa : Nat}

theorem Translation.mapped (h : Translation l s t va acc true n c ad es)
    (map : (okResult (translate c (memOf s) (accessOf acc true) va)).map Prod.fst = some pa) :
    ad.vaddress = va ∧ ad.fault.statuscode = Fault.Fault_None ∧
    ad.paddress.address.toNat = pa ∧ ad.paddress.paspace = PASpace.PAS_NonSecure := by
  obtain ⟨⟨p, u⟩, ok, rfl⟩ := Option.map_eq_some_iff.mp map
  obtain ⟨a, ng, gp, alts⟩ := IsaWitness.Cycle.Proof.User.Translation.okResult_some ok
  obtain ⟨alt, mem, agree, _⟩ := h.effect
  rw [alts, List.mem_singleton] at mem
  subst alt
  exact ⟨agree.1, agree.2.1, agree.2.2.1, agree.2.2.2.1⟩

private theorem project (x : Option (Nat × Option LeafUpdate)) :
    x.map Prod.fst = (do let (p, _) ← x; pure p) := by
  cases x with
  | none => rfl
  | some pair => cases pair; rfl

theorem Translation.load (h : Translation l s t va acc true n c ad es)
    (scope : InScope s va acc c) (kind : accessOf acc true = IsaWitness.Std.Release.readAccess)
    (map : Translate.el0ReadPA? s va = some pa) :
    ad.vaddress = va ∧ ad.fault.statuscode = Fault.Fault_None ∧
    ad.paddress.address.toNat = pa ∧ ad.paddress.paspace = PASpace.PAS_NonSecure := by
  apply h.mapped
  rw [kind, project]
  unfold Translate.el0ReadPA? at map
  rw [scope.cfg] at map
  exact map

theorem Translation.fetch (h : Translation l s t va acc true n c ad es)
    (scope : InScope s va acc c) (kind : accessOf acc true = UserView.fetchAccess)
    (map : Translate.el0FetchPA? s va = some pa) :
    ad.vaddress = va ∧ ad.fault.statuscode = Fault.Fault_None ∧
    ad.paddress.address.toNat = pa ∧ ad.paddress.paspace = PASpace.PAS_NonSecure := by
  apply h.mapped
  rw [kind, project]
  unfold Translate.el0FetchPA? at map
  rw [scope.cfg] at map
  exact map

theorem Related.walkPair (h : Related l s t) : WalkPair s t := by
  refine ⟨h.low.regs, ?_, ?_⟩ <;> rw [← h.control]

/-- First aligned eight-byte load translation, with a common nonfaulting descriptor.
No supplied runs, post-states, trace equality or after-the-fact descriptor read list. -/
theorem pairedInput (installed : Installed l s) (pair : Related l s t)
    (left : InScope s (input l) acc c) (right : InScope t (input l) acc d)
    (kind : accessOf acc true = IsaWitness.Std.Release.readAccess)
    (cs : V3Scope.TScope s) (ct : V3Scope.TScope t)
    (ps : Placed l s (input l) c) (pt : Placed l t (input l) d) :
    ∃ a u v, Translation l s u (input l) acc true 8 c a (eventDelta s u) ∧
      Translation l t v (input l) acc true 8 d a (eventDelta t v) ∧
      a.vaddress = (input l) ∧ a.fault.statuscode = Fault.Fault_None ∧
      a.paddress.address.toNat = l.inputPA ∧ a.paddress.paspace = PASpace.PAS_NonSecure ∧
      (eventDelta s u).map slot = (eventDelta t v).map slot ∧ WalkPairAfter s t u v := by
  have mapped : Translate.el0ReadPA? s (input l) = some l.inputPA := by
    simpa using installed.data 0
  obtain ⟨a, u, v, first, second, slots, final⟩ :=
    pairedTranslation left right cs ct ps pt pair.walkPair (fun _ => pair.agree) true 8
  obtain ⟨addr, ok, phys, space⟩ := first.load left kind mapped
  exact ⟨a, u, v, first, second, addr, ok, phys, space, slots, final⟩

/-- The fetch translation at any linked offset, including the terminal return. -/
theorem pairedFetch (installed : Installed l s) (pair : Related l s t)
    {i : Nat} (index : i ≤ l.loads)
    (left : InScope s (pc l i) acc c) (right : InScope t (pc l i) acc d)
    (kind : accessOf acc true = UserView.fetchAccess)
    (cs : V3Scope.TScope s) (ct : V3Scope.TScope t)
    (ps : Placed l s (pc l i) c) (pt : Placed l t (pc l i) d) :
    ∃ a u v, Translation l s u (pc l i) acc true 4 c a (eventDelta s u) ∧
      Translation l t v (pc l i) acc true 4 d a (eventDelta t v) ∧
      a.vaddress = pc l i ∧ a.fault.statuscode = Fault.Fault_None ∧
      a.paddress.address.toNat = l.codePA + 4 * i ∧ a.paddress.paspace = PASpace.PAS_NonSecure ∧
      (eventDelta s u).map slot = (eventDelta t v).map slot ∧ WalkPairAfter s t u v := by
  have mapped : Translate.el0FetchPA? s (pc l i) = some (l.codePA + 4 * i) := by
    simpa using installed.code i index 0
  obtain ⟨a, u, v, first, second, slots, final⟩ :=
    pairedTranslation left right cs ct ps pt pair.walkPair (fun _ => pair.agree) true 4
  obtain ⟨addr, ok, phys, space⟩ := first.fetch left kind mapped
  exact ⟨a, u, v, first, second, addr, ok, phys, space, slots, final⟩

end CertiFFI.Card.Rules.Release.CT
