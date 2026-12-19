/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryMem
public import OSWitness.Deploy.ReadDescDisj
public import OSWitness.Deploy.NormalLeafRead
public import OSWitness.Deploy.Mapping

/-!
# CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryMemOsw (D2592 M3/M4/M5 OSW v0.4 adapters)

Concrete adapters from the OSW v0.4 deployment contracts (`ReadDescDisj.AtState`,
`NormalLeaf.ReadAt`, `Mapping.AtState`) to `CardEntryS` (`rdd`, `leafA`, `leafB`) and
`ResidentX`:
- `rdd_of_osw_readDescDisj`: `ReadDescDisj.AtState (seeReset s) readable walk` + completeness
  at `seeReset s` → `ReadDescDisjoint (seeReset s)`.
- `leafObj_of_osw_normalLeaf`: `NormalLeaf.ReadAt (seeReset s)` on `[p + 8, p + 40)` →
  `CardEntryS.leafA` / `leafB`.
- `residentX_of_osw_mapping`: `Mapping.AtState (InFc base pa pb) view s` + per-byte
  `Accessible` + expected `read` (on `InFc`) and `exec` (on code `[base, base + 140)`) →
  `ResidentX base pa pb s`.

No new trust premises are introduced; actual run-history inputs remain OPEN.
-/

public section
namespace CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
set_option autoImplicit false

/-- **M4 (`B33.rdd` from OSW v0.4 `ReadDescDisj`)**: derives `ReadDescDisjoint (seeReset s)`
from `OSWitness.Deploy.ReadDescDisj.AtState` and domain completeness at `seeReset s`. -/
theorem rdd_of_osw_readDescDisj {s : State} {readable walk : BitVec 64 → Prop}
    (hat : OSWitness.Deploy.ReadDescDisj.AtState (seeReset s) readable walk)
    (hcompR : ∀ x pa, el0ReadPA? (seeReset s) x = some pa → readable x)
    (hcompW : ∀ y c, cfgAt (seeReset s) y = some c → walk y) :
    IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint (seeReset s) := by
  refine rdd_of_pointwise fun x pa hpa y c hc a ha i hi => ?_
  obtain ⟨c', hc', hdisj⟩ := hat y (hcompW y c hc)
  have hceq : c' = c := Option.some.inj (hc'.symm.trans hc)
  subst hceq
  exact hdisj x (hcompR x pa hpa) pa hpa ⟨false, true, false, true⟩ a ha i hi

/-- **M3 (`B33.leafA` / `B33.leafB` from OSW v0.4 `NormalLeaf.ReadAt`)**: derives the 32-byte
object `NormalLeaf` obligation at `seeReset s` from `OSWitness.Deploy.NormalLeaf.ReadAt`. -/
theorem leafObj_of_osw_normalLeaf {p : BitVec 64} {s : State}
    (h : ∀ i < 32, (el0ReadByte? (seeReset s) (p + 8 + BitVec.ofNat 64 i)).isSome →
      OSWitness.Deploy.NormalLeaf.ReadAt (seeReset s) (p + 8 + BitVec.ofNat 64 i)) :
    ∀ i < 32, (el0ReadByte? (seeReset s) (p + 8 + BitVec.ofNat 64 i)).isSome →
      IsaWitness.Release.Export.ReadReadyView.NormalLeaf (seeReset s) (p + 8 + BitVec.ofNat 64 i) := by
  intro i hi hr c hc level addr d t hleaf
  obtain ⟨-, c', level', addr', d', t', hc', hleaf', hdev⟩ := h i hi hr
  have hceq : c' = c := Option.some.inj (hc'.symm.trans hc)
  subst hceq
  have hle : (level', addr', d', t') = (level, addr, d, t) :=
    Option.some.inj (hleaf'.symm.trans hleaf)
  rcases Prod.mk.inj hle with ⟨_, hle2⟩
  rcases Prod.mk.inj hle2 with ⟨_, hle3⟩
  rcases Prod.mk.inj hle3 with ⟨hd, _⟩
  subst hd
  exact hdev

/-- **M5 (`B33.ResidentX` from OSW v0.4 `Mapping.AtState`)**: derives `ResidentX base pa pb s`
from `OSWitness.Deploy.Mapping.AtState` over `InFc base pa pb`, given per-byte accessibility and
expected read/exec permissions. Explicitly retains the `Accessible` and permission hypotheses
because `Mapping.AtState` alone is vacuous on unmapped bytes. -/
theorem residentX_of_osw_mapping {base pa pb : BitVec 64}
    {view : OSWitness.Machine.VA → Option OSWitness.Deploy.Mapping.Expected} {s : State}
    (hmap : OSWitness.Deploy.Mapping.AtState (InFc base pa pb) view s)
    (hacc : ∀ va, InFc base pa pb va → (OSWitness.Deploy.Mapping.observe s va).Accessible)
    (hreadPerm : ∀ va e, InFc base pa pb va → view va = some e → e.perms.read = true)
    (hexecPerm : ∀ j < 140, ∀ e, view (base + BitVec.ofNat 64 j) = some e →
      e.perms.exec = true) :
    ResidentX base pa pb s := by
  constructor
  · intro va hva
    obtain ⟨e, hve, hperms, hrb, _⟩ := hmap va hva (hacc va hva)
    have hr := hreadPerm va e hva hve
    have hpaSome : (el0ReadPA? s va).isSome = true := by
      have hp := congrArg OSWitness.Machine.Perms.read hperms
      exact hp.symm.trans hr
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hpaSome
    have hbyte : el0ReadByte? s va = some e.byte := (hrb p hp).2
    rw [hbyte]; rfl
  · intro j hj
    have hva : InFc base pa pb (base + BitVec.ofNat 64 j) := .inl ⟨j, hj, rfl⟩
    obtain ⟨e, hve, hperms, _, _⟩ := hmap _ hva (hacc _ hva)
    have hx := hexecPerm j hj e hve
    have hp := congrArg OSWitness.Machine.Perms.exec hperms
    exact hp.symm.trans hx

end CertiFFI.Programs.Signer.Function.Card.LessThanBit
