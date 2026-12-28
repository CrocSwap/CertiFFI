/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.LdpReadFactsAgree
/-!
# `Release.Export.LdpFactsAgree`: an `LDP` word's read facts across a register step and a fetch

`ldpReadFacts_of_agree`: `LdpReadFacts pubMem x` moves from `s` to `t` when `t` has `s`'s memory,
keeps `s`'s EL0 view (`ViewKeep`), its registers agree with `s`'s on `rebuildLocs`, the pair's
address is unchanged, and `t` is ready at non-secure EL0 (`StepReady`, `NonSecureCycle`, not `T16`,
`EDSCR.HDE = 0`). `ldpReadFacts_fetch`: the same across an instruction fetch, whose walk may write
an access-flag update into memory (`t.mem = applyUpdate c.ee s.mem upd`) and keeps the
translation configuration (`cfgAt t = cfgAt s`). Both are `Release.TwoRun.LdpReadFactsAgree`'s
lemmas, for the CT0 card's frames (`Export.CT0T6`'s `hfrR`/`hfrF`).
-/

open IsaWitness.Release.TwoRun.LdpReadOk (ldpVA)
@[expose] public section
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.TwoRun
open IsaWitness.Release.TwoRun IsaWitness.Std.Mem.Store IsaWitness.ModelIface.Step.TwoRun
open IsaWitness.Release.TwoRun.LdpScope CertiFFI.Card.Rules.Release.TwoRun.LdpReadFacts
open IsaWitness.Release.TwoRun.LdpReadOk
open IsaWitness.Std.UserView (NonSecureCycle)
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LdpFactsAgree
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Release IsaWitness.Release.Export
set_option autoImplicit false

/-- `LdpReadFacts` across a register change keeping `rebuildLocs`, memory, the EL0 view and the
pair's address. -/
theorem ldpReadFacts_of_agree {pubMem : Nat → Prop}
    {x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields} {s t : State}
    (hag : Agree IsaWitness.Release.Export.S3RebuildCfg.rebuildLocs s.regs t.regs)
    (hm : t.mem = s.mem) (hv : ViewKeep.ViewKeep s t) (hva : ldpVA x t.regs = ldpVA x s.regs)
    (hst : UserView.StepReady t) (hns : NonSecureCycle t.regs)
    (hT16 : t.regs.«__ThisInstrEnc» ≠ .__T16)
    (hde : _get_EDSCR_Type_HDE (Register._EDSCR.get t.regs) = 0#1)
    (h : IsaWitness.Release.TwoRun.LdpReadFacts.LdpReadFacts pubMem x s) : IsaWitness.Release.TwoRun.LdpReadFacts.LdpReadFacts pubMem x t :=
  CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.LdpReadFactsAgree.ldpReadFacts_of_agree hag hm hv hva hst hns hT16
    hde h

/-- `LdpReadFacts` across the cycle's instruction fetch: its access-flag update, then its register
writes. -/
theorem ldpReadFacts_fetch {pubMem : Nat → Prop}
    {x : IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.Fields} {s t : State} {c : Cfg} {pa : Nat}
    {upd : Option LeafUpdate}
    (hc : cfgAt s s.regs._PC = some c)
    (hok : okResult (translate c (memOf s) IsaWitness.Std.UserView.fetchAccess s.regs._PC) =
      some (pa, upd))
    (htm : t.mem = applyUpdate c.ee s.mem upd)
    (hag : Agree IsaWitness.Release.Export.S3RebuildCfg.rebuildLocs s.regs t.regs)
    (hct : ∀ y, cfgAt t y = cfgAt s y) (hva : ldpVA x t.regs = ldpVA x s.regs)
    (hst : UserView.StepReady t) (hns : NonSecureCycle t.regs)
    (hT16 : t.regs.«__ThisInstrEnc» ≠ .__T16)
    (hde : _get_EDSCR_Type_HDE (Register._EDSCR.get t.regs) = 0#1)
    (h : IsaWitness.Release.TwoRun.LdpReadFacts.LdpReadFacts pubMem x s) : IsaWitness.Release.TwoRun.LdpReadFacts.LdpReadFacts pubMem x t :=
  CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.LdpReadFactsAgree.ldpReadFacts_fetch hc hok htm hag hct hva hst hns
    hT16 hde h

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.LdpFactsAgree
