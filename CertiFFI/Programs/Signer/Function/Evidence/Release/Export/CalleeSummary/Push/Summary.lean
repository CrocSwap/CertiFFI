/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary.Push.SpecX
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Ret
/-!
# `Release.Export.CalleeSummary.Push.Summary`: the C1 summary of `lean_byte_array_push` (D2309)

The fast path (execution begins at the relocated function entry for base `b`
D2440: `summary b` for every base; 19 cycles, `Push.words`/`Push.Site`):
- `Region`: exactly the visited PCs;
- `Pre`: an exclusive-guard (`FastX`) heap reading (`PreAt`), EL0, the entry word's fetch
  translation in scope (`EntryFetch`), and trace entry data `Ent` with
  its side conditions (`Ok`: header `rc = 1`, room, frame/object alignment and placement;
  `RetOk`: the return word) and the trace invariant at the entry (`Inv e s 0 s`: GPRs, SP, view,
  code image, store/load translation facts);
- `Post`: `PushedX`; `Footprint`: the frame record, saved `X19`, pushed byte and size word.
-/
@[expose] public section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary.Push
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.CalleeSummary
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
set_option autoImplicit false

/-- The PCs the fast path visits at load base `b`. -/
def Region (b pc : BitVec 64) : Prop :=
  ∃ k < CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.fastLen,
    pc = KitPie.atB b CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.entry +
      BitVec.ofNat 64 (4 * CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.idx k)

/-- The entry word's fetch translation is in scope (`NextWordFacts.hcfg` at the entry; the
caller's `BL` line gives it, `LineCert.nextWordFacts_of`). -/
def EntryFetch (s : State) : Prop :=
  ∃ (c : IsaWitness.Std.Translate.Cfg) (acc : AccessDescriptor),
    IsaWitness.Std.UserView.ifetchAcc (seeReset s) = some acc ∧
    IsaWitness.Std.Translate.InScope (seeReset s) (seeReset s).regs._PC acc c ∧ c.oaBits < 56

/-- The fast-path pre at load base `b` (the trace entry data's base is `b`). -/
def Pre (b : BitVec 64) (s : State) : Prop :=
  PreAt FastX s ∧ s.regs.PSTATE.EL = 0#2 ∧ EntryFetch s ∧
    ∃ e : CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Ent, e.b = b ∧ e.Ok ∧ e.RetOk ∧
      CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Inv e s 0 s

/-- The bytes the fast path writes. -/
def Footprint (b : BitVec 64) (s : State) (x : BitVec 64) : Prop :=
  ∃ e : CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Ent, e.b = b ∧ e.Ok ∧ CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Inv e s 0 s ∧
    e.foot x

/-- **The C1 summary** at load base `b` (D2440). -/
def summary (b : BitVec 64) : Summary where
  entry := KitPie.atB b CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.entry
  words := CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.words
  Site := CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.Site
  Region := Region b
  Pre := Pre b
  fuel := fun _ => CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.fastLen
  Post := PushedX
  Footprint := Footprint b

end CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary.Push
