/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Export.SveV1.Suffix
public import IsaWitness.Release.Export.SveCycleFacts

open IsaWitness.Std.SveV1 (selectedAtReach)
public section
open IsaWitness.Release.Export.Assumptions
open IsaWitness.Std.SveV1
open IsaWitness.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10
set_option autoImplicit false

variable {real : Type} [SailReal real] {w : BitVec 32}

/-- The suffix needs only the decoder's preservation property, even outside EL0. -/
theorem suffixBtt {x : State} (drawn : __InstrEnc × BitVec 32)
    (kept : KeepsBtt (__DecodeExecute (real := real) .__A64 w) x) :
    KeepsBtt (do
      sailTryCatch (do
          __DecodeExecute (real := real) .__A64 w
          retireEvent)
        (execHandler drawn.1 drawn.2)
      userEnd) x :=
  Btt.suffixKeeps drawn kept

theorem suffixBttAtReach {s f x : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {k : DeltaKey}
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s f x drawn w) (hit : w &&& k.desc.mask = k.desc.value) :
    KeepsBtt (do
      sailTryCatch (do
          __DecodeExecute (real := real) .__A64 w
          retireEvent)
        (execHandler drawn.1 drawn.2)
      userEnd) x :=
  suffixBtt drawn (selectedAtReach (real := real) H matched reach hit).1.keeps

end CertiFFI.Card.Rules.Std.SveV1
