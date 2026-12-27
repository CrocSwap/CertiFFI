/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.V.EndFlags
public import IsaWitness.Release.Export.SveCycleFacts
public import IsaWitness.Release.Export.SveV1.V.Controls
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S4

open IsaWitness.Std.SveV1 (takenIdle undefinedSaved)
public section
open IsaWitness.Std.SveV1
open IsaWitness.Std.SveV1
open IsaWitness.Std
open IsaWitness.Std.SveV1
namespace CertiFFI.Card.Rules.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Std.Cycle IsaWitness.Std.UserView Exception
set_option autoImplicit false
set_option maxRecDepth 18000
attribute [local instance] stepSupplier
variable {real : Type} [SailReal real] {s f x z final : State} {w : BitVec 32} {k : DeltaKey}
  {c : Translate.Cfg} {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32}

theorem selectedEndFlags {detail : State → State → Prop}
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (hit : w &&& k.desc.mask = k.desc.value)
    (trace : ∃ drawn f x z, ReachExec s f x drawn w ∧
      (z.regs.PSTATE.N = s.regs.PSTATE.N ∧ z.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
       z.regs.PSTATE.C = s.regs.PSTATE.C ∧ z.regs.PSTATE.V = s.regs.PSTATE.V) ∧
      (((__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
        .error (.User (.Error_Undefined ())) z ∧ execHandler drawn.1 drawn.2
          (.Error_Undefined ()) z = .error (.User (.Error_ExceptionTaken ())) final) ∨
       ((__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
        .error (.User (.Error_ExceptionTaken ())) z ∧ userEnd z = .ok () final ∧ detail x z))) :
    final.regs.PSTATE.N = s.regs.PSTATE.N ∧ final.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
    final.regs.PSTATE.C = s.regs.PSTATE.C ∧ final.regs.PSTATE.V = s.regs.PSTATE.V := by
  obtain ⟨drawn, f, x, z, reach, flags, path⟩ := trace
  rcases path with ⟨bad, entry⟩ | ⟨bad, done, _⟩
  · obtain ⟨_, _, _, _, n, zero, c, v⟩ := undefinedSaved H matched reach hit bad entry
    rw [n, zero, c, v]
    exact flags
  · obtain ⟨_, _, _, _, _, _, _, n, zero, c, v, _⟩ :=
      endControls (takenIdle H matched reach hit bad) done
    rw [n, zero, c, v]
    exact flags

end CertiFFI.Card.Rules.Std.SveV1
