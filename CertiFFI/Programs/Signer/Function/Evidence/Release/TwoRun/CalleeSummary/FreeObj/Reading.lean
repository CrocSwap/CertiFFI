/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.DecRef.Guards
public import CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.HeapAt
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.FreeObj.Trace
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Translate
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary.DecRef
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.FreeObj
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Std.Cycle
set_option autoImplicit false


/-- Entry data read from the EL0 byte view using the v2 slot. Unreadable bytes default to zero
only to make the function total. The entry conditions require all seven reads to succeed. -/
def chosen (b : BitVec 64) (s : State) : Ent :=
  let M := machOf s (fun x => (el0ReadByte? s x).getD 0#8)
  let ms := b + mapSlot
  let p := selectedPage M ms
  ⟨b, s.regs.gpr, s.regs.SP_EL0, readLE M.mem (object M + 4#64) 4, mapPointer M ms,
    segmentPointer M ms, p, readLE M.mem p 8, CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary.Alloc.tpidr s,
    readLE M.mem (p + 24#64) 8, readLE M.mem (p + 16#64) 4, el0ReadByte? s⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.FreeObj
