/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Dispatch
import CertiFFI.Card.Rules.Release.Export.SvebReachFrame
import CertiFFI.Card.Rules.Release.Export.InstructionFetchView

public section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open OSWitness.Machine IsaWitness.Std.SveV1 IsaWitness.Std.UserView
open CertiFFI.Card.Rules.Release.Export
set_option autoImplicit false

theorem RowEvidence.fetch {P : VA → Prop} {p : RunStep} {w : BitVec 32}
    (row : RowEvidence P p w) :
    ∃ c acc, FetchHyp (resetSeeV42 p.pre) c acc ∧
      fetchWord? (resetSeeV42 p.pre) p.pre.regs._PC = some w := by
  obtain ⟨_,_,⟨c,acc,_,start⟩,_⟩ := row.startAndEnd
  refine ⟨c,acc,SvebM1b.reachFetchHyp start.H,?_⟩
  obtain ⟨_,_,_,_,eq,code⟩ := row.ref.code
  rw [← eq]
  exact CodeFetchView.fetchWord_of_code code

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
