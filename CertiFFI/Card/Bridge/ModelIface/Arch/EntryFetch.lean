/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.AsyncScope
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.FetchAccRegs
public import IsaWitness.ModelIface.Arch.Export.UserAsync
public import IsaWitness.ModelIface.Arch.Export.UserFetchRegs

public section
namespace CertiFFI.Card.Bridge.ModelIface.Arch.EntryFetch
export _root_.IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.FetchAccRegs (fetchAcc_of_scope ifetch_access_of_regs)
export _root_.IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.AsyncScope (scope_of_walk)
end CertiFFI.Card.Bridge.ModelIface.Arch.EntryFetch
