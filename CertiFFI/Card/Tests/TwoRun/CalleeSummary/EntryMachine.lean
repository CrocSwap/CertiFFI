/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Tests.State.W11.Ram

@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.EntryW11
open IsaWitness.Std CertiFFI.Card.Tests.State
set_option autoImplicit false

/-- Original satisfiability control. Clear TCR_EL2 bit 37 here only.
The measured setting used by the tagged variant exposes a tagged twin and
violates the original exact-address WriteNoAliasX at the B1 store. -/
def untagged := W11.st.regs.bank_BitVec_64 .TCR_EL2 &&& ~~~(1#64 <<< 37)

def tcr (tg : Bool) :=
  if tg then W11.st.regs.bank_BitVec_64 .TCR_EL2 else untagged

def initialAt (tg : Bool) (pc sp tls : BitVec 64) (g : Vector (BitVec 64) 31)
    (m : Std.ExtHashMap Nat (BitVec 8)) : State :=
  let r := { W11.st.regs with
    _PC := pc
    SP_EL0 := sp
    gpr := g
    bank_BitVec_64 := (W11.st.regs.bank_BitVec_64.set .TCR_EL2 (tcr tg)).set .TPIDR_EL0 tls }
  { W11.st with regs := r, mem := m }

abbrev initial := initialAt false

end CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.EntryW11
