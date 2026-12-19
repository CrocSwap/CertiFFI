/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Grades.Interface.Relation

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1
open IsaWitness.Std
namespace CertiFFI.Grades.Witnesses
set_option autoImplicit false

/-- Public physical memory predicate: all addresses except secret `0x2000`. -/
def pubAllExcept2000 : Nat → Prop := fun pa => pa ≠ 0x2000

/-- Concrete well-formed policy: all PAs except `0x2000` are public. -/
def ct0TestPolicy : SecPolicy :=
  SecPolicy.ofLocs [] pubAllExcept2000

/-- Return/halt predicate: PC has reached `pc0 + 4`. -/
def haltAt4 (pc0 : BitVec 64) (s : State) : Prop :=
  s.regs._PC = pc0 + 4#64

/-- Concrete clean step: advances PC by 4 and emits a `memWrite` at fixed PA
    `0x1000` carrying the secret byte from `pa = 0x2000`. -/
def stepClean (s t : State) : Prop :=
  let ev : Event :=
    .memWrite 0x1000 1 (some 0x1000) (.AK_explicit ⟨.AV_plain, .AS_normal⟩) (s.mem.get? 0x2000) none
  t = { s with
        regs := { s.regs with _PC := s.regs._PC + 4#64 }
      , events := s.events.push ev }

/-- Leaky step: branches to `PC + 4` if secret byte at `0x2000` is `some 0#8`,
    else `PC + 8`. -/
def stepLeaky (s t : State) : Prop :=
  let delta : BitVec 64 := if s.mem.get? 0x2000 = some 0#8 then 4#64 else 8#64
  t = { s with regs := { s.regs with _PC := s.regs._PC + delta } }

/-- Halt predicate accepting either branch target (`pc0 + 4` or `pc0 + 8`). -/
def haltBranchTarget (pc0 : BitVec 64) (s : State) : Prop :=
  s.regs._PC = pc0 + 4#64 ∨ s.regs._PC = pc0 + 8#64

/-- Secret-dependent stuck machine (PlantGr P1): steps only when secret is `0#8`. -/
def stepStuck (s t : State) : Prop :=
  s.mem.get? 0x2000 = some 0#8 ∧ t = s

/-- Simple 1-step PC+4 advance for length-leak witness. -/
def stepAdv4 (s t : State) : Prop :=
  t = { s with regs := { s.regs with _PC := s.regs._PC + 4#64 } }

/-- Secret-dependent halt: secret=0 halts immediately, secret=1 halts at `pc0+4`. -/
def haltLenLeak (pc0 : BitVec 64) (s : State) : Prop :=
  (s.mem.get? 0x2000 = some 0#8 ∧ s.regs._PC = pc0) ∨ s.regs._PC = pc0 + 4#64

end CertiFFI.Grades.Witnesses
