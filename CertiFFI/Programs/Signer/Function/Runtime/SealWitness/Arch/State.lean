/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.Canonical
public import CertiFFI.Card.Tests.State.W11.RamDefs
public import OSWitness.Chip.El0Profile

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
open Sail ArmFull IsaWitness.Std OSWitness.Machine
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Card.Tests.State ProgramWitness
set_option autoImplicit false

abbrev Memory := Std.ExtHashMap Nat (BitVec 8)
def root : Nat := 0x500000000
def entry : VA := pointer Facts.postSealRootOff

def initialX (i : Fin 31) : VA :=
  match i.val with
  | 19 => args 1
  | 20 => args 2
  | 21 => args 3
  | 22 => args 4
  | 23 => args 5
  | 24 => args 0
  | 29 => 0x7000f090
  | 30 => entry
  | _ => 0

/-- `Words.lessThanBit` entry: two 40-byte `Words` arguments in X0 and X1. -/
def comparatorEntry : VA := pointer Facts.lessThanBitOff

/-- `ct_ecdsa_sign_envelope` entry. -/
def ctKernelEntry : VA := pointer Facts.ct.envelope

def comparatorX (i : Fin 31) : VA :=
  match i.val with
  | 0 => comparatorArg0
  | 1 => comparatorArg1
  | _ => initialX i

def pcOf : ProgramWitness.Boot → VA
  | .seal => entry
  | .comparator => comparatorEntry
  | .ctKernel => ctKernelEntry

def xOf : ProgramWitness.Boot → Fin 31 → VA
  | .seal => initialX
  | .comparator => comparatorX
  | .ctKernel => initialX

/-- A synthetic EL0 return. HTTBR supplies the aliased base bits of TTBR0_EL2. -/
def initial (bt : ProgramWitness.Boot) (m : Memory) : State :=
  let r := W11.st.regs
  let b := (r.bank_BitVec_64.set .CTR_EL0 OSWitness.Generated.el0.ctr).set
    .CNTFRQ_EL0 OSWitness.Generated.el0.cntfrq
  let b := b.set .SCTLR_EL2 (r.bank_BitVec_64 .SCTLR_EL2 ||| 0xc8002000#64)
  { W11.st with
    mem := m
    regs := { r with
      _PC := pcOf bt
      SP_EL0 := frame.addr
      gpr := Vector.ofFn (xOf bt)
      bank_BitVec_64 := (b.set .TPIDR_EL0 0x50000800).set .HTTBR (BitVec.ofNat 64 root)
      bank_BitVec_128 := (r.bank_BitVec_128.set ._TTBR0_EL2 (BitVec.ofNat 128 root)).set
        .TTBR1_EL2 (BitVec.ofNat 128 (root + (1028 * 0x1000)))
      PSTATE := { r.PSTATE with SSBS := 1#1 } } }

theorem replay (m : Memory) : T3.Replay (initial .seal m) := by
  have h : T3.Replay (initial .seal ∅) := by unfold T3.Replay; decide +kernel
  exact h

theorem registers (m : Memory) : Registers (initial .seal m) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro i
  match i with
  | 0 | 1 | 2 | 3 | 4 => rfl

end CertiFFI.Programs.Signer.Runtime.Seal.ArchWitness
end
