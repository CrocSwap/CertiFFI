/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.Backing

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open OSWitness.Standard.SealHardware OSWitness.Standard.V1ProcessFrame OSWitness.Deploy
open CertiFFI.Programs.Signer.Function.Card.LessThanBit CertiFFI.Card.Runtime
open IsaWitness.Std (State)
open IsaWitness.Chip IsaWitness.Chip.GB10
open CertiFFI.Card.OS.Standard.Call
set_option autoImplicit false

def chunk (n : Nat) (f : Nat → BitVec 8) : List (BitVec 8) := (List.range n).map f

theorem chunk_length (n : Nat) (f : Nat → BitVec 8) : (chunk n f).length = n := by
  simp [chunk]

theorem chunk_get {n i : Nat} (f : Nat → BitVec 8) (h : i < n) :
    (chunk n f)[i]? = some (f i) := by
  rw [chunk, List.getElem?_map, List.getElem?_range h]
  rfl

def frame : Block := ⟨0x7000f000, chunk 432 frameByte, []⟩
def tlsBlock : Block := ⟨0x50000000, chunk 0x840 tlsByte, []⟩
def ctx : Block := ⟨0x20010000, chunk 240 contextByte, []⟩

def scalarByte (i : Nat) := fileByte SignerImage.seg0 (Facts.dataSlot.value + i)

/-- The static scalar contains an 8-byte header followed by four raw limbs. -/
def scalar : ObjectLayout where
  start := pointer Facts.dataSlot.value
  header := chunk 8 scalarByte
  slots := []
  payload := chunk 32 (fun i => scalarByte (8 + i))
  persistent := true

def args (i : Fin 6) : VA :=
  match i.val with
  | 0 => 0x20010000
  | 1 => 0x7000f110
  | 2 => 0x7000f170
  | 3 => 0x7000f150
  | _ => 0

def setup (tables : Nat → Prop) : Setup where
  pe := ⟨0, by decide⟩
  context := ctx.addr
  callerSP := args 1
  outerFP := 0
  outerLR := 0
  objects := [scalar]
  globalRoots := [scalar.start]
  frameBytes := [frame]
  tls := tlsBlock
  threadPointer := 0x50000800
  relative := relative
  phys := phys
  tables := tables

def input (tables : Nat → Prop) : Input where
  pe := (setup tables).pe
  tls := (setup tables).threadPointer
  sp := frame.addr
  fp := 0x7000f090
  args := args
  bits := 43
  relro := relro
  stack := [frame]
  live := [ctx]
  staticData := [scalar.block]
  tlsData := tlsBlock
  roots := [ctx.addr,scalar.start]
  owner := owner
  table := tables

/-- State fields read by the program side of the seal. -/
structure Registers (s : State) : Prop where
  sp : s.regs.SP_EL0 = frame.addr
  fp : s.regs.gpr[29] = 0x7000f090
  lr : s.regs.gpr[30] = pointer Facts.postSealRootOff
  tp : (userRegs s).tlsRW = 0x50000800
  x24 : s.regs.gpr[24] = args 0
  saved : ∀ i : Fin 5, s.regs.gpr[19 + i.val] = args i.succ

structure Placement (r : LaunchRecord) : Prop where
  base : r.base = BitVec.ofNat 64 bias
  stackLo : r.stackLo = 0x70000000
  stackHi : r.stackHi = 0x70010000
  vvar : r.vvar = 0x60000000
  vdso : r.vdso = 0x60010000
  rseq : r.rseqArea = 0x50000840

end CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
end
