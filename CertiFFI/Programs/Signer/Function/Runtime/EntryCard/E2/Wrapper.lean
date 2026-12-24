/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Contract.Boundary
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.E2.Defs
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.IscDefs

/-! D2891. The three wrapper calls. Entry predicates only mention the caller's
input. The contracts below are partial correctness obligations on model paths.
They do not promise a successful OS operation or exclude a failing setup. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.E2
open CertiFFI.Card.Interrupt.Entry
open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard OSWitness.Standard.V1ProcessFrame
open CertiFFI.Card.Contract.Boundary
open CertiFFI.Card.Rules.Release.Export.KitMem (TagClosed)
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open IsaWitness.Std (State)
set_option autoImplicit false

/-- The entry and caller link are relative to the same image base. -/
structure Site where
  entry : VA
  link : VA

/-- Read a direct BL from the packed executable load of the pinned image.
The three sites use the caller's link, not an arbitrary in-text address. -/
def callAt (pc : Nat) : Option Site := do
  guard (Facts.load1Vaddr ≤ pc ∧ pc + 4 ≤ Facts.load1Vaddr + Facts.load1Filesz)
  let byte := fun i => CertiFFI.Abi.chunkByteAt SignerFacts.seg1 (pc - Facts.load1Vaddr + i)
  let w := BitVec.append (BitVec.append (← byte 3) (← byte 2)) (BitVec.append (← byte 1) (← byte 0))
  guard (w.extractLsb' 26 6 = 0b100101#6)
  let off := (BitVec.append (w.extractLsb' 0 26) (0#2 : BitVec 2)).signExtend 64
  return ⟨BitVec.ofNat 64 pc + off, BitVec.ofNat 64 (pc + 4)⟩

/-- First direct call after the signing call, within a bounded search
window. Missing calls give an invalid site, rejected by the witnesses. -/
def nextCall (pc : Nat) : Nat → Option Site
  | 0 => none
  | n+1 => match callAt pc with
    | some a => some a
    | none => nextCall (pc+4) n

def touchSite := (callAt (Facts.sealCallOff - 4)).getD ⟨0,0⟩
def sealSite := (callAt Facts.sealCallOff).getD ⟨0,0⟩
def finishSite := (nextCall Facts.sealOff 128).getD ⟨0,0⟩

def InText (off : VA) : Prop :=
  Facts.load1Vaddr ≤ off.toNat ∧ off.toNat + 4 ≤ Facts.load1Vaddr + Facts.load1Filesz ∧
    off.toNat % 4 = 0

structure Site.Valid (a : Site) : Prop where
  entry : InText a.entry
  link : InText a.link
  distinct : a.entry ≠ a.link

/-- Input to a wrapper helper. The stack reservation is a bound, not a
residency guarantee. A first return has to restore the caller's frame. -/
structure Entry (a : Site) (depth : Nat) (r : LaunchRecord) (k : LinuxK) (s : State) : Prop where
  valid : a.Valid
  image : ImageAt r s
  pc : s.regs._PC = r.base + a.entry
  link : s.regs.gpr[30] = r.base + a.link
  el : s.regs.PSTATE.EL = 0#2
  stack : s.regs.SP_EL0.toNat % 16 = 0 ∧
    r.stackLo.toNat + depth ≤ s.regs.SP_EL0.toNat ∧
    s.regs.SP_EL0.toNat ≤ r.stackHi.toNat ∧ r.stackHi.toNat ≤ 2^55
  reserve : ∀ v, CertiFFI.Card.StackScratch s.regs.SP_EL0 depth v → k.stackReserve v
  thread : k.threads = [r.tidOf r.main]
  filter : r.fa = CertiFFI.Deploy.Seccomp.seccompFa
  normal : k.seccompStrict = false
  privateProcess : k.dumpable = false

/-- A syscall uses the entry state in its own label. Repeated writes are
kept, including short writes. -/
def syscalls (tr : Trace) : List Nat :=
  tr.labels.filterMap fun label => match label.1 with
    | .entry t => some (callNr (userSide t))
    | _ => none

/-- Only the scratch bytes and tagged aliases may be changed by user
instructions. The final frame also constrains the kernel-backed contents. -/
def ScratchOnly (depth : Nat) (s : State) (tr : Trace) : Prop :=
  ∀ st ∈ tr.steps, st.kind = .cycle → ∀ v : VA, v.getLsbD 55 = false →
    userMem st.pre v ≠ userMem st.post v →
    TagClosed (CertiFFI.Card.StackScratch s.regs.SP_EL0 depth) v

structure Frame (depth : Nat) (r : LaunchRecord) (k : LinuxK) (s : State)
    (tr : Trace) (l : LinuxK) (t : State) : Prop where
  scratch : ScratchOnly depth s tr
  caller : CertiFFI.Card.CardFrame r.os.space (SignerFootprint r)
    (TagClosed (CertiFFI.Card.StackScratch s.regs.SP_EL0 depth)) depth k (userSide s) l (userSide t)
  vectors : ∀ i : Fin 32, 8 ≤ i.val → i.val < 16 →
    (t.regs._Z[i]).extractLsb' 0 64 = (s.regs._Z[i]).extractLsb' 0 64
  stdout : l.written = k.written
  fds : l.fds = k.fds

def touchDepth : Nat := 64 * 1024 + 32
def sealDepth : Nat := 48 + 32

/-- The loop touches sixteen page-spaced bytes and the final byte of
the local array. Only the probe locations are specified inside scratch. -/
def Probed (s t : State) : Prop :=
  let start := s.regs.SP_EL0 - BitVec.ofNat 64 touchDepth
  (∀ i : Fin 16, userMem t (start + 8 + BitVec.ofNat 64 (4096 * i.val)) = some 0) ∧
  userMem t (s.regs.SP_EL0 - 25) = some 0

def BeforeSeal (k : LinuxK) : Prop := k.seccompFilters = []

def TouchStack (r : LaunchRecord) : Prop :=
  ∀ k s, Entry touchSite touchDepth r k s → BeforeSeal k →
    ∀ (D : DeploymentConstraints r.os) tr l t, FirstReturn D r.tidOf r.main k s tr l t →
      Frame touchDepth r k s tr l t ∧ syscalls tr = [] ∧ l = k ∧ Probed s t

-- AArch64 Linux syscall numbers for rt_sigprocmask, mlockall, prctl and seccomp.
def InstallSeal (r : LaunchRecord) : Prop :=
  ∀ k s, Entry sealSite sealDepth r k s → BeforeSeal k →
    ∀ (D : DeploymentConstraints r.os) tr l t, FirstReturn D r.tidOf r.main k s tr l t →
      Frame sealDepth r k s tr l t ∧
      syscalls tr = [135, 230, 167, 277] ∧
      T3.sealedK r l ∧ l.noNewPrivs = true ∧ l.seccompStrict = false

end CertiFFI.Programs.Signer.Runtime.EntryCard.E2
end
