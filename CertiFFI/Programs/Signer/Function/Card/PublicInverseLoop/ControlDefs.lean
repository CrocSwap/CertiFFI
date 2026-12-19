/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Image
public import CertiFFI.Programs.Signer.Interface.Facts
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.WordsInventory
public import CertiFFI.Card.Rules.Release.Export.CalleeSummary.Defs
public import CertiFFI.Card.Rules.Release.Export.SveV1Closed
public import CertiFFI.Card.Bridge.Sail.AbstractRealRat

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
open CertiFFI.Programs.Signer.Function.Card.LessThanBit.Words (invNoLs64)
open CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.Export.SveV1Closed
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
open IsaWitness.Release.Export.CodeFetchView
open IsaWitness.ModelIface.Arch.Export.QuietPoll
set_option autoImplicit false

attribute [local instance] missingSysValid

def relocated (lb : BitVec 64) : Prop :=
  lb.toNat % 4096 = 0 ∧ lb.toNat + Facts.span ≤ 2 ^ 55

def wordIn (lb : BitVec 64) (off size : Nat) (addr : BitVec 64) : Prop :=
  ∃ k : Nat, 4*k + 4 ≤ size ∧ addr = lb + BitVec.ofNat 64 (off + 4*k)

/-- Aligned instruction addresses in the loop and its direct comparator,
warm allocation and single-threaded local release code. Excluding every
other path requires a proof at each call. -/
def region (lb addr : BitVec 64) : Prop :=
  (∃ k < wordCount, addr = pc lb k) ∨
  wordIn lb Facts.lessThanBitOff Facts.lessThanBitSize addr ∨
  wordIn lb Facts.allocSmallCoreOff Facts.allocSmallCoreSize addr ∨
  wordIn lb Facts.decRefColdOff Facts.decRefColdSize addr ∨
  wordIn lb Facts.miFreeOff Facts.miFreeSize addr

def codeWordAt (s : State) (addr : BitVec 64) (w : BitVec 32) : Prop :=
  ∃ e0 e1 e2 e3 : BitVec 8, codeWord e0 e1 e2 e3 = w ∧
    CodeAtPC (seeReset s) addr e0 e1 e2 e3 ∧
    ∀ j < 4, Step.FetchBacked (seeReset s) (addr + BitVec.ofNat 64 j)

def continuation (lb : BitVec 64) (s : State) : Prop :=
  s.regs.gpr[30] = lb + BitVec.ofNat 64 returnOff ∧
  ¬ region lb s.regs.gpr[30] ∧ LineCert.WordStatic resumeWord ∧
  codeWordAt s s.regs.gpr[30] resumeWord

def site (lb : BitVec 64) (k : Nat) (s : State) : Prop :=
  k < wordCount ∧ s.regs._PC = pc lb k

def ready (lb : BitVec 64) (k : Nat) (s : State) : Prop :=
  LineCert.Ready I0 hI0 (real := Rat) invNoLs64 words (site lb) k (seeReset s) ∧
  QuietPend s.regs

def runs (n : Nat) (s t : State) : Prop :=
  RunG (UserCycle Rat invNoLs64) n s t

def returnsToCaller (s t : State) : Prop :=
  t.regs._PC = s.regs.gpr[30] ∧ CalleeSummary.AbiFrame s t ∧
  CalleeSummary.SysFrame s t ∧ t.regs.PSTATE.BTYPE = 0#2 ∧ QuietPend t.regs ∧
  CalleeSummary.Resumes Rat invNoLs64 s t

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
