/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.SharedFacts
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0KernelEnv

/-! Concrete input pair for the signer. Both states start with the same
public arguments and choice streams. The final byte of the key differs. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
open CertiFFI.Card.Interrupt.Entry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Leak IsaWitness.Std.TwoRun
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Grades CertiFFI.Card.Rules.Std.Cycle
open CertiFFI.Card.Walk.CT0Step CertiFFI.Card.Walk.CT1Lift
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open CertiFFI.Programs.Signer.Runtime.EntryCard
open OSWitness.Standard OSWitness.Standard.SealStep OSWitness.Standard.SealHardware OSWitness.Deploy.MemLink
open EntryCT0 CT0KernelEnv
set_option autoImplicit false
set_option maxRecDepth 20000

def pairInv (s : State) : Prop := ∃ i, s = state i

def secret := ctSignSec args (state 0)
def publicByte (q : Nat) := ¬ secret q
def publicRegs := kernelPub (fun _ => false)
def entryLabel := kernelLLab (fun _ => false) secret pairInv

theorem admitted (i : Fin 2) : pairInv (state i) := ⟨i,rfl⟩

theorem inputs {s : State} (h : pairInv s) :
    ∃ i, CtSignX layout args image F (key i) msg none r k s ∧
      OnCore s ∧ EntryY.AccessOK (ctFullScope layout args) k s := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨i, x i, core i, acc i⟩

theorem sb (i : Fin 2) : featureAt (state i).regs .FEAT_SB = true := by
  obtain ⟨j,chip⟩ := core i
  have on : ∀ n : Fin 20, (IsaWitness.Chip.GB10.core n).implemented .FEAT_SB = some true :=
    by decide +kernel
  exact chip.2.2 _ _ (on j)

theorem byteDiff :
    secret (pa args.sk + 31) ∧
    (state 0).mem.get? (pa args.sk + 31) = some 1#8 ∧
    (state 1).mem.get? (pa args.sk + 31) = some 2#8 := by
  refine ⟨secretCover 0 _ ?_,keyRead 0 31,keyRead 1 31⟩
  change descriptor.key.contains (descriptor.key.base + 31)
  unfold Card.Entry.Buffer.contains
  have size : descriptor.key.size = 32 := rfl
  omega

theorem publicEq (pub : List Loc) (i j : Fin 2) :
    LowEq (SecPolicy.ofLocs pub publicByte) (state i) (state j) := by
  refine ⟨rfl, ⟨?_,rfl,rfl⟩, ?_⟩
  · exact fun l _ => UserView.LocAlg.copy_self l (state i).regs
  · intro q pubq
    have out : ¬ descriptor.key.contains q := fun h => pubq (secretCover 0 q h)
    exact (descriptor.outside seed (keyBytes i) out).trans
      (descriptor.outside seed (keyBytes j) out).symm

theorem distinct :
    ∃ s u, pairInv s ∧ pairInv u ∧ LowEq (SecPolicy.ofLocs publicRegs publicByte) s u ∧
      ∃ q, ¬ publicByte q ∧ s.mem.get? q ≠ u.mem.get? q := by
  obtain ⟨sec, a, b⟩ := byteDiff
  refine ⟨_, _, admitted 0, admitted 1, publicEq _ 0 1, _, fun h => h sec, ?_⟩
  rw [a,b]
  decide

theorem low (i j : Fin 2) : SLow entryLabel (state i) (state j) := by
  obtain ⟨_, ⟨regs, choice, occ⟩, mem⟩ := publicEq publicRegs i j
  exact ⟨⟨regs, choice, occ, mem, trivial, trivial⟩, admitted i, admitted j⟩

theorem ct0Inputs (i j : Fin 2) :
    CtSignCT0X layout args image F msg (key i) (key j) none none r entryLabel k k (state i) (state j) :=
  ⟨x i, x j, low i j⟩

/-- Apply the CT0 entry theorem at the two real inputs. The concrete
schedule and its first execution are separate obligations. -/
theorem pairedRuns {out : SLab} {t : State}
    (cert : CT0FnCert AllCT1.allListings entryLabel out)
    (run : RunG (UserCycle Rat fullInventory) cert.lock.steps (state 0) t) :
    CT1KernelCert AllCT1.allListings ∧
    ∃ u, RunG (UserCycle Rat fullInventory) cert.lock.steps (state 1) u ∧
      SameObs eraseValue (state 0) t (state 1) u ∧ SLow out t u :=
  ctSign_ct0_userFirst (ct0Inputs 0 1) cert run

end CertiFFI.Programs.Signer.Function.Card.CTKernel.Shared
end
