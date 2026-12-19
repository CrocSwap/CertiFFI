/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.CardGeneric
public import CertiFFI.Programs.Signer.Function.Runtime.Defs.CardImageSigner
public import OSWitness.Standard.LaunchCfg

@[expose] public noncomputable section
set_option autoImplicit false
namespace CertiFFI.Programs.Signer.Runtime.T3
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open OSWitness.Machine OSWitness.Contract OSWitness.Standard OSWitness.Deploy
open OSWitness.Deploy.MemLink OSWitness.Linux IsaWitness.Std.UserView
open IsaWitness.Std (State)

/-- D-HWAFDBM and D-IDVIEW in VHE. HA, HD, HAFT, EnIA, EnIB, EnDA and EnDB.
No PAC keys are selected by this predicate. -/
def Replay (s : State) : Prop :=
  let t := s.regs.bank_BitVec_64 .TCR_EL2
  let a := s.regs.bank_BitVec_64 .SCTLR_EL2
  t.getLsbD 39 = true ∧ t.getLsbD 40 = true ∧
    (s.regs.bank_BitVec_64 .TCR2_EL2).getLsbD 11 = false ∧
    a.getLsbD 31 = true ∧ a.getLsbD 30 = true ∧
    a.getLsbD 27 = true ∧ a.getLsbD 13 = true

/-- The visible zero frame pointer cannot lead to a saved return through unmapped zero. -/
def Bare (s : State) : Prop :=
  let v := CertiFFI.Card.OS.Standard.abiView (userSide s)
  v.gpr 29 = 0#64 ∧ v.mem 0#64 = none ∧ v.mem 8#64 = none

/-- Positive exercise of the pin on this exact launch record and view. -/
def Launch (r : LaunchRecord) (path : List UInt8) (fp : State → List Buffer)
    (x : RealRun) (k : LinuxK) (ys : List State) (s : State) : Prop :=
  prevState x r.main ys 0 = some s ∧ LaunchCfgK (V1.v1LaunchCfg path fp) k (r.tidOf r.main) ∧
    ImageAtLaunch r k s ∧ Replay s

/-- A single thread from launch until the terminal environment chain. -/
def runN (main : Nat) (s : State) (ys : List State)
    (out : List (BitVec 8) × List (BitVec 8)) : RealRun where
  init := s.mem
  start t := if t = main then some s else none
  states t := if t = main then ys else []
  output := out

/-- Extend a projection only on this execution. -/
def insertN (P : CycleProj) (x : RealRun) (cs : List CycleObs) : CycleProj := by
  classical
  exact ⟨fun y i => if y = x then cs[i]? else P.obs y i⟩

/-- Each cycle is recorded at its actual position, starting at the initial PC.
The first observation is a near miss. -/
def Miss (r : LaunchRecord) (s : State) (ys : List State) (cs : List CycleObs) : Prop :=
  (∃ c, cs[0]? = some c ∧ c.start = s) ∧
  (cs.map CycleObs.post = ys) ∧
  (∀ (j : Nat) (c : CycleObs), cs[j]? = some c → (s :: ys)[j]? = some c.start) ∧
  (∀ c ∈ cs, c.start.regs.PSTATE.EL = 0#2) ∧
  (∀ c ∈ cs, SailCycleV42 Rat c.start c.post) ∧
  (∀ c ∈ cs, c.pc ≠ r.base + BitVec.ofNat 64 Facts.postSealRootOff) ∧
  (∀ t ∈ s :: ys, Replay t) ∧
  (∀ t ∈ s :: ys, Bare t)

end CertiFFI.Programs.Signer.Runtime.T3
