/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScFromBytesCert
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0LeafSchedule

/-! Exact timing and caller transport for scalar decoding at arbitrary byte alignment. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel
open IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Leak IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.RegionRelLoop
open CertiFFI.Card.Walk.CT0Step CertiFFI.Card.Walk.OpStep
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open CertiFFI.Card.Rules.Release.TwoRun CT0KernelEnv CT0Route
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2400000

namespace CT0ScFromBytes
open CtScFromBytes CtScFromBytesBlocks
variable [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]

theorem normalSchedule (out : BitVec 64)
    (reads : LdpExact.NormalEvents) (events : IsaWitness.Release.TwoRun.StpWord.WriteEvents)
    {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base retPC : BitVec 64} {retW : BitVec 32}
    (code : CodeAt E base) (back : E.code retPC retW) (sec : Nat → Prop) (r0 : Regs) :
    let a := normalCert out reads events good det code back sec r0
    a.lock.steps = 41 ∧ Visible a.lock := by
  dsimp only
  unfold normalCert CT0PairLeaf.Shape.ofNormal CT0FnCert.straightLeaf
  apply scheduleOfSingleSteps
  · exact fun _ _ => kernelPub_pc (leaf out).mask
  intro k hk
  dsimp only
  split <;> rfl

def boundary (c : Context) (E : Env) (out : BitVec 64) (n : Nat) : SLab :=
  kernelLLab mask c.sec (reached ((leaf out).Entry E (pcAt (c.base listing)) c.sec c.r0
    (NormalStart out E (c.base listing) c.ret)) n)

/-- Caller-specific conditions are restricted to the entry and return boundaries.
The output pointer can be fixed without keeping x0 public through the body. -/
structure Input (c : Context) (p q : Point) where
  E : Env
  out : BitVec 64
  retW : BitVec 32
  good : E.Safe
  det : CodeDet E.code
  code : CodeAt E (c.base listing)
  back : E.code c.ret retW
  reads : LdpExact.NormalEvents
  writes : IsaWitness.Release.TwoRun.StpWord.WriteEvents
  enter : (p.lab c).Le (boundary c E out 0)
  exit : ∀ s t, reached p.holds 41 s → reached p.holds 41 t →
    SLow (boundary c E out 41) s t → SLow (q.lab c) s t

namespace Input
variable {c : Context} {p q : Point} (i : Input c p q)

def body : CT0FnCert [listing] (boundary c i.E i.out 0) (boundary c i.E i.out 41) :=
  normalCert i.out i.reads i.writes i.good i.det i.code i.back c.sec c.r0

theorem timing : i.body.lock.steps = 41 ∧ Visible i.body.lock :=
  normalSchedule i.out i.reads i.writes i.good i.det i.code i.back c.sec c.r0

theorem transport : Transport c p q i.body.lock := by
  refine ⟨by rw [i.timing.1]; decide, i.enter,?_⟩
  rw [i.timing.1]
  exact i.exit

def routeCert : CT0FnCert [listing] (p.lab c) (q.lab c) :=
  Transport.cert i.body i.transport

theorem steps : i.routeCert.lock.steps = 41 := i.timing.1

theorem visible : Visible i.routeCert.lock := i.transport.visible i.timing.2

end Input
end CT0ScFromBytes
end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
