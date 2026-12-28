/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ScToBytesCert
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0LeafSchedule

/-! Exact timing and caller transport for scalar encoding. -/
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

namespace CT0ScToBytes
open CtScToBytes CtScToBytesBlocks
variable [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]

theorem schedule
    (events : IsaWitness.Release.TwoRun.ScalarStore.WriteEvents)
    {E : Env} (good : E.Safe) (det : CodeDet E.code)
    {base retPC : BitVec 64} {retW : BitVec 32}
    (code : CodeAt E base) (back : E.code retPC retW) (sec : Nat → Prop) (r0 : Regs) :
    let a := cert events good det code back sec r0
    a.lock.steps = 92 ∧ Visible a.lock := by
  dsimp only
  unfold cert CT0ByteLeaf.Shape.ofViews CT0ByteLeaf.Shape.cert CT0FnCert.straightLeaf
  apply scheduleOfSingleSteps
  · exact fun _ _ => kernelPub_pc mask
  exact fun _ _ => rfl

def boundary (c : Context) (E : Env) (n : Nat) : SLab :=
  kernelLLab mask c.sec (reached (leaf.Entry E (pcAt (c.base listing)) c.sec c.r0
    (Start E (c.base listing) c.ret)) n)

/-- The public inputs are x0, x1 and the return address. -/
structure Input (c : Context) (p q : Point) where
  E : Env
  retW : BitVec 32
  good : E.Safe
  det : CodeDet E.code
  code : CodeAt E (c.base listing)
  back : E.code c.ret retW
  writes : IsaWitness.Release.TwoRun.ScalarStore.WriteEvents
  enter : (p.lab c).Le (boundary c E 0)
  exit : ∀ s t, reached p.holds 92 s → reached p.holds 92 t →
    SLow (boundary c E 92) s t → SLow (q.lab c) s t

namespace Input
variable {c : Context} {p q : Point} (i : Input c p q)

def body : CT0FnCert [listing] (boundary c i.E 0) (boundary c i.E 92) :=
  cert i.writes i.good i.det i.code i.back c.sec c.r0

theorem timing : i.body.lock.steps = 92 ∧ Visible i.body.lock :=
  schedule i.writes i.good i.det i.code i.back c.sec c.r0

theorem transport : Transport c p q i.body.lock := by
  refine ⟨by rw [i.timing.1]; decide, i.enter,?_⟩
  rw [i.timing.1]
  exact i.exit

def routeCert : CT0FnCert [listing] (p.lab c) (q.lab c) :=
  Transport.cert i.body i.transport

theorem steps : i.routeCert.lock.steps = 92 := i.timing.1

theorem visible : Visible i.routeCert.lock := i.transport.visible i.timing.2

end Input
end CT0ScToBytes
end CertiFFI.Programs.Signer.Function.Card.CTKernel
end
