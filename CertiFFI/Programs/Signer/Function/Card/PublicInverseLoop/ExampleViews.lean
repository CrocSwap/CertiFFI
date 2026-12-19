/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.ExampleMemory

public section
namespace CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Example
open IsaWitness.Std IsaWitness.Std.Leak IsaWitness.Std.Translate IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem fetch : el0FetchPA? initial (base 0) = some entryOff := by
  unfold el0FetchPA?
  rw [mem]
  decide +kernel

theorem resume : el0FetchPA? initial (BitVec.ofNat 64 returnOff) = some returnOff := by
  unfold el0FetchPA?
  rw [mem]
  decide +kernel

theorem immutable : el0WritePA? initial (BitVec.ofNat 64 x5Off) = none ∧
    el0WritePA? initial (BitVec.ofNat 64 x6Off) = none := by
  unfold el0WritePA? el0Write?
  rw [mem]
  decide +kernel

theorem scratch : el0WritePA? initial 0x11f60#64 = some 0x11f60 ∧
    el0FetchPA? initial 0x11f60#64 = none := by
  unfold el0WritePA? el0Write? el0FetchPA?
  rw [mem]
  decide +kernel

theorem headers : el0WritePA? initial 0x10000#64 = some 0x10000 ∧
    el0WritePA? initial 0x10080#64 = some 0x10080 ∧
    el0FetchPA? initial 0x10000#64 = none := by
  unfold el0WritePA? el0Write? el0FetchPA?
  rw [mem]
  decide +kernel

end CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop.Example
