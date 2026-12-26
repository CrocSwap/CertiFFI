/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Entry.CT0ReplayPlan

/-! Each memory form through `replay_row`, at the alignment that its plan supplies. -/
section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ReplayPlan
open CertiFFI.Card.Interrupt.Entry.CT0ReplayPlan
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

example : Replayable (.ldrhU ⟨3,1,0⟩) 2 := by replay_row
example : Replayable (.ldrhU ⟨3,31,0⟩) 2 := by replay_row -- stack base
example : Replayable (.strhU ⟨3,1,0⟩) 2 := by replay_row
example : Replayable (.ldrhPost ⟨2,1,0⟩) 2 := by replay_row
example : Replayable (.ldrsbU ⟨0,3,1,0⟩) 1 := by replay_row
example : Replayable (.ldrsbU ⟨1,3,1,0⟩) 1 := by replay_row -- W result
example : Replayable (.ldrshU ⟨0,3,1,0⟩) 2 := by replay_row
example : Replayable (.ldrshU ⟨1,3,1,0⟩) 2 := by replay_row
example : Replayable (.ldrswU ⟨3,1,0⟩) 4 := by replay_row
example : Replayable (.ldursb ⟨0,511,1,0⟩) 1 := by replay_row -- offset -1
example : Replayable (.ldursb ⟨1,511,1,0⟩) 1 := by replay_row
example : Replayable (.ldursh ⟨0,510,1,0⟩) 2 := by replay_row
example : Replayable (.ldursh ⟨1,510,1,0⟩) 2 := by replay_row
example : Replayable (.ldursw ⟨508,1,0⟩) 4 := by replay_row
example : Replayable (.ldurb ⟨511,1,0⟩) 1 := by replay_row -- offset -1
example : Replayable (.ldurh ⟨510,1,0⟩) 2 := by replay_row
example : Replayable (.stur ⟨1,504,1,0⟩) 8 := by replay_row
example : Replayable (.stur ⟨0,508,1,0⟩) 4 := by replay_row
example : Replayable (.stur ⟨1,8,31,0⟩) 8 := by replay_row -- stack base
example : Replayable (.sturb ⟨511,1,0⟩) 1 := by replay_row
example : Replayable (.sturh ⟨510,1,0⟩) 2 := by replay_row
example : Replayable (.sturh ⟨2,31,0⟩) 2 := by replay_row -- stack base
example : Replayable (.strPre ⟨1,496,31,30⟩) 8 := by replay_row -- STR X30, [SP, #-16]!
example : Replayable (.strPre ⟨1,8,1,0⟩) 8 := by replay_row
example : Replayable (.strPre ⟨0,508,1,0⟩) 4 := by replay_row -- W register, offset -4
example : Replayable (.strbPre ⟨511,1,0⟩) 1 := by replay_row
example : Replayable (.strhPre ⟨2,1,31⟩) 2 := by replay_row -- stores zero
example : Replayable (.strhPre ⟨2,31,0⟩) 2 := by replay_row -- stack base
example : Replayable (.strhPost ⟨4,1,31⟩) 2 := by replay_row -- STRH WZR, [X1], #4
example : Replayable (.ldrPre ⟨1,8,19,8⟩) 8 := by replay_row
example : Replayable (.ldrPre ⟨0,508,1,0⟩) 4 := by replay_row
example : Replayable (.ldrPre ⟨1,16,31,30⟩) 8 := by replay_row -- stack base
example : Replayable (.ldpPre ⟨1,2,3,1,2⟩) 8 := by replay_row -- LDP X2, X3, [X1, #16]!
example : Replayable (.ldpPre ⟨1,2,30,31,29⟩) 8 := by replay_row -- stack base
example : Replayable (.ldrbPre ⟨1,1,0⟩) 1 := by replay_row
example : Replayable (.ldrhPre ⟨2,1,0⟩) 2 := by replay_row
example : Replayable (.ldrReg ⟨1,2,3,1,1,0⟩) 8 := by replay_row
example : Replayable (.ldrReg ⟨0,2,3,1,1,0⟩) 4 := by replay_row
example : Replayable (.ldrReg ⟨1,2,2,1,1,0⟩) 8 := by replay_row -- UXTW index
example : Replayable (.ldrReg ⟨1,2,6,1,1,0⟩) 8 := by replay_row -- SXTW index
example : Replayable (.ldrReg ⟨1,2,3,1,31,0⟩) 8 := by replay_row -- stack base
example : Replayable (.strReg ⟨1,2,3,1,1,0⟩) 8 := by replay_row
example : Replayable (.strReg ⟨0,2,2,1,1,0⟩) 4 := by replay_row
example : Replayable (.ldrbReg ⟨2,3,0,1,0⟩) 1 := by replay_row
example : Replayable (.strbReg ⟨2,3,0,1,0⟩) 1 := by replay_row
example : Replayable (.ldrhReg ⟨2,3,1,1,0⟩) 2 := by replay_row
example : Replayable (.strhReg ⟨2,3,1,1,0⟩) 2 := by replay_row
example : Replayable (.ldrsbReg ⟨0,2,3,0,1,0⟩) 1 := by replay_row
example : Replayable (.ldrsbReg ⟨1,2,3,0,1,0⟩) 1 := by replay_row
example : Replayable (.ldrshReg ⟨0,2,3,1,1,0⟩) 2 := by replay_row
example : Replayable (.ldrshReg ⟨1,2,3,1,1,0⟩) 2 := by replay_row
example : Replayable (.ldrswReg ⟨2,3,1,1,0⟩) 4 := by replay_row
example : Replayable (.ldrU ⟨1,3,1,0⟩) 1 := by replay_row -- 8 bytes, any alignment
example : Replayable (.ldrU ⟨1,3,1,0⟩) 8 := by replay_row
example : Replayable (.ldrU ⟨0,3,1,0⟩) 1 := by replay_row
example : Replayable (.ldur ⟨1,7,1,0⟩) 1 := by replay_row

/-! Narrower alignment than the access needs stays refused. -/
example : True := by -- halfword load
  fail_if_success have : Replayable (.ldrhU ⟨3,1,0⟩) 1 := by replay_row
  trivial
example : True := by -- halfword store
  fail_if_success have : Replayable (.strhU ⟨3,1,0⟩) 1 := by replay_row
  trivial
example : True := by -- 8-byte store
  fail_if_success have : Replayable (.stur ⟨1,8,1,0⟩) 1 := by replay_row
  trivial
example : True := by -- 8-byte indexed store
  fail_if_success have : Replayable (.strReg ⟨1,2,3,1,1,0⟩) 4 := by replay_row
  trivial

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ReplayPlan
end
