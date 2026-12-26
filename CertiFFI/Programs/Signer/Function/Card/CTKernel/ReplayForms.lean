/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Entry.CT0ReplayPlan

/-! One concrete encoding of each register, branch and conditional form, in
both widths where they exist. All proofs come from `replay_row`. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ReplayPlan
open CertiFFI.Card.Interrupt.Entry.CT0ReplayPlan
open CertiFFI.Card.Walk
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

example : Replayable (.cbnz ⟨1#1,0x7fffe#19,3#5⟩) := by replay_row
example : Replayable (.cbnz ⟨0#1,0x7fffe#19,3#5⟩) := by replay_row
example : Replayable (.tbz ⟨1#1,5#5,16#14,3#5⟩) := by replay_row
example : Replayable (.tbz ⟨0#1,5#5,16#14,3#5⟩) := by replay_row
example : Replayable (.tbnz ⟨1#1,5#5,0x3ff0#14,3#5⟩) := by replay_row
example : Replayable (.tbnz ⟨0#1,5#5,0x3ff0#14,3#5⟩) := by replay_row
example : Replayable (.lslv ⟨1#1,2#5,1#5,0#5⟩) := by replay_row
example : Replayable (.lslv ⟨0#1,2#5,1#5,0#5⟩) := by replay_row
example : Replayable (.asrv ⟨1#1,2#5,1#5,0#5⟩) := by replay_row
example : Replayable (.asrv ⟨0#1,2#5,1#5,0#5⟩) := by replay_row
example : Replayable (.rorv ⟨1#1,2#5,1#5,0#5⟩) := by replay_row
example : Replayable (.rorv ⟨0#1,2#5,1#5,0#5⟩) := by replay_row
example : Replayable (.rbit ⟨1#1,1#5,0#5⟩) := by replay_row
example : Replayable (.rbit ⟨0#1,1#5,0#5⟩) := by replay_row
example : Replayable (.udiv ⟨1#1,2#5,1#5,0#5⟩) := by replay_row
example : Replayable (.udiv ⟨0#1,2#5,1#5,0#5⟩) := by replay_row
example : Replayable (.sdiv ⟨1#1,2#5,1#5,0#5⟩) := by replay_row
example : Replayable (.sdiv ⟨0#1,31#5,1#5,0#5⟩) := by replay_row -- by WZR
example : Replayable (.clz ⟨1#1,1#5,0#5⟩) := by replay_row
example : Replayable (.clz ⟨0#1,1#5,0#5⟩) := by replay_row
example : Replayable (.smulh ⟨2#5,1#5,0#5⟩) := by replay_row
example : Replayable (.eonShift ⟨1#1,0#2,2#5,0#6,1#5,0#5⟩) := by replay_row
example : Replayable (.eonShift ⟨0#1,3#2,2#5,7#6,1#5,0#5⟩) := by replay_row
example : Replayable (.rev16 ⟨1#1,1#5,0#5⟩) := by replay_row
example : Replayable (.rev16 ⟨0#1,1#5,0#5⟩) := by replay_row
example : Replayable (.msub ⟨1#1,2#5,3#5,1#5,0#5⟩) := by replay_row
example : Replayable (.msub ⟨0#1,2#5,3#5,1#5,0#5⟩) := by replay_row
example : Replayable (.umaddl ⟨2#5,3#5,1#5,0#5⟩) := by replay_row
example : Replayable (.smaddl ⟨2#5,3#5,1#5,0#5⟩) := by replay_row
example : Replayable (.addExtend ⟨1#1,2#5,2#3,3#3,1#5,0#5⟩) := by replay_row
example : Replayable (.addExtend ⟨0#1,2#5,2#3,3#3,1#5,0#5⟩) := by replay_row
example : Replayable (.addsExtend ⟨1#1,2#5,0#3,2#3,1#5,0#5⟩) := by replay_row
example : Replayable (.addsExtend ⟨0#1,2#5,0#3,2#3,1#5,0#5⟩) := by replay_row
example : Replayable (.subExtend ⟨1#1,2#5,2#3,3#3,1#5,0#5⟩) := by replay_row
example : Replayable (.subExtend ⟨0#1,2#5,6#3,0#3,1#5,0#5⟩) := by replay_row
example : Replayable (.subExtend ⟨1#1,2#5,3#3,0#3,31#5,31#5⟩) := by replay_row -- SUB SP, SP, X2
example : Replayable (.subsExtend ⟨1#1,2#5,6#3,0#3,1#5,31#5⟩) := by replay_row
example : Replayable (.subsExtend ⟨0#1,2#5,6#3,0#3,1#5,31#5⟩) := by replay_row
example : Replayable (.bicsShift ⟨1#1,0#2,2#5,3#6,1#5,0#5⟩) := by replay_row
example : Replayable (.bicsShift ⟨0#1,0#2,2#5,3#6,1#5,0#5⟩) := by replay_row
example : Replayable (.adr ⟨1#2,4#19,0#5⟩) := by replay_row
example : Replayable (.csneg ⟨1#1,2#5,11#4,1#5,0#5⟩) := by replay_row
example : Replayable (.csneg ⟨0#1,2#5,11#4,1#5,0#5⟩) := by replay_row
example : Replayable (.ccmpReg ⟨1#1,2#5,1#4,1#5,4#4⟩) := by replay_row
example : Replayable (.ccmpReg ⟨0#1,2#5,1#4,1#5,4#4⟩) := by replay_row
example : Replayable (.ccmpImm ⟨1#1,7#5,0#4,1#5,0#4⟩) := by replay_row
example : Replayable (.ccmpImm ⟨0#1,7#5,0#4,1#5,0#4⟩) := by replay_row
example : Replayable (.ccmnImm ⟨1#1,1#5,1#4,1#5,4#4⟩) := by replay_row
example : Replayable (.ccmnImm ⟨0#1,1#5,1#4,1#5,4#4⟩) := by replay_row
example : Replayable .nop := by replay_row

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0ReplayPlan
end
