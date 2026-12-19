/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Forms.InstructionFields

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
open IsaWitness.Forms.Impl
set_option autoImplicit false

/-- Word 0: `stp x29, x30, [sp, #-32]!`. -/
def xStp : Forms.LoadStore.StpPre.Fields := ⟨1#1, 0x7c#7, 30#5, 31#5, 29#5⟩

/-- Word 1: `str x19, [sp, #16]`. -/
def xStrX19 : Forms.LoadStore.StrImmU.Fields := ⟨1#1, 2#12, 31#5, 19#5⟩

/-- Word 3: `ldp x8, x9, [x0, #8]`. -/
def xLdp : Forms.LoadStore.LdpOffset.Fields := ⟨1#1, 1#7, 9#5, 0#5, 8#5⟩

/-- Word 7: `b.ls` (+24). -/
def xBls : Forms.Branch.BCond.Fields := ⟨6#19, 9#4⟩

/-- Word 13: `ldr w8, [x0]`. -/
def xLdrW8 : Forms.LoadStore.LdrImmU.Fields := ⟨0#1, 0#12, 0#5, 8#5⟩

/-- Word 15: `b.eq` (+12). -/
def xBeq : Forms.Branch.BCond.Fields := ⟨3#19, 0#4⟩

/-- Word 18: `ldr x8, [x0, #8]`. -/
def xLdrX8 : Forms.LoadStore.LdrImmU.Fields := ⟨1#1, 1#12, 0#5, 8#5⟩

/-- Word 21: `strb w19, [x9, #24]`. -/
def xStrb : Forms.LoadStore.StrbImmU.Fields := ⟨24#12, 9#5, 19#5⟩

/-- Word 22: `str x8, [x0, #8]`. -/
def xStrX8 : Forms.LoadStore.StrImmU.Fields := ⟨1#1, 1#12, 0#5, 8#5⟩

/-- Word 23: `ldr x19, [sp, #16]`. -/
def xLdrX19 : Forms.LoadStore.LdrImmU.Fields := ⟨1#1, 2#12, 31#5, 19#5⟩

/-- Word 24: `ldp x29, x30, [sp], #32`. -/
def xLdpPost : Forms.LoadStore.LdpPost.Fields := ⟨1#1, 4#7, 30#5, 31#5, 29#5⟩

/-- Word 25: `ret`. -/
def xRet : Forms.Branch.RET.Fields := ⟨30#5⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
