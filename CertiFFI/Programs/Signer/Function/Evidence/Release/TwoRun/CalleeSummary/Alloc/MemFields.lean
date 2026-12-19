/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Bridge.Forms.InstructionFields

@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Alloc
open IsaWitness.Forms.Impl
set_option autoImplicit false

def x1 : Forms.LoadStore.StrImmU.Fields := ⟨1#1, 2#12, 31#5, 19#5⟩

def x13 : Forms.LoadStore.LdrImmU.Fields := ⟨1#1, 35#12, 9#5, 9#5⟩

def x14 : Forms.LoadStore.StrImmU.Fields := ⟨1#1, 0#12, 10#5, 11#5⟩

def x15 : Forms.LoadStore.LdrImmU.Fields := ⟨1#1, 1#12, 9#5, 0#5⟩

def x17 : Forms.LoadStore.LdrImmU.Fields := ⟨1#1, 0#12, 0#5, 8#5⟩

def x18 : Forms.LoadStore.LdrImmU.Fields := ⟨0#1, 4#12, 9#5, 10#5⟩

def x19 : Forms.LoadStore.StrImmU.Fields := ⟨1#1, 0#12, 0#5, 31#5⟩

def x20 : Forms.LoadStore.StrImmU.Fields := ⟨1#1, 1#12, 9#5, 8#5⟩

def x22 : Forms.LoadStore.StrImmU.Fields := ⟨0#1, 4#12, 9#5, 8#5⟩

def x23 : Forms.LoadStore.StrhImmU.Fields := ⟨2#12, 0#5, 19#5⟩

def x24 : Forms.LoadStore.LdrImmU.Fields := ⟨1#1, 2#12, 31#5, 19#5⟩

def x0 : Forms.LoadStore.StpPre.Fields := ⟨1#1, 0x7c#7, 30#5, 31#5, 29#5⟩

def x10 : Forms.LoadStore.LdpOffset.Fields := ⟨1#1, 0#7, 8#5, 10#5, 11#5⟩

def x16 : Forms.Branch.CBZ.Fields := ⟨1#1, 11#19, 0#5⟩

def x25 : Forms.LoadStore.LdpPost.Fields := ⟨1#1, 4#7, 30#5, 31#5, 29#5⟩

def x26 : Forms.Branch.RET.Fields := ⟨30#5⟩

end CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Alloc
