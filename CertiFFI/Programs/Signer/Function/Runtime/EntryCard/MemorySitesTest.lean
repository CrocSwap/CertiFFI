/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Interrupt.Entry.IndexedSites

/-! Register offset, unscaled and post-indexed loads have overlapping high
opcode bits. Exercise the full site proof, including the address used. -/
section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard
open CertiFFI.Card.Interrupt.Entry
open CertiFFI.Card.Interrupt CertiFFI.Card.Interrupt.Replay
open IsaWitness.Forms.Impl.Forms.AddSubExtend (regValue kind)
open IsaWitness.Std OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

variable {P : VA → Prop} {p : RunStep}

example (span : SpanAt P (p.pre.regs.gpr[1] + regValue (kind 3#3) 0 p.pre.regs.gpr[2]) 4 4)
    (clean : CleanSpan p (p.pre.regs.gpr[1] + regValue (kind 3#3) 0 p.pre.regs.gpr[2]) 4) :
    SiteProof P p 0xb8626820#32 := by
  intro m _ _ _ _ _ h _
  memory_site h, span, clean
  change m.regs.gpr[1] + regValue (kind 3#3) 0 m.regs.gpr[2] = _
  rw [h.gpr]

example (span : SpanAt P (p.pre.regs.gpr[1] + regValue (kind 3#3) 0 p.pre.regs.gpr[2]) 8 8)
    (clean : CleanSpan p (p.pre.regs.gpr[1] + regValue (kind 3#3) 0 p.pre.regs.gpr[2]) 8) :
    SiteProof P p 0xf8626820#32 := by
  intro m _ _ _ _ _ h _
  memory_site h, span, clean
  change m.regs.gpr[1] + regValue (kind 3#3) 0 m.regs.gpr[2] = _
  rw [h.gpr]

example (span : SpanAt P (p.pre.regs.gpr[1] + 8#64) 4 4)
    (clean : CleanSpan p (p.pre.regs.gpr[1] + 8#64) 4) :
    SiteProof P p 0xb8408020#32 := by
  intro m _ _ _ _ _ h _
  memory_site h, span, clean
  change m.regs.gpr[1] + 8#64 = _
  rw [h.gpr]

example (span : SpanAt P (p.pre.regs.gpr[1]) 4 4)
    (clean : CleanSpan p (p.pre.regs.gpr[1]) 4) :
    SiteProof P p 0xb8408420#32 := by
  intro m _ _ _ _ _ h _
  memory_site h, span, clean
  change m.regs.gpr[1] = _
  rw [h.gpr]

end CertiFFI.Programs.Signer.Runtime.EntryCard
end
