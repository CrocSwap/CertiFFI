/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.Frame
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Program.AllocData

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
open OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open OSWitness.Standard.SealHardware OSWitness.Standard.V1ProcessFrame OSWitness.Deploy
open CertiFFI.Programs.Signer.Function.Card.LessThanBit CertiFFI.Card.Runtime
open IsaWitness.Std (State)
open IsaWitness.Chip IsaWitness.Chip.GB10
open CertiFFI.Card.OS.Standard.Call
set_option autoImplicit false

theorem incoming {s : State} {r : LaunchRecord} (read : Readback s)
    (base : r.base = BitVec.ofNat 64 bias) (tables : Nat → Prop) :
    Region (input tables) s frame.addr 432 true ∧
    WordAt s 0x7000f090 (args 1 + 128) ∧
    WordAt s (0x7000f090 + 8) (addr r wrapperReturn) ∧
    WordAt s (frame.addr + 160) ctx.addr ∧
    WordAt s (args 1 + 128) 0 ∧ WordAt s (args 1 + 136) 0 := by
  rw [pointer_eq base]
  exact ⟨frame_region read tables 0 432 (by decide),
    wordCheck_sound read (by decide +kernel), wordCheck_sound read (by decide +kernel),
    wordCheck_sound read (by decide +kernel), wordCheck_sound read (by decide +kernel),
    wordCheck_sound read (by decide +kernel)⟩

theorem context {s : State} {r : LaunchRecord} (read : Readback s)
    (base : r.base = BitVec.ofNat 64 bias) :
    ctx.addr ≠ 0 ∧ SameBytes s ctx.addr (addr r contextInit) 192 ∧
    WordAt s (ctx.addr+192) 0 ∧ SameBytes s (ctx.addr+200) (addr r callback1) 32 ∧
    userMem s (ctx.addr+232) = some 1 ∧
    (∀ i : Nat, 233 ≤ i → i < 236 → userMem s (ctx.addr + BitVec.ofNat 64 i) = some 0) := by
  refine ⟨by decide, copy_ro read base ctxSpan 0 contextInit 192 (by decide) (by decide) ?_,
    wordCheck_sound read (by decide +kernel), callbacks read base, ?_, ?_⟩
  · intro i hi
    rw [Nat.zero_add, contextByte, ite_eq_left hi]
  · exact span_mem ctxSpan read (i := 232) (by decide)
  · intro i hl hu
    change userMem s (BitVec.ofNat 64 0x20010000 + BitVec.ofNat 64 i) = _
    rw [← BitVec.ofNat_add, span_mem ctxSpan read (by omega), contextByte,
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]

theorem caller {r : LaunchRecord} {s : State} (place : Placement r) (regs : Registers s)
    (tables : Nat → Prop) :
    s.regs.gpr[29] = (input tables).fp ∧ s.regs.gpr[30] = addr r Facts.postSealRootOff ∧
    ∃ b ∈ (input tables).stack, Within b (input tables).fp ∧ Within b ((input tables).fp + 15) := by
  rw [pointer_eq place.base]
  refine ⟨regs.fp, regs.lr, frame, List.mem_cons_self, ⟨144, ?_, rfl⟩, ⟨159, ?_, rfl⟩⟩ <;>
    rw [show frame.bytes.length = 432 from chunk_length 432 frameByte] <;> decide

theorem stack {r : LaunchRecord} {s : State} (place : Placement r) (regs : Registers s) :
    s.regs.SP_EL0 = frame.addr ∧ frame.addr.toNat % 16 = 0 ∧
    r.stackLo.toNat + 8192 ≤ frame.addr.toNat ∧ frame.addr.toNat ≤ r.stackHi.toNat := by
  rw [place.stackLo, place.stackHi]
  exact ⟨regs.sp, by decide, by decide, by decide⟩

theorem tls {s : State} (regs : Registers s) :
    (userRegs s).tlsRW = 0x50000800 ∧ Within tlsBlock 0x50000800 := by
  refine ⟨regs.tp, 0x800, ?_, rfl⟩
  simp only [tlsBlock, chunk_length]
  decide

end CertiFFI.Programs.Signer.Runtime.Seal.ProgramWitness
end
