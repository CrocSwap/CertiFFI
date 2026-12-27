/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0TableMemory
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.BlockGlue

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.TableRecorded
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Entry CertiFFI.Card.Interrupt
open CertiFFI.Card.Rules.Release.Export KitMem SvebM1b
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open CertiFFI.Programs.Signer.Function.CTKernel.EC
open CtTableSelectBlocks CtTableSelectRecorded OSWitness.Machine
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

theorem slotSpan (k n : Nat) (fit : 8*k+n ≤ 4096) :
    SpanAt scope (bottom + BitVec.ofNat 64 (8*k)) n 8 := by
  have b := stack 0
  have low := b.low
  refine ⟨?_,beq_iff_eq.mp (b.align8_at k),?_⟩
  · rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  intro j hj
  exact .inl ⟨8*k+j,by omega,by rw [BitVec.add_assoc,← BitVec.ofNat_add]; rfl⟩

theorem frameSP : stackOK (top - 128#64) 31#5 := by
  intro _
  decide +kernel

theorem frameOff (k : Nat) :
    top - 128#64 + BitVec.ofNat 64 (8*k) = bottom + BitVec.ofNat 64 (8*(496+k)) := by
  rw [Nat.mul_add,BitVec.ofNat_add,← BitVec.add_assoc]
  rfl

theorem frameSpan (k n : Nat) (fit : 8*k+n ≤ 128) :
    SpanAt scope (top - 128#64 + BitVec.ofNat 64 (8*k)) n 8 := by
  rw [frameOff]
  exact slotSpan _ _ (by omega)

theorem Live.frameWrite {s : State} (h : Live s) (k n : Nat) (fit : 8*k+n ≤ 128) :
    WriteNormalOK env s (top - 128#64 + BitVec.ofNat 64 (8*k)) n := by
  rw [frameOff]
  exact h.budget.write _ _ (by omega)

theorem initRegs (V : Bytes) :
    let g := b0_g_10 base registers top none V
    b0_sp_1 base registers top none V = top - 128#64 ∧
    g[19] = bottom ∧ g[21] = row 0 ∧ g[22] = 1#64 := by
  change b0_sp_1 base registers top none (fun _ => none) = top - 128#64 ∧
    (b0_g_10 base registers top none (fun _ => none))[19] = bottom ∧
    (b0_g_10 base registers top none (fun _ => none))[21] = row 0 ∧
    (b0_g_10 base registers top none (fun _ => none))[22] = 1#64
  decide +kernel

end CertiFFI.Programs.Signer.Function.Card.CTKernel.TableRecorded
end
