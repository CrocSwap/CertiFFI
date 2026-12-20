/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Marked
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Core

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl
open OSWitness.Contract OSWitness.Linux OSWitness.Machine
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step (el0ReadByte_seeReset)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local instance] SveV1Closed.modelFacts_ForArch SveV1Closed.step_StepFacts
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_PropsWalk

set_option maxHeartbeats 250000
variable {C : Context} {s : State} {e : Ent}
theorem ld0 (h : Front C e 0 s) (view : LineCert.LdpView (e.a + 8) e.l0 e.l1 (seeReset s)) :
    ∃ t, C.Read 1 s t ∧ Front C e 1 t := by
  refine h.pair x0 (by decide) ⟨hav_0,by decide⟩ static_1 (by decide +kernel)
    enc_0 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    ?_ view rfl
  change s.regs.gpr[0] + 8#64 = _
  rw [h.g,e.g0_0]
  rfl

theorem ld1 (h : Front C e 1 s) (view : LineCert.LdpView (e.a + 24) e.l2 e.l3 (seeReset s)) :
    ∃ t, C.Read 1 s t ∧ Front C e 2 t := by
  refine h.pair x1 (by decide) ⟨hav_1,by decide⟩ static_2 (by decide +kernel)
    enc_1 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    ?_ view rfl
  change s.regs.gpr[0] + 24#64 = _
  rw [h.g,e.g1_0]
  rfl

theorem ld2 (h : Front C e 2 s) (view : LineCert.LdpView (e.a + 40) e.l4 e.l5 (seeReset s)) :
    ∃ t, C.Read 1 s t ∧ Front C e 3 t := by
  refine h.pair x2 (by decide) ⟨hav_2,by decide⟩ static_3 (by decide +kernel)
    enc_2 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    ?_ view rfl
  change s.regs.gpr[0] + 40#64 = _
  rw [h.g,e.g2_0]
  rfl

theorem ld6 (h : Front C e 6 s) (view : LineCert.LdpView (e.a + 56) e.l6 e.l7 (seeReset s)) :
    ∃ t, C.Read 1 s t ∧ Front C e 7 t := by
  refine h.pair x6 (by decide) ⟨hav_6,by decide⟩ static_7 (by decide +kernel)
    enc_6 (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    ?_ view rfl
  change s.regs.gpr[0] + 56#64 = _
  rw [h.g,e.g6_0]
  rfl

theorem or3 (h : Front C e 3 s) : ∃ t, C.Read 1 s t ∧ Front C e 4 t := by
  refine h.orr x3 (by decide) ⟨hav_3,by decide⟩ static_4 (by decide +kernel)
    enc_3 (by decide) (by decide +kernel) ?_
  change (e.gAt 3).setIfInBounds 15 ((e.gAt 3)[8] ||| ((e.gAt 3)[9] <<< 0)) = _
  rw [BitVec.shiftLeft_zero,e.g3_8,e.g3_9]
  rfl

theorem or4 (h : Front C e 4 s) : ∃ t, C.Read 1 s t ∧ Front C e 5 t := by
  refine h.orr x4 (by decide) ⟨hav_4,by decide⟩ static_5 (by decide +kernel)
    enc_4 (by decide) (by decide +kernel) ?_
  change (e.gAt 4).setIfInBounds 16 ((e.gAt 4)[10] ||| ((e.gAt 4)[11] <<< 0)) = _
  rw [BitVec.shiftLeft_zero,e.g4_10,e.g4_11]
  rfl

theorem or5 (h : Front C e 5 s) : ∃ t, C.Read 1 s t ∧ Front C e 6 t := by
  refine h.orr x5 (by decide) ⟨hav_5,by decide⟩ static_6 (by decide +kernel)
    enc_5 (by decide) (by decide +kernel) ?_
  change (e.gAt 5).setIfInBounds 16 ((e.gAt 5)[15] ||| ((e.gAt 5)[16] <<< 0)) = _
  rw [BitVec.shiftLeft_zero,e.g5_15,e.g5_16]
  rfl

theorem or7 (h : Front C e 7 s) : ∃ t, C.Read 1 s t ∧ Front C e 8 t := by
  refine h.orr x7 (by decide) ⟨hav_7,by decide⟩ static_8 (by decide +kernel)
    enc_7 (by decide) (by decide +kernel) ?_
  change (e.gAt 7).setIfInBounds 17 ((e.gAt 7)[12] ||| ((e.gAt 7)[13] <<< 0)) = _
  rw [BitVec.shiftLeft_zero,e.g7_12,e.g7_13]
  rfl

theorem or8 (h : Front C e 8 s) : ∃ t, C.Read 1 s t ∧ Front C e 9 t := by
  refine h.orr x8 (by decide) ⟨hav_8,by decide⟩ static_9 (by decide +kernel)
    enc_8 (by decide) (by decide +kernel) ?_
  change (e.gAt 8).setIfInBounds 17 ((e.gAt 8)[17] ||| ((e.gAt 8)[14] <<< 0)) = _
  rw [BitVec.shiftLeft_zero,e.g8_17,e.g8_14]
  rfl

theorem or9 (h : Front C e 9 s) : ∃ t, C.Read 1 s t ∧ Front C e 10 t := by
  refine h.orr x9 (by decide) ⟨hav_9,by decide⟩ static_10 (by decide +kernel)
    enc_9 (by decide) (by decide +kernel) ?_
  change (e.gAt 9).setIfInBounds 16 ((e.gAt 9)[16] ||| ((e.gAt 9)[17] <<< 0)) = _
  rw [BitVec.shiftLeft_zero,e.g9_16,e.g9_17]
  rfl

theorem or10 (h : Front C e 10 s) : ∃ t, C.Read 1 s t ∧ Front C e 11 t := by
  refine h.orr x10 (by decide) ⟨hav_10,by decide⟩ static_11 (by decide +kernel)
    enc_10 (by decide) (by decide +kernel) ?_
  change (e.gAt 10).setIfInBounds 16 ((e.gAt 10)[16] ||| ((e.gAt 10)[15] <<< 0)) = _
  rw [BitVec.shiftLeft_zero,e.g10_16,e.g10_15]
  rfl

/-- The four independent reads needed on both branches. -/
structure Input (e : Ent) (s : State) : Prop where
  p0 : LineCert.LdpView (e.a + 8) e.l0 e.l1 (seeReset s)
  p1 : LineCert.LdpView (e.a + 24) e.l2 e.l3 (seeReset s)
  p2 : LineCert.LdpView (e.a + 40) e.l4 e.l5 (seeReset s)
  p6 : LineCert.LdpView (e.a + 56) e.l6 e.l7 (seeReset s)

theorem prefixRun (h : Front C e 0 s) (a : Input e s) :
    ∃ t, C.Read 11 s t ∧ Marked C (Front C e) 0 11 s t ∧ Front C e 11 t := by
  obtain ⟨_,r0,h1⟩ := ld0 h a.p0
  obtain ⟨_,r1,h2⟩ := ld1 h1 (Context.pairKeep r0 a.p1)
  have c2 := r0.append r1
  obtain ⟨_,r2,h3⟩ := ld2 h2 (Context.pairKeep c2 a.p2)
  have c3 := c2.append r2
  obtain ⟨_,r3,h4⟩ := or3 h3
  have c4 := c3.append r3
  obtain ⟨_,r4,h5⟩ := or4 h4
  have c5 := c4.append r4
  obtain ⟨_,r5,h6⟩ := or5 h5
  have c6 := c5.append r5
  obtain ⟨_,r6,h7⟩ := ld6 h6 (Context.pairKeep c6 a.p6)
  have c7 := c6.append r6
  obtain ⟨_,r7,h8⟩ := or7 h7
  have c8 := c7.append r7
  obtain ⟨_,r8,h9⟩ := or8 h8
  have c9 := c8.append r8
  obtain ⟨_,r9,h10⟩ := or9 h9
  have c10 := c9.append r9
  obtain ⟨_,r10,h11⟩ := or10 h10
  have c11 := c10.append r10
  exact ⟨_,c11,Marked.one (I := Front C e) (i := 0) r0 h
    |>.push r1 h1 |>.push r2 h2 |>.push r3 h3 |>.push r4 h4 |>.push r5 h5
    |>.push r6 h6 |>.push r7 h7 |>.push r8 h8 |>.push r9 h9 |>.push r10 h10,h11⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
