/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.ComparatorCode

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

open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary
open CertiFFI.Programs.Signer.Function.Card.IsCanonical
open KitMem
variable {r : LaunchRecord} {a : IscRt} {e : IscE Scalar} {s t : State}

open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open CertiFFI.Programs.Signer.Function.Card.PublicInverseLoop
open CertiFFI.Programs.Signer.Spec.Secp256k1.Words (scalarModulus)
open CertiFFI.Card.OS.Standard (abiView)
open IsaWitness.Std.UserView.Abi (read64 addr)
variable {k : LinuxK} {xi : XI r e k s} {z u : State}

theorem packed (h : Allocated xi a u t) (w : Warm a r e s)
    (c : AtCompare xi (blockArgs r t) z) :
    Four z a.blk (mainArgs r e s).p0 (mainArgs r e s).p1
      (mainArgs r e s).p2 (mainArgs r e s).p3 := by
  have p := payload c.view (h.space w).low
  rw [h.block] at p
  obtain ⟨_,_,x,y,m,n,_⟩ := h.entry.live
  have saved := h.post.2.2.1.abi.1
  change Four z a.blk t.regs.gpr[20] t.regs.gpr[21] t.regs.gpr[22] t.regs.gpr[23] at p
  rwa [saved 20 (by decide) (by decide),saved 21 (by decide) (by decide),
    saved 22 (by decide) (by decide),saved 23 (by decide) (by decide),x,y,m,n] at p

theorem AtCompare.live {d : SegB.Ent} (h : AtCompare xi d z) :
    z.regs.gpr[0] = d.blk ∧ z.regs.gpr[1] = d.nv ∧ z.regs.gpr[19] = d.blk ∧
    z.regs.gpr[30] = (caller xi).pc 36 := by
  simp [h.g,d.g9_0,d.g9_1,d.g9_19,SegB.Ent.blk]

theorem compareLink (xi : XI r e k s) :
    ¬ SvebM1b.InLine (r.base + ltbOff) 35 ((caller xi).pc 36) := by
  rintro ⟨j,hj,eq⟩
  change r.base + isCanonicalOff + 144#64 = _ at eq
  rw [BitVec.add_assoc,BitVec.add_assoc,BitVec.add_comm r.base,BitVec.add_comm r.base] at eq
  have d := congrArg (fun x => x - r.base) eq
  simp only [BitVec.add_sub_cancel] at d
  have he := congrArg BitVec.toNat d
  have gap : ltbOff.toNat + 140 < isCanonicalOff.toNat := by decide
  have low : isCanonicalOff.toNat + 144 < 2^55 := by decide
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at he
  omega

abbrev compareSpec (r : LaunchRecord) (a : IscRt) (m : Main.Ent) :=
  Comparator.summary r.base ltbImg a.blk (object r) m.p0 m.p1 m.p2 m.p3
    scalarModulus.w0.toBitVec scalarModulus.w1.toBitVec
    scalarModulus.w2.toBitVec scalarModulus.w3.toBitVec

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
