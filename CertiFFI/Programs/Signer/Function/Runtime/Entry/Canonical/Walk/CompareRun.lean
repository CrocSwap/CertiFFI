/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.ComparePre
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Static6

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

open S3RebuildCfg
theorem compareOutside (xi : XI r e k s) :
    ¬ SvebM1b.InLine (r.base + ltbOff) 35 e.ret := by
  rintro ⟨j,hj,eq⟩
  have cap : 140 ≤ Facts.lessThanBitSize := by decide
  exact xi.outside (Seal.addr r Facts.lessThanBitOff,Facts.lessThanBitSize)
    (by simp [iscCallees]) (4 * j) (by change 4 * j < Facts.lessThanBitSize; omega) eq

theorem compareRun (h : Allocated xi a u t) (w : Warm a r e s)
    (c : AtCompare xi (blockArgs r t) z) (p : (caller xi).Run (reserve a e) 10 t z) :
    ∃ y, (caller xi).Read 35 z y ∧ (caller xi).At 36 y ∧
      CalleeSummary.Returns (compareSpec r a (mainArgs r e s)) z y ∧
      ∀ P Config, ComparatorForms r.main P Config k z → Supplied r.main P Config k z y := by
  have pre := comparePre h w c p
  obtain ⟨xs,ks,os,y,path,len,inside,ret,res,fr,walk,wr,vis⟩ :=
    lessThanBitCall r.main k pre c.cur.ready.atPC c.cur.ready.el c.cur.ready.quiet
  have ag : Agree rebuildLocs (seeReset z).regs (seeReset y).regs :=
    fun l hl => fr.2.1 l (List.mem_append_left _ hl)
  have miss : ∀ x ∈ xs, ¬ CardReturned e.ret x.pre := by
    intro x hx bad
    have pos := inside x hx
    rw [bad.2] at pos
    exact compareOutside xi pos
  have ls := (systemAtCall xi.system.1.1 xi.quiet ((h.run w).append p).agree c.cur c.enc).ls64
  refine ⟨y,⟨⟨xs,⟨ks,os,path⟩,Nat.le_of_eq len,miss,wr⟩,walk,ag,fr.1.2.2,
    fr.1.2.1.2.2.2.2.2.2,ret.2.2.2.2.1⟩,?_,ret,vis⟩
  exact resume c.cur c.live.2.2.2 ((caller xi).sites 36 (by decide) static_36) ret.1
    ret.2.2.2.2.2.1 ret.2.2.2.2.2.2 ((featureEq (s := z) (t := y) ag .FEAT_LS64).trans ls)
    res walk (fun q b site j hj => fr.2.2.2 _ ((caller xi).textLow q b site j hj))

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
