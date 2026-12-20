/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Modulus
public import CertiFFI.Card.Rules.Release.Export.SeeResetView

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

open CertiFFI.Card.OS.Standard (abiView_readable_of_mem userMap_perms)
open CertiFFI.Card.Rules.Std.UserView.Abi (CodeAt)
abbrev ComparatorCode (r : LaunchRecord) (z : State) :=
  Step.CodeImg (seeReset z) (r.base + ltbOff) 140 (fun j => codeBytes.getD j 0)

theorem codeView (code : ComparatorCode r z) : CertiFFI.Card.Rules.Std.UserView.Abi.CodeAt (abiView (userSide z)) r.base ltbImg := by
  refine ⟨codeBytes_length,?_⟩
  intro j hj
  change j < codeBytes.length at hj
  have cap : j < 140 := by rw [codeBytes_length] at hj;exact hj
  obtain ⟨rd,ft,_⟩ := code j cap
  dsimp only at rd
  rw [el0ReadByte_seeReset,show codeBytes.getD j 0 = codeBytes[j] by
    simp [List.getD,List.getElem?_eq_getElem hj];rfl] at rd
  rw [SeeResetView.el0FetchPA?_seeReset] at ft
  let v := r.base + ltbOff + BitVec.ofNat 64 j
  have ha : ((abiView (userSide z)).mem v).isSome := Option.isSome_iff_exists.mpr ⟨_,rd⟩
  have ok := abiView_readable_of_mem z v ha
  simp only [abiView,userSide,Option.any_eq_true] at ok
  obtain ⟨m,hm,_⟩ := ok
  refine ⟨rd,?_⟩
  change (userMap z v).any (fun a => a.perms.exec) = true
  rw [hm]; exact (userMap_perms z v m hm).2.trans ft

theorem comparatorSys {C : Context} {n : Nat} {d : SegB.Ent}
    (h : AtCompare xi d z) (w : Warm a r e s) (run : C.Run (reserve a e) n s z)
    (code : ComparatorCode r z) :
    CardEntryS (r.base + ltbOff) a.blk (object r) z := by
  have sys := systemAtCall xi.system.1.1 xi.quiet run.agree h.cur h.enc
  refine ⟨h.cur.sep,fun i hi _ => operandLeaves w run (by simp [IscRt.stores]) i hi,
    fun i hi _ => operandLeaves w run (List.mem_append_right _ objectMem) i hi,?_,
    sys.host,sys.chip,sys.os,sys.run,sys.cfgScope,sys.emu,sys.user,sys.cfg0,sys.btypeNext,
    sys.feat,sys.featOff,sys.tlb,sys.a64⟩
  intro j hj
  exact (code (4*j) (by omega)).2.2

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
