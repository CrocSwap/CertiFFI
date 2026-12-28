/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.Cursor
public import CertiFFI.Programs.Signer.Function.Card.LessThanBit.EntryTransferFramed
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Arch.First
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Evidence.Join
public import CertiFFI.Programs.Signer.Function.Runtime.Link.ExercisePath
public section
namespace CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
open ProgramWitness ArchWitness OSWitness.Standard OSWitness.Linux OSWitness.Contract OSWitness.Machine
open OSWitness.Standard.SealHardware OSWitness.Standard.V1ProcessFrame OSWitness.Deploy
open CertiFFI.Card.OS.Standard.Call IsaWitness.Std OSWitness.Linux.SealK
open CertiFFI.Programs.Signer.Function.Card.LessThanBit LinkConsumers
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
open IsaWitness.Std.UserView.Abi (View read64)
open CertiFFI.Card.OS.Standard (abiView)
local notation "plus" => IsaWitness.Std.UserView.Abi.addr
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.OS.Standard IsaWitness.Std.Cycle
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk

@[expose] def comparatorImage : IsaWitness.Std.UserView.Abi.Image := ⟨Facts.lessThanBitOff,140,codeBytes⟩

private theorem walked {s t : State} (path : Walks s t) (v : VA)
    (h : (Translate.el0FetchPA? s v).isSome) :
    (Translate.el0FetchPA? t v).isSome := by
  induction path with
  | refl => exact h
  | snoc _ hop ih => exact IsaWitness.Release.Export.SvebCycleTaken.fetchPA_of_taken hop.1 hop.2 ih

theorem textAt {s : State} (path : Walks (seeReset state) (seeReset s))
    (mem : ∀ i (hi : i < codeBytes.length),
      userMem s (addr record Facts.lessThanBitOff + BitVec.ofNat 64 i) = some codeBytes[i]) :
    IsaWitness.Std.UserView.Abi.CodeAt (abiView (userSide s)) record.base comparatorImage := by
  refine ⟨codeBytes_length,?_⟩
  have pages : ∀ i : Fin 140, pageClass (page (addr record Facts.lessThanBitOff +
      BitVec.ofNat 64 i.val)) = some (false,true) := by decide +kernel
  intro i hi
  change i < codeBytes.length at hi
  have li : i < 140 := by rw [codeBytes_length] at hi; exact hi
  refine ⟨mem i hi,?_⟩
  let v := addr record Facts.lessThanBitOff + BitVec.ofNat 64 i
  have ha : ((abiView (userSide s)).mem v).isSome := Option.isSome_iff_exists.mpr ⟨_,mem i hi⟩
  have rd := abiView_readable_of_mem s v ha
  simp only [abiView,userSide,Option.any_eq_true] at rd
  obtain ⟨m,hm,_⟩ := rd
  have old : (Translate.el0FetchPA? (seeReset state) v).isSome :=
    (codeImage (p := addr record Facts.lessThanBitOff) (n := 140)
      (fun j hj => pages ⟨j,hj⟩) i li).2.1
  have ft := walked path v old
  rw [EntryTransfer.fetch_reset] at ft
  change (userMap s v).any (fun a => a.perms.exec) = true
  rw [hm]; exact (userMap_perms s v m hm).2.trans ft

end CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
end
