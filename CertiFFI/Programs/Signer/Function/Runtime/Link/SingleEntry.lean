/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Link.ExercisePath
open IsaWitness.Std.UserView.Abi (Image)
public section
namespace CertiFFI.Programs.Signer.Runtime.Seal.Paths.Generated
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux OSWitness.Standard
open OSWitness.Standard.SealStep OSWitness.Deploy.MemLink
open IsaWitness.Std IsaWitness.Std.MemModel.Bridge
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open CertiFFI.Card.OS.Standard.Call
set_option autoImplicit false
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open OSWitness.Standard.V1ProcessFrame
open OSWitness.Standard.SealLink OSWitness.Standard.SealHardware
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Abi
open OSWitness.Standard.V1Join
open LinkConsumers


/-- The seal prefix never visits the comparator. After its entry, the
generated comparator never re-enters, including at the return boundary. -/
theorem singleEntry (r : LaunchRecord) (img : Image) (k : LinuxK)
    {s xs e ys z} (pre : Steps s xs e) (rest : Steps e (e :: ys) z)
    {a0 a1 a2 a3 b0 b1 b2 b3 pa pb ret}
    (ent : CardEntryU a0 a1 a2 a3 b0 b1 b2 b3 (addr r Facts.lessThanBitOff) pa pb ret r.base img (userSide e))
    (early : ∀ a ∈ xs, a.regs._PC ≠ addr r Facts.lessThanBitOff)
    (late : ∀ a ∈ ys ++ [z], a.regs._PC ≠ addr r Facts.lessThanBitOff)
    (quiet : LinuxQuiet (r.tidOf r.main) (SignerFootprint r) k (userSide e))
    (isolated : RseqCsIsolated (r.tidOf r.main) k)
    (ready : ∀ a ∈ e :: ys ++ [z], CardEntryS (addr r Facts.lessThanBitOff) pa pb a ∧
      ResidentX (addr r Facts.lessThanBitOff) pa pb a) :
    BodyAt r img s (edges r.main z (xs ++ e :: ys)) (List.replicate ((xs ++ e :: ys).length+1) k) := by
  apply body r img k (pre.append rest)
  intro i a _ _ _ _ _ _ _ _ pa' pb' _ ha el other _
  have pc : a.regs._PC = addr r Facts.lessThanBitOff := (IsaWitness.Release.Export.SvebAbiView.abiView_pc a el).symm.trans other.pc
  rw [List.append_assoc] at ha
  have lo : xs.length ≤ i := by
    apply Nat.le_of_not_gt; intro lt
    rw [List.getElem?_append_left lt] at ha
    exact early a (List.mem_of_getElem? ha) pc
  rw [List.getElem?_append_right lo,List.cons_append] at ha
  have eq : i = xs.length ∧ a = e := by
    cases d : i - xs.length with
    | zero =>
      rw [d] at ha
      exact ⟨by omega,(Option.some.inj ha).symm⟩
    | succ j =>
      rw [d,List.getElem?_cons_succ] at ha
      exact (late a (List.mem_of_getElem? ha) pc).elim
  obtain ⟨eqi,eqa⟩ := eq
  subst i a
  have ea := other.x0.symm.trans ent.x0
  have eb := other.x1.symm.trans ent.x1
  subst pa' pb'
  refine ⟨⟨quiet,isolated⟩,?_⟩
  intro j t hj ht _ _
  rw [List.append_assoc,List.getElem?_append_right hj] at ht
  exact ready t (List.mem_of_getElem? ht)

end CertiFFI.Programs.Signer.Runtime.Seal.Paths.Generated
end
