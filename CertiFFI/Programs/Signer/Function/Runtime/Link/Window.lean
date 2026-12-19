/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Link.GeneratedBody
public section
namespace CertiFFI.Programs.Signer.Runtime.Seal.Paths.Generated
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux OSWitness.Standard
open OSWitness.Standard.SealStep OSWitness.Deploy.MemLink
open IsaWitness.Std IsaWitness.Std.MemModel.Bridge
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open CertiFFI.Card.OS.Standard.Call
set_option autoImplicit false
attribute [local instance] D2049.RatCarrier.ratReal D2049.RatCarrier.ratLaws
open CertiFFI.Programs.Signer.Function.Card.LessThanBit
open OSWitness.Standard.V1ProcessFrame
open OSWitness.Standard.SealLink OSWitness.Standard.SealHardware
open IsaWitness.Std.UserView CertiFFI.Card.Rules.Std.UserView.Abi
open CertiFFI.Card.OS.Standard.V1Join

theorem userAll {s xs u} (el : s.regs.PSTATE.EL = 0#2) (p : Steps s xs u) :
    ∀ a ∈ xs ++ [u], a.regs.PSTATE.EL = 0#2 := by
  induction p with
  | nil => simpa using el
  | cons _ h _ _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact el
    · exact ih h a hmem

theorem postAll (n : Nat) {s xs u} (p : Steps s xs u) :
    ∀ a ∈ threadStates (edges n u xs) n, a.regs.PSTATE.EL = 0#2 := by
  induction p with
  | nil => simp [edges,threadStates]
  | cons _ el _ tail ih =>
    rw [edges,head tail]
    intro a ha
    simp [threadStates,action] at ha
    rcases ha with rfl | ⟨st,h,hpost⟩
    · exact el
    · exact ih a (by simp [threadStates]; exact ⟨st,h,hpost⟩)

theorem noBlock (r : LaunchRecord) (D : DeploymentConstraints r.os) (k : LinuxK)
    {s xs u} (p : Steps s xs u) (v : List LinuxK) (i : Nat) :
    let seq := edges r.main u xs
    NoBlockAt r.os Rat D (r.tidOf r.main) (runOf r.vvar r.vdso r.fa r.main s seq k)
      r.main (threadStates seq r.main) v i := by
  intro seq a b ka kb _ hb _ _ blocked
  obtain ⟨kp,c,t,_,step,_,rfl⟩ := blocked
  exact step.2.2 (postAll r.main p b (List.mem_of_getElem? hb))

theorem noStop (r : LaunchRecord) (k : LinuxK) {s xs u i j t ret}
    (el : s.regs.PSTATE.EL = 0#2) (p : Steps s xs u)
    (w : InWindowS r.main s (edges r.main u xs) i ret t) (le : i ≤ j) (lt : j < t)
    (v : List LinuxK) (extra : LinuxK → State → Prop) :
    let seq := edges r.main u xs
    NoStopAt (O := r.os) (fun m a => (a.regs._PC = ret ∧ extra m a) ∨ a.regs.PSTATE.EL ≠ 0#2)
      (runOf r.vvar r.vdso r.fa r.main s seq k) r.main (threadStates seq r.main) v j := by
  dsimp only
  intro a m ha _ stop
  rw [prev r] at ha
  have user := userAll el p a (List.mem_of_getElem? ((atView _ p).mp ha))
  exact stop.elim (fun h => w.2 j a le lt ha ⟨user,h.1⟩) (fun h => h user)

end CertiFFI.Programs.Signer.Runtime.Seal.Paths.Generated
end
