/- SPDX-License-Identifier: Apache-2.0 -/
module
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

private theorem bytes (v : View) (p : VA) (n : Nat)
    (h : ∀ i < n, (v.mem (plus p i)).isSome) :
    ∃ r, IsaWitness.Std.UserView.Abi.readLE v p n = some r := by
  induction n generalizing p with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    have h0 : (v.mem p).isSome := by simpa [IsaWitness.Std.UserView.Abi.addr] using h 0 (by omega)
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp h0
    obtain ⟨r,hr⟩ := ih (plus p 1) (fun i hi => by rw [addr_addr]; exact h _ (by omega))
    exact ⟨b.toNat + 256 * r,by simp [IsaWitness.Std.UserView.Abi.readLE,hb,hr]⟩

theorem limbs (s : State) (p : VA)
    (h : ∀ i < 32, (userMem s (p + 8 + BitVec.ofNat 64 i)).isSome) :
    ∃ a b c d : VA, ∀ i < 4, WordAt s (plus p (8 + 8 * i)) ([a,b,c,d].getD i 0) := by
  have one (i : Nat) (hi : i < 4) : ∃ w, WordAt s (plus p (8 + 8 * i)) w := by
    obtain ⟨r,hr⟩ := bytes (abiView (userSide s)) (plus p (8 + 8 * i)) 8 (by
      intro j hj
      rw [addr_addr,Nat.add_assoc,addr_eq]
      exact h _ (by omega))
    exact ⟨BitVec.ofNat 64 r,by unfold WordAt read64; rw [hr]; rfl⟩
  obtain ⟨a,ha⟩ := one 0 (by decide)
  obtain ⟨b,hb⟩ := one 1 (by decide)
  obtain ⟨c,hc⟩ := one 2 (by decide)
  obtain ⟨d,hd⟩ := one 3 (by decide)
  refine ⟨a,b,c,d,?_⟩
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl|rfl|rfl|rfl
  · exact ha
  · exact hb
  · exact hc
  · exact hd

theorem sealChain (s : State) (x y z : VA)
    (fp : s.regs.gpr[29] = x) (xy : WordAt s x y) (yz : WordAt s y z)
    (endMark : WordAt s (plus z 8) (addr record Facts.sealOff)) :
    Sealed record.base Facts.sealOff (userSide s) := by
  refine ⟨[x,y,z],congrArg some fp.symm,?_,z,rfl,endMark⟩
  intro i a b ha hb
  have lt := (List.getElem?_eq_some_iff.mp hb).choose
  simp only [List.length_cons,List.length_nil] at lt
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl|rfl <;> simp at ha hb <;> subst a b
  · exact xy
  · exact yz

end CertiFFI.Programs.Signer.Runtime.Seal.Evidence.Join
end
