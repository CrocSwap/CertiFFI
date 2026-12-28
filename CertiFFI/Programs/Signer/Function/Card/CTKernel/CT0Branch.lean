/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0RecordedVisit

/-! Public branch inputs at a dynamic visit. The recorded prefix must end
immediately before the test, including all earlier iterations and calls. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Branch
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Entry CertiFFI.Card.Rules.Release.Export
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms OSWitness.Machine OSWitness.Linux
open CT0Decode CT0LabelPlan CT0KernelEnv
set_option autoImplicit false

variable {I : State → Prop} {n : Nat} {s t : State} {fl : BitVec 4}

/-- Each entry may have its own placement. The postcondition and elapsed
cycle count must be shared across all entries in the comparison. -/
def Prefix (I : State → Prop) (n : Nat) (Q : State → Prop) : Prop :=
  ∀ a, I a → ∃ (plan : AccessPlan) (E : Env) (P : VA → Prop) (b : State),
    Recorded plan E P n a b ∧ Q b

theorem Prefix.atVisit {Q : State → Prop} (runs : Prefix I n Q) (kernel : LinuxK)
    (hs : reached I n s) : Q s := by
  obtain ⟨a,init,tr⟩ := hs
  obtain ⟨_,_,_,b,log,hb⟩ := runs a init
  rw [CT0Recorded.reachedEnd kernel log tr]
  exact hb

theorem sameFlags (hs : flagsMatch (some fl) s) (ht : flagsMatch (some fl) t) :
    flags s.regs = flags t.regs := by
  obtain ⟨a,b,c,d⟩ := hs
  obtain ⟨a',b',c',d'⟩ := ht
  unfold flags
  rw [a,b,c,d,a',b',c',d']

theorem fixed (L : Labels) (site : Nat)
    (matchAt : ∀ u, reached I n u → flagsMatch (some fl) u)
    (hs : reached I n s) : Fixed (L.point (reached I) n site) s :=
  ⟨⟨s,hs⟩,fun t ht => sameFlags (matchAt s hs) (matchAt t ht)⟩

theorem Prefix.fixedAt (runs : Prefix I n (flagsMatch (some fl))) (kernel : LinuxK)
    (L : Labels) (site : Nat) (hs : reached I n s) : Fixed (L.point (reached I) n site) s :=
  fixed L site (fun _ => runs.atVisit kernel) hs

def nzcv32 (sub : Bool) (x : AddSubImm.Fields) (arg : BitVec 32) :=
  (ArmFull.Functions.AddWithCarry arg
    (AddSubImm.opnd2 sub (AddSubImm.immOf32 x.imm12 x.sh)) (AddSubImm.cin sub)).2

def nzcv64 (sub : Bool) (x : AddSubImm.Fields) (arg : BitVec 64) :=
  (ArmFull.Functions.AddWithCarry arg
    (AddSubImm.opnd2 sub (AddSubImm.immOf x.imm12 x.sh)) (AddSubImm.cin sub)).2

theorem match32 {sub : Bool} {x : AddSubImm.Fields} {u : IsaWitness.Std.UserView.UserRegs} {arg : BitVec 32}
    (sf : x.sf ≠ 1#1) (input : (IsaWitness.Release.Export.KitL1.op64U x.Rn u).setWidth 32 = arg)
    (snap : flagsMatch (some (IsaWitness.Release.Export.KitL1.addSubImmU sub x u).2) s) :
    flagsMatch (some (nzcv32 sub x arg)) s := by
  rw [IsaWitness.Release.Export.KitL1.addSubImmU,ite_eq_right sf,input] at snap
  exact snap

theorem match64 {sub : Bool} {x : AddSubImm.Fields} {u : IsaWitness.Std.UserView.UserRegs} {arg : BitVec 64}
    (sf : x.sf = 1#1) (input : IsaWitness.Release.Export.KitL1.op64U x.Rn u = arg)
    (snap : flagsMatch (some (IsaWitness.Release.Export.KitL1.addSubImmU sub x u).2) s) :
    flagsMatch (some (nzcv64 sub x arg)) s := by
  rw [IsaWitness.Release.Export.KitL1.addSubImmU,ite_eq_left sf,input] at snap
  exact snap

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Branch
end
