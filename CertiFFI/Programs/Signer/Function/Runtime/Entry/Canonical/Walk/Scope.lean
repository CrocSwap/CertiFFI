/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Advance
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Code
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.MemFields
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.GAt
public import CertiFFI.Programs.Signer.Function.Runtime.SealWitness.Path.PairOff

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

open KitMem

/-- One context for all caller steps. The text also contains the entry
words and continuations required at the three calls. -/
structure Context where
  main : Nat
  k : LinuxK
  base : VA
  ret : VA
  code : Text
  low : base.toNat + 228 ≤ 2^55
  out : ∀ j < 228, ret ≠ base + BitVec.ofNat 64 j
  sites : ∀ j < 57, LineCert.WordStatic (word j) → code (base + BitVec.ofNat 64 (4 * j)) (word j)
  textLow : ∀ q b, code q b → ∀ i < 4, (q + BitVec.ofNat 64 i).getLsbD 55 = false

namespace Context
variable (C : Context)
def pc (i : Nat) := C.base + BitVec.ofNat 64 (4 * i)
abbrev At (i : Nat) (s : State) := Cursor C.code s (C.pc i) (word i)
abbrev Run := Chunk C.main C.k C.ret
abbrev Read := C.Run (fun _ => False)

theorem miss {i : Nat} (h : i < 57) : C.pc i ≠ C.ret :=
  Ne.symm (C.out _ (by omega))

theorem lowPC {i : Nat} (h : i < 57) : (C.pc i).getLsbD 55 = false := by
  apply SealWitness.Path.lowBit
  have hl := C.low
  rw [pc,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem next (i : Nat) : C.pc i + 4#64 = C.pc (i+1) := by
  rw [pc,pc,BitVec.add_assoc,Nat.mul_add,Nat.mul_one,BitVec.ofNat_add]

variable {C} {i j : Nat} {s t : State}

theorem readStep (cur : C.At i s) (hi : i < 57) (hj : j < 57)
    (hw : Continues (word i)) (st : LineCert.WordStatic (word j))
    (cyc : UserCycle Rat IsaWitness.Release.Export.FormInventory.fullInventory s t)
    (extra : SvebM1b.ExtraKept s.regs t.regs)
    (vec : ∀ n : Fin 32, (t.regs._Z[n]).extractLsb' 0 128 = (s.regs._Z[n]).extractLsb' 0 128)
    (hp : t.regs._PC = C.pc j)
    (frame : ∀ q : VA, q.getLsbD 55 = false → el0ReadByte? t q = el0ReadByte? (seeReset s) q) :
    C.Read 1 s t ∧ C.At j t := by
  refine Chunk.advance cur (C.miss hi) hw cyc extra vec hp
    ((C.lowPC hj).trans (C.lowPC hi).symm) (C.sites j hj st) ?_ ?_
  · exact fun q b h n hn => ⟨C.textLow q b h n hn,fun ⟨_,bad,_⟩ => bad⟩
  · intro q lo _
    rw [frame q lo,el0ReadByte_seeReset]

theorem pairKeep {a lo hi : VA} {n : Nat} (run : C.Read n s t)
    (view : LineCert.LdpView a lo hi (seeReset s)) :
    LineCert.LdpView a lo hi (seeReset t) := by
  obtain ⟨rdd,bytes,norm,bound⟩ := view
  refine ⟨run.walk _ (fun h hop => hop.rdd h) rdd,?_,?_,bound⟩
  · intro j hj
    have low : (a + BitVec.ofNat 64 j).getLsbD 55 = false := by
      apply lowBit
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [el0ReadByte_seeReset,run.frame _ low (fun ⟨_,bad,_⟩ => bad),← el0ReadByte_seeReset s]
    exact bytes j hj
  · intro j hj
    exact run.walk (fun u => IsaWitness.Release.Export.ReadReadyView.NormalLeaf u _)
      (fun h hop => SvebLeafFlags.normalLeaf_of_taken hop.1 hop.2 h) (norm j hj)

end Context
end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
