/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.PageData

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
variable {y f : State}

theorem blockFrame {d : SegB.Ent} {b : VA} {n : Nat} {v : BitVec n}
    (val : BytesAt d.V b v) (low : d.blk.toNat + 40 ≤ 2^55) (lo : b.toNat + n/8 ≤ 2^55)
    (apart : Apart (d.blk,40) (b,n/8)) :
    BytesAt (d.viewAt 9) b v := by
  simp only [SegB.Ent.viewAt,SegB.Ent.stepV]
  refine writeMiss (writeMiss (writeMiss val ?_ lo ?_) ?_ lo ?_) ?_ lo ?_
  all_goals simp only [Apart,BitVec.toNat_add,BitVec.toNat_ofNat] at apart ⊢ <;> omega

theorem Compared.page (h : Compared xi a u t z y) (w : Warm a r e s)
    (rc : (caller xi).Read 6 y f) :
    BytesAt (userMem f) (a.pg + 24#64) a.freed ∧
    BytesAt (userMem f) (a.pg + 16#64) (a.used + 1#32) := by
  have view := h.entry.view.read (h.call.append rc)
  have g := geometry w w.low.1
  have sep := g.bp
  have lo := g.page
  have bl := (h.alloc.space w).low
  have data : BytesAt (blockArgs r t).V (a.pg + 24#64) a.freed := h.alloc.head w
  have cnt : BytesAt (blockArgs r t).V (a.pg + 16#64) (a.used + 1#32) := h.alloc.used w
  refine ⟨viewRead view ?_ (blockFrame data bl ?_ ?_),viewRead view ?_ (blockFrame cnt bl ?_ ?_)⟩
  all_goals (try rw [h.alloc.block])
  all_goals simp only [Apart,BitVec.toNat_add,BitVec.toNat_ofNat] at sep ⊢ <;> omega

theorem Compared.tag (h : Compared xi a u t z y) (w : Warm a r e s)
    (rc : (caller xi).Read 6 y f) :
    BytesAt (userMem f) (a.blk + 4#64) 40#32 := by
  intro i hi
  have lo := (geometry w w.low.1).block
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have low := lowBit (lowAdd lo (4 + i) (by omega))
  have eq : userMem f _ = userMem y (a.blk + BitVec.ofNat 64 (4 + i)) :=
    rc.frame _ low (fun ⟨_,bad,_⟩ => bad)
  rw [eq,h.header w _ (by omega)]
  have check : ∀ j : Fin 4, Push.Ent.le (40#32 ++ 1#32) (4 + j.val) =
      Push.Ent.le 40#32 j.val := by decide +kernel
  exact congrArg some (check ⟨i,hi⟩)

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
