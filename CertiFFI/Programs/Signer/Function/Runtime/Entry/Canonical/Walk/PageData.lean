/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.ToFree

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

theorem viewRead {m : VA → Option (BitVec 8)} {b : VA} {n : Nat} {v : BitVec n}
    (view : View s m) (low : b.toNat + n/8 ≤ 2^55) (data : BytesAt m b v) :
    BytesAt (userMem s) b v := by
  intro i hi
  have rd := view _ (lowAdd low i hi)
  rw [el0ReadByte_seeReset] at rd
  exact rd.trans (data i hi)

theorem Allocated.used (h : Allocated xi a u t) (w : Warm a r e s) :
    BytesAt (userMem t) (a.pg + 16#64) (a.used + 1#32) := by
  have g := geometry w w.low.1
  have pg := g.page
  have bl := g.block
  have bp := g.bp
  refine viewRead h.post.2.1 (by rw [BitVec.toNat_add,BitVec.toNat_ofNat];omega) ?_
  simp only [Alloc.Ent.viewAt,Alloc.Ent.stepV,allocArgs]
  refine writeMiss (writeHit _ (by decide)) ?_ ?_ ?_
  all_goals simp only [Apart,BitVec.toNat_add,BitVec.toNat_ofNat] at bp ⊢;omega

theorem Allocated.head (h : Allocated xi a u t) (w : Warm a r e s) :
    BytesAt (userMem t) (a.pg + 24#64) a.freed := by
  have g := geometry w w.low.1
  have sp : (mainArgs r e s).sp = e.sp0 := xi.entry.2
  have st := h.entry.sp.trans (congrArg (· - 64#64) sp)
  have fp : (allocArgs r a u).fp = e.sp0 - 96#64 := by
    change u.regs.SP_EL0 - 32#64 = _
    rw [st,BitVec.sub_sub];rfl
  have pg := g.page
  have bl := g.block
  have bp := g.bp
  have tls := g.tls
  have tp := g.tp
  have sl := g.sp
  have sep := g.spg
  have bound : (a.pg + 24#64).toNat + 8 ≤ 2^55 := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat];omega
  have data := stackRead (m := mainArgs r e s) (by rwa [sp]) h.prefixRun.frame w.freed bound
    (by rw [sp];simp only [Apart,BitVec.toNat_add,BitVec.toNat_ofNat] at sep ⊢;omega)
  refine viewRead h.post.2.1 bound ?_
  simp only [Alloc.Ent.viewAt,Alloc.Ent.stepV,fp]
  simp only [allocArgs]
  refine writeMiss (writeMiss (writeMiss (writeMiss (writeMiss (writeMiss (writeMiss (data) ?_ bound ?_) ?_ bound ?_) ?_ bound ?_) ?_ bound ?_) ?_ bound ?_) ?_ bound ?_) ?_ bound ?_
  all_goals simp only [Apart,BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at bp tp sep ⊢;omega

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
