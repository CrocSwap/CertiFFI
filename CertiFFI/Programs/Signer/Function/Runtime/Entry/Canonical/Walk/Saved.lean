/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.SavedApart
public import CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical.Main.Stack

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

variable {v : State}
def tailArgs (r : LaunchRecord) (e : IscE Scalar) (s v : State) : Tail.Ent :=
  ⟨v.regs.gpr,s.regs.gpr,e.sp0 - 64#64,userMem v,r.base⟩

structure Freed (xi : XI r e k s) (a : IscRt) (u t z y f v : State) : Prop where
  cmp : Compared xi a u t z y
  rc : (caller xi).Read 6 y f
  entry : AtFree xi a y f
  call : (caller xi).Run (freeArgs r a f).foot 30 f v
  cur : (caller xi).At 42 v
  post : Callees.freePost r (freeArgs r a f) k f v

theorem Freed.run (h : Freed xi a u t z y f v) (w : Warm a r e s) :
    (caller xi).Run (reserve a e) 132 s v :=
  ((h.cmp.run w).append (widenRead h.rc)).append (widen h.call (fun _ => freeStores h.entry.obj))

theorem Freed.slot (h : Freed xi a u t z y f v) (w : Warm a r e s)
    (d n : Nat) (size : n = 8 ∨ n = 16) (fit : d + n ≤ 64) (al : d % 16 = 0)
    (val : BitVec (n*8))
    (data : BytesAt ((mainArgs r e s).viewAt 23) (e.sp0 - 64#64 + BitVec.ofNat 64 d) val) :
    ReadSite v (e.sp0 - 64#64 + BitVec.ofNat 64 d) n val := by
  have g := geometry w w.low.1
  have sp : (mainArgs r e s).sp = e.sp0 := xi.entry.2
  have st := h.cmp.alloc.entry.sp.trans (congrArg (· - 64#64) sp)
  have lo := g.sp
  have low : (e.sp0 - 64#64 + BitVec.ofNat 64 d).toNat + n ≤ 2^55 := by
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat];omega
  have inU := viewRead h.cmp.alloc.entry.mem (by simpa using low : _ + n*8/8 ≤ 2^55) data
  have inT : BytesAt (blockArgs r t).V (e.sp0 - 64#64 + BitVec.ofNat 64 d) val := by
    intro j hj
    have l := lowBit (lowAdd g.below (d+j) (by omega))
    have eq := h.cmp.alloc.call.frame _ l (allocApart w st _ (by omega))
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at eq
    exact eq.trans (inU j hj)
  have sep := g.sb
  have inF := viewRead (h.cmp.entry.view.read (h.cmp.call.append h.rc))
    (by simpa using low : _ + n*8/8 ≤ 2^55)
    (blockFrame inT (h.cmp.alloc.space w).low (by simpa using low) (by
      rw [h.cmp.alloc.block]
      simp only [Apart,BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat] at sep ⊢
      omega))
  refine ⟨?_,?_,low,?_⟩
  · intro j hj
    have l := lowBit (lowAdd g.below (d+j) (by omega))
    have eq := h.call.frame _ l (freeApart w h.entry.obj _ (by omega))
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at eq
    exact eq.trans (inF j hj)
  · intro j hj
    have mem : (e.sp0 - 8256#64,8256) ∈ a.stores e.sp0 ++ a.words r e.pa :=
      by simp [IscRt.stores,iscDepth]
    have norm := w.normal _ mem (8192 + (d + j)) (by change _ < 8256; omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc,show e.sp0 - 8256#64 + BitVec.ofNat 64 8192 =
      e.sp0 - 64#64 by simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl,
      BitVec.ofNat_add,← BitVec.add_assoc] at norm
    exact (h.run w).walk (fun x => IsaWitness.Release.Export.ReadReadyView.NormalLeaf x _)
      (fun h hop => SvebLeafFlags.normalLeaf_of_taken hop.1 hop.2 h) norm
  · have align : e.sp0.toNat % 16 = 0 := by rw [← sp]; exact xi.entry.1.spAlign
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    rcases size with rfl|rfl <;> omega

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
