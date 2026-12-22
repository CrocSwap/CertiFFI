/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0TableScan
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0TableExit

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Table
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Programs.Signer.Function.CTKernel Gen CtTableSelect CtTableSelectBlocks EC
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open CT0Route CT0KernelEnv
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 1800000

variable {c : Context} {E : Env} {P : State → Prop} {b : Public}

open CT0Plan CT0LabelPlan CtTableSelectRoute
open IsaWitness.Release.Export.FormInventory (fullInventory)

structure Inputs (E : Env) (c : Context) (P : State → Prop) (b : Public) : Prop
    extends Scan E c P b where
  access : Access E c P
  exit : ∀ s, reached P 1305 s → ExitAccess E c s
  back : ∃ w, E.code c.ret w

namespace Inputs
variable (x : Inputs E c P b)
include x

theorem finish : Segment E c P 1305 26 15 (fun j t => j = 4 → t.regs.gpr[30] = c.ret) :=
  exitSegment x.im (x.access.code 40 (by decide)) x.back x.exit (fun s hs => (x.exitAt s hs).1)

theorem recover : Recovery c b P := by
  have init := initSegment x.im x.initial
  constructor
  · exact fun s hs => (init.post (j := 4) (by decide) (by decide) (s := s) hs).2.1 rfl
  · exact fun s hs => (init.post (j := 5) (by decide) (by decide) (s := s) hs).2.2.1 rfl
  · exact fun s hs => (init.post (j := 8) (by decide) (by decide) (s := s) hs).2.2.2.1 rfl
  · intro i hi s hs
    exact ((setupSegment x.im (x.row i hi)).post (j := 2) (by decide) (by decide) hs).2.1 rfl
  · intro i hi s hs
    exact ((setupSegment x.im (x.row i hi)).post (j := 3) (by decide) (by decide) hs).2.2.1 rfl
  · intro i hi s hs
    have up := updateSegment x.im (x.returnAt hi (x.row i hi))
    exact (up.post (j := 2) (by decide) (by decide) hs).2.1 rfl
  · exact fun s hs => (x.finish.post (j := 4) (by decide) (by decide) (s := s) hs).2 rfl

omit x in
private theorem cycleOne {s t : State} (h : Trace 1 s t) : UserCycle Rat fullInventory s t :=
  lastCycle (n := 0) (.zero _) h

theorem control : Control E c P := by
  constructor
  · intro a k y n pos s hs
    cases pos with
    | init j hj =>
      have st := (initSegment x.im x.initial).step _ hj s
      simpa only [Nat.zero_add] using st
        (by simpa only [Nat.zero_add] using hs)
    | setup i j hi hj => exact (setupSegment x.im (x.row i hi)).step j hj s hs
    | invoke i hi =>
      obtain ⟨pc,t,r,_⟩ := x.callRun (x.row i hi) hs
      exact ⟨pc,t,cycleOne r⟩
    | update i j hi hj =>
      exact (updateSegment x.im (x.returnAt hi (x.row i hi))).step j hj s hs
    | branch i hi =>
      obtain ⟨pc,_,t,r,_⟩ := x.branchAt hi (x.row i hi) hs
      exact ⟨pc,t,cycleOne r⟩
    | finish j hj => exact x.finish.step j hj s hs
  · intro i hi s t hs ht
    obtain ⟨n,z,cy,v⟩ := (x.branchAt hi (x.row i hi) hs).2.1
    obtain ⟨n',z',cy',v'⟩ := (x.branchAt hi (x.row i hi) ht).2.1
    unfold CT0Decode.flags
    rw [n,z,cy,v,n',z',cy',v']
  · exact fun i hi _ hs => (x.childAt (x.row i hi) hs).1.1
  · exact fun s hs => (x.finish.post (j := 15) (by decide) (by decide) (s := s) hs).1.1

/-- A single entry predicate covers every table digit. The only imported
child is the affine conditional move at the fifteen indexed BL visits. -/
def tableSelect [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    (events : CT0Decode.Events) (children : Children c P) :
    CT0Assembly.Certified c listing (labels.point (reached P) 0 0)
      (labels.point (reached P) 1320 count) 1320 :=
  cert x.base x.control x.access x.recover events children

end Inputs
end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Table
end
