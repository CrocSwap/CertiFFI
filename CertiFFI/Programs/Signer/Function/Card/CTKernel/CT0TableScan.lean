/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0TableEdges

@[expose] public noncomputable section
attribute [local instance] CertiFFI.Programs.Signer.Function.Card.CTKernel.Load.signed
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

open CT0Plan
open IsaWitness.Release.Export.FormInventory (fullInventory)

/-- Exact single-run ABI needed at the child boundary. No child result
or condition bit must be public. -/
structure Scan (E : Env) (c : Context) (P : State → Prop) (b : Public) : Prop where
  im : Image E c
  base : c.base = Shared.base
  initial : ∀ s, P s → Start E c b s
  bl : E.code (c.pc listing 21) (words 21)
  target : ∃ w, E.code (calleePC c) w
  saved : ∀ i, i < 15 → ∀ s t, reached P (start i+7) s → Region.At E (calleePC c) s →
    ChildStart c b i s → Trace 75 s t →
    Region.At E (c.pc listing 22) t ∧ t.regs.SP_EL0 = s.regs.SP_EL0 ∧
      t.regs.gpr[21] = s.regs.gpr[21] ∧ t.regs.gpr[22] = s.regs.gpr[22]

namespace Scan
variable (x : Scan E c P b) {i : Nat}

include x

theorem callRun (h : Boundary E c P b i (start i) 15)
    {s : State} (hs : reached P (start i+6) s) :
    Region.At E (c.pc listing 21) s ∧
      ∃ t, Trace 1 s t ∧ Region.At E (calleePC c) t ∧ ChildStart c b i t := by
  obtain ⟨pc,_,_,args⟩ := (setupSegment x.im h).post (j := 6) (by decide) (by decide) hs
  exact ⟨pc,invoke x.im x.base x.bl x.target pc (args rfl)⟩

theorem childAt (h : Boundary E c P b i (start i) 15)
    {t : State} (ht : reached P (start i+7) t) :
    Region.At E (calleePC c) t ∧ ChildStart c b i t := by
  obtain ⟨s,hs,step⟩ := cut (a := start i+6) (n := 1) ht
  obtain ⟨u,r,hu⟩ := (x.callRun h hs).2
  rwa [unique step r]

theorem returnAt (hi : i < 15) (h : Boundary E c P b i (start i) 15) :
    Boundary E c P b i (resume i) 22 := by
  intro t ht
  obtain ⟨s,hs,r⟩ := cut (a := start i+7) (n := 75) ht
  obtain ⟨pc,st⟩ := x.childAt h hs
  obtain ⟨atT,sp,row,num⟩ := x.saved i hi s t hs pc st r
  exact ⟨atT,sp.trans st.sp,row.trans st.row,num.trans st.counter⟩

theorem branchAt (hi : i < 15) (h : Boundary E c P b i (start i) 15)
    {s : State} (hs : reached P (resume i+3) s) :
    Region.At E (c.pc listing 25) s ∧ flagsMatch (some (cmp i)) s ∧
      ∃ t, Trace 1 s t ∧ Region.At E (c.pc listing (successor i)) t ∧ Cursor b (i+1) t := by
  have update := updateSegment x.im (x.returnAt hi h)
  obtain ⟨pc,_,out⟩ := update.post (j := 3) (by decide) (by decide) hs
  obtain ⟨cur,fl⟩ := out rfl
  exact ⟨pc,fl,branch x.im hi pc cur fl⟩

theorem advance (hi : i < 15) (h : Boundary E c P b i (start i) 15) :
    Boundary E c P b (i+1) (start (i+1)) (successor i) := by
  intro t ht
  rw [show start (i+1) = resume i+3+1 by unfold resume start; omega] at ht
  obtain ⟨s,hs,step⟩ := cut (a := resume i+3) (n := 1) ht
  obtain ⟨u,r,hu⟩ := (x.branchAt hi h hs).2.2
  rwa [unique step r]

theorem row (i : Nat) (hi : i < 15) : Boundary E c P b i (start i) 15 := by
  induction i with
  | zero =>
    intro s hs
    obtain ⟨pc,_,_,_,post⟩ := (initSegment x.im x.initial).post
      (j := 15) (by decide) (by decide) (s := s) hs
    exact ⟨pc,post rfl⟩
  | succ i ih =>
    have step := x.advance (i := i) (by omega) (ih (by omega))
    rwa [successor,ite_eq_left hi] at step

theorem exitAt : Boundary E c P b 15 1305 26 :=
  x.advance (i := 14) (by decide) (x.row 14 (by decide))

end Scan
end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Table
end
