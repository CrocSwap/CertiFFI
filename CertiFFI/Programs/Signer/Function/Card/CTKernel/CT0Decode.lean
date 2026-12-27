/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Cond
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0DecodeSystem
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0DecodeScalar

/-! Dispatch and certify a contiguous range of decoded instructions. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Decode
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open IsaWitness.Release.TwoRun
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Listing CertiFFI.Card.Walk.Region
open CertiFFI.Card.Walk.OpStep (stackOK WriteNormalOK)
open StoreFrame IsaWitness.Std.Mem.Store
open CT0Route CT0KernelEnv CT0ScIsZero CT0Caller
open IsaWitness.Forms.Impl.Forms.LoadStore
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore


open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CT0T6 (ObsKeep)

def flags (r : Regs) := (r.PSTATE.N,r.PSTATE.Z,r.PSTATE.C,r.PSTATE.V)

def Fixed (p : Point) (s : State) :=
  (∃ t, p.holds t) ∧ ∀ t, p.holds t → flags s.regs = flags t.regs

def Guarded (p : Point) (c : Context) (s : State) := Core c s ∧ Fixed p s

theorem fixedCopy {p : Point} {s t : State} (hs : Fixed p s) (ht : Fixed p t) :
    Loc.nzcv.copy s.regs t.regs = t.regs := by
  obtain ⟨u,hu⟩ := hs.1
  have e := (hs.2 u hu).trans (ht.2 u hu).symm
  simp only [flags,Prod.mk.injEq] at e
  simp only [Loc.copy,e.1,e.2.1,e.2.2.1,e.2.2.2]

theorem fixedObs {p : Point} {s t : State} (h : Fixed p s) (o : ObsKeep s t) : Fixed p t := by
  have eq := congrArg flags (o.out .nzcv (by decide +kernel))
  have a : flags s.regs = flags t.regs := eq
  exact ⟨h.1,fun u hu => a.symm.trans (h.2 u hu)⟩

def condRule (p : Point) (x : IsaWitness.Forms.Impl.Forms.Branch.BCond.Fields) :
    Rule (Op.condBranch x).encode where
  check := fun _ => true
  view := fun _ _ s => Fixed p s
  extra := Guarded p
  dec := fun _ c _ f mono _ _ => weaken mono <| CT0Cond.paired x f c.sec c.r0 (Guarded p c)
    (fun _ _ a b => fixedCopy a.2 b.2)
    (fun _ h => ⟨h.1.1,h.1.2.1,h.1.2.2.2.2 trivial⟩)
  frame := by
    intro c
    constructor
    · intro s t h o m e wc
      exact ⟨wc,extra_reg h.2.1 o m e wc,fixedObs h.2.2 o⟩
    intro s t _ _ _ h o a b r m wc
    exact ⟨wc,extra_fetch h.2.1 o a b r m wc,fixedObs h.2.2 o⟩
  auth := by
    intro c f E s pc cur phys v
    obtain ⟨⟨wc,wb,ex⟩,fr⟩ := coreAuth (c := c) f cur phys
    exact ⟨⟨wc,wb,ex,v⟩,fr⟩

def cbz (x : IsaWitness.Forms.Impl.Forms.Branch.CBZ.Fields) : Rule (Op.cbz x).encode :=
  core _ (fun f => visible f x.Rt) fun c f ok =>
    CT0Cond.pairedCbz x f c.sec c.r0 (Core c) (visibleBase ok)
      (fun _ h => ⟨h.1,h.2.1,h.2.2.2.2 trivial⟩)

def jump (imm : BitVec 26) : Rule (Op.jump imm).encode :=
  core _ (fun _ => true) fun c f _ =>
    CT0Cond.pairedJump imm f c.sec c.r0 (Core c)
      (fun _ h => ⟨h.1,h.2.1,h.2.2.2.2 trivial⟩)

def rule (p : Point) : (op : Op) → Rule op.encode
  | .jump imm => jump imm
  | .cbz x => cbz x
  | .condBranch x => condRule p x
  | .strbU x => strbU x
  | .subImm x => sub x
  | .ldrPost x => ldrPost x
  | .strPost x => strPost x
  | .ldrbU x => ldrbU x
  | .ldur x => ldur x
  | .ldrU x => ldrU x
  | .strU x => strU x
  | .ldrbPost x => ldrbPost x
  | .strbPost x => strbPost x
  | .ldp x => load x
  | .ldpPost x => pop x
  | .stp x => storePair x
  | .stpPost x => storePost x
  | .stpPre x => push x
  | .adrp x => adrp x
  | .addImm x => add x
  | .orr x => move x
  | .bl imm => call imm
  | .sb => Sys.checkedWord _ .barrier
  | .mrs x => Sys.mrs x
  | .msr x => Sys.msr x
  | .msrImm x => Sys.imm x
  | .ret x => ret x
  | op => register op

def check (mid : Mask) (op : Op) := (rule ⟨mid,fun _ => True⟩ op).check mid

def precheck (pre : Mask) (op : Op) := (rule ⟨pre,fun _ => True⟩ op).before pre

theorem before_eq (p : Point) (op : Op) :
    (rule p op).before p.secret = precheck p.secret op := by
  cases op <;> rfl

abbrev Site (c : Context) (op : Op) (p : Point) := (rule p op).Site c
abbrev Input (c : Context) (op : Op) (p : Point) := (rule p op).Input c p

def word [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    (events : Events) (c : Context) (op : Op) (p q : Point) (mid : Mask)
    (ok : check mid op = true) (input : Input c op p q mid) : Word c op.encode p q :=
  (rule p op).word events (by cases op <;> exact ok) input

def checkN (mid : Nat → Mask) (ops : Nat → Op) (start : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => checkN mid ops start n && check (mid (start + n)) (ops (start + n))

def checked (start stop : Nat) (mid : Nat → Mask) (ops : Nat → Op) :=
  checkN mid ops start (stop - start)

theorem checkedAt {start stop : Nat} {mid : Nat → Mask} {ops : Nat → Op}
    (ok : checked start stop mid ops = true) :
    ∀ i, start ≤ i → i < stop → check (mid i) (ops i) = true := by
  suffices h : ∀ n, checkN mid ops start n = true →
      ∀ i, start ≤ i → i < start + n → check (mid i) (ops i) = true by
    exact fun i lo hi => h (stop - start) ok i lo (by omega)
  intro n
  induction n with
  | zero => intro _ i lo hi; omega
  | succ n ih =>
    intro a i lo hi
    simp only [checkN,Bool.and_eq_true] at a
    by_cases e : i = start + n
    · exact e.symm ▸ a.2
    exact ih a.1 i lo (by omega)

def span [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]
    (events : Events) (c : Context) (ops : Nat → Op) (mid : Nat → Mask)
    (pre post : Nat → Point) (start stop : Nat)
    (ok : ∀ i, start ≤ i → i < stop → check (mid i) (ops i) = true)
    (input : ∀ i, start ≤ i → i < stop → Input c (ops i) (pre i) (post i) (mid i)) :
    ∀ i, start ≤ i → i < stop → Word c (ops i).encode (pre i) (post i) :=
  fun i lo hi => word events c (ops i) (pre i) (post i) (mid i) (ok i lo hi) (input i lo hi)

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Decode
end
